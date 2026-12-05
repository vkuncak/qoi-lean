import Std

namespace QOI

structure Header where
  width : Nat
  height : Nat
  channels : Nat
  deriving DecidableEq, Repr

def Header.Valid (h : Header) : Prop :=
  (0 < h.width ∧ h.width ≤ 8192) ∧
  (0 < h.height ∧ h.height ≤ 8192) ∧
  (h.channels = 3 ∨ h.channels = 4)

instance (h : Header) : Decidable h.Valid :=
  by unfold Header.Valid; infer_instance

def Header.pixelCount (h : Header) : Nat := h.width * h.height

structure Image where
  header : Header
  pixels : ByteArray

def Image.Valid (img : Image) : Prop :=
  img.header.Valid ∧ img.pixels.size = img.header.pixelCount * img.header.channels

instance (img : Image) : Decidable img.Valid :=
  by unfold Image.Valid; infer_instance

private structure Pixel where
  r : UInt8
  g : UInt8
  b : UInt8
  a : UInt8
  deriving DecidableEq, Inhabited

@[inline] private def Pixel.slot (p : Pixel) : Nat :=
  ((p.r * 3 + p.g * 5 + p.b * 7 + p.a * 11) &&& 63).toNat

private def initial : Pixel := ⟨0, 0, 0, 255⟩
private def emptyIndex : Array Pixel := Array.replicate 64 default

@[inline] private def byteAt (b : ByteArray) (i : Nat) : UInt8 :=
  b[i]?.getD 0

@[inline] private def readPixel (pixels : ByteArray) (pos channels : Nat)
    (alpha : UInt8) : Pixel :=
  ⟨byteAt pixels pos, byteAt pixels (pos + 1), byteAt pixels (pos + 2),
    if channels = 4 then byteAt pixels (pos + 3) else alpha⟩

@[inline] private def writePixel (out : ByteArray) (channels : Nat) (p : Pixel) :
    ByteArray :=
  let out := ((out.push p.r).push p.g).push p.b
  if channels = 4 then out.push p.a else out

@[inline] private def applyDiff (p : Pixel) (tag : UInt8) : Pixel :=
  ⟨p.r + ((tag >>> 4) &&& 3) - 2, p.g + ((tag >>> 2) &&& 3) - 2,
    p.b + (tag &&& 3) - 2, p.a⟩

@[inline] private def applyLuma (p : Pixel) (tag payload : UInt8) : Pixel :=
  let dg := (tag &&& 63) - 32
  ⟨p.r + dg + (payload >>> 4) - 8, p.g + dg,
    p.b + dg + (payload &&& 15) - 8, p.a⟩

@[inline] private def emitNonRun (out : ByteArray) (table : Array Pixel)
    (prev p : Pixel) : ByteArray × Array Pixel :=
  let slot := p.slot
  if table[slot]! = p then
    (out.push (UInt8.ofNat slot), table)
  else
    let table := table.set! slot p
    if p.a = prev.a then
      let dg := p.g - prev.g
      let dr := p.r - prev.r
      let db := p.b - prev.b
      let rr := dr + 2
      let gg := dg + 2
      let bb := db + 2
      if rr < 4 && gg < 4 && bb < 4 then
        (out.push ((64 : UInt8) ||| (rr <<< 4) ||| (gg <<< 2) ||| bb), table)
      else
        let vg := dg + 32
        let rg := dr - dg + 8
        let bg := db - dg + 8
        if vg < 64 && rg < 16 && bg < 16 then
          ((out.push ((128 : UInt8) ||| vg)).push ((rg <<< 4) ||| bg), table)
        else
          (writePixel (out.push 254) 3 p, table)
    else
      (writePixel (out.push 255) 4 p, table)

private def encodeLoop (pixels : ByteArray) (channels : Nat) :
    Nat → Nat → Pixel → Array Pixel → Nat → ByteArray → ByteArray
  | 0, _, _, _, run, out =>
    if run = 0 then out else out.push (UInt8.ofNat (191 + run))
  | remaining + 1, pos, prev, table, run, out =>
    let p := readPixel pixels pos channels prev.a
    if p = prev then
      if run = 61 then
        encodeLoop pixels channels remaining (pos + channels) p table 0 (out.push 253)
      else
        encodeLoop pixels channels remaining (pos + channels) p table (run + 1) out
    else
      let out := if run = 0 then out else out.push (UInt8.ofNat (191 + run))
      let (out, table) := emitNonRun out table prev p
      encodeLoop pixels channels remaining (pos + channels) p table 0 out

private def push32 (out : ByteArray) (n : Nat) : ByteArray :=
  (((out.push (UInt8.ofNat (n / 16777216))).push (UInt8.ofNat (n / 65536))).push
    (UInt8.ofNat (n / 256))).push (UInt8.ofNat n)

private def read32 (bytes : ByteArray) (pos : Nat) : Nat :=
  ((byteAt bytes pos).toNat * 256 + (byteAt bytes (pos + 1)).toNat) * 65536 +
    (byteAt bytes (pos + 2)).toNat * 256 + (byteAt bytes (pos + 3)).toNat

private def magic : Nat := 0x716f6966
private def endMark : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 1]⟩

def encode (img : Image) : Option ByteArray :=
  if img.Valid then
    let h := img.header
    let out := ByteArray.emptyWithCapacity (22 + h.pixelCount * (h.channels + 1))
    let out := push32 (push32 (push32 out magic) h.width) h.height
    let out := (out.push (UInt8.ofNat h.channels)).push 0
    let out := encodeLoop img.pixels h.channels h.pixelCount 0 initial emptyIndex 0 out
    some (out ++ endMark)
  else
    none

private def repeatPixel (channels : Nat) (p : Pixel) : Nat → ByteArray → ByteArray
  | 0, out => out
  | n + 1, out => repeatPixel channels p n (writePixel out channels p)

private def decodeLoop (bytes : ByteArray) (channels endPos : Nat)
    (left pos : Nat) (prev : Pixel) (table : Array Pixel) (out : ByteArray) :
    Option ByteArray :=
  if _hz : left = 0 then
    if pos = endPos then some out else none
  else if pos ≥ endPos then
    none
  else
    let tag := byteAt bytes pos
    if tag ≥ 192 ∧ tag < 254 then
      let run := tag.toNat - 191
      if hr : run > 0 ∧ run ≤ left then
        let out := repeatPixel channels prev run out
        decodeLoop bytes channels endPos (left - run) (pos + 1) prev
          (table.set! prev.slot prev) out
      else
        none
    else
      let (p, width) :=
        if tag < 64 then
          (table[tag.toNat]!, 1)
        else if tag < 128 then
          (applyDiff prev tag, 1)
        else if tag < 192 then
          (applyLuma prev tag (byteAt bytes (pos + 1)), 2)
        else if tag = 254 then
          (readPixel bytes (pos + 1) 3 prev.a, 4)
        else
          (readPixel bytes (pos + 1) 4 prev.a, 5)
      if pos + width ≤ endPos then
        decodeLoop bytes channels endPos (left - 1) (pos + width) p
          (table.set! p.slot p) (writePixel out channels p)
      else
        none
termination_by left
decreasing_by
  · exact Nat.sub_lt (Nat.pos_of_ne_zero _hz) hr.1
  · omega

def decode (bytes : ByteArray) : Option Image := do
  let endPos := bytes.size - 8
  if endPos ≤ 14 || read32 bytes 0 != magic || byteAt bytes 13 > 1 ||
      (bytes.extract endPos bytes.size).data != endMark.data then
    none
  else
    let h : Header := ⟨read32 bytes 4, read32 bytes 8, (byteAt bytes 12).toNat⟩
    if h.Valid then
      let capacity := min (h.pixelCount * h.channels) (bytes.size * h.channels)
      let pixels ← decodeLoop bytes h.channels endPos h.pixelCount 14
        initial emptyIndex (ByteArray.emptyWithCapacity capacity)
      some ⟨h, pixels⟩
    else
      none

end QOI
