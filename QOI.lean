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
  ((p.r * 3 + p.g * 5 + p.b * 7 + p.a * 11) % 64).toNat

private def initial : Pixel := ⟨0, 0, 0, 255⟩
private def emptyIndex : Array Pixel := Array.replicate 64 default

@[inline] private def byteAt (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

@[inline] private def readPixel (pixels : ByteArray) (pos channels : Nat)
    (alpha : UInt8) : Pixel :=
  ⟨byteAt pixels pos, byteAt pixels (pos + 1), byteAt pixels (pos + 2),
    if channels = 4 then byteAt pixels (pos + 3) else alpha⟩

@[inline] private def writePixel (out : ByteArray) (channels : Nat) (p : Pixel) :
    ByteArray :=
  let out := ((out.push p.r).push p.g).push p.b
  if channels = 4 then out.push p.a else out

@[inline] private def applyDiff (p : Pixel) (tag : UInt8) : Pixel :=
  ⟨p.r + (tag / 16 % 4) - 2, p.g + (tag / 4 % 4) - 2,
    p.b + (tag % 4) - 2, p.a⟩

@[inline] private def applyLuma (p : Pixel) (tag payload : UInt8) : Pixel :=
  let dg := (tag % 64) - 32
  ⟨p.r + dg + (payload / 16) - 8, p.g + dg,
    p.b + dg + (payload % 16) - 8, p.a⟩

@[inline] private def emitNonRun (out : ByteArray) (table : Array Pixel)
    (prev p : Pixel) : ByteArray × Array Pixel :=
  let slot := p.slot
  if table[slot]?.getD default = p then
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
      if rr < 4 ∧ gg < 4 ∧ bb < 4 then
        (out.push ((64 : UInt8) + rr * 16 + gg * 4 + bb), table)
      else
        let vg := dg + 32
        let rg := dr - dg + 8
        let bg := db - dg + 8
        if vg < 64 ∧ rg < 16 ∧ bg < 16 then
          ((out.push ((128 : UInt8) + vg)).push (rg * 16 + bg), table)
        else
          (writePixel (out.push 254) 3 p, table)
    else
      (writePixel (out.push 255) 4 p, table)

@[inline] private def flushRun (out : ByteArray) (run : Nat) : ByteArray :=
  if run = 0 then out else out.push (UInt8.ofNat (191 + run))

private def encodeLoop (pixels : ByteArray) (channels : Nat) :
    Nat → Nat → Pixel → Array Pixel → Nat → ByteArray → ByteArray
  | 0, _, _, _, run, out =>
    flushRun out run
  | remaining + 1, pos, prev, table, run, out =>
    let p := readPixel pixels pos channels prev.a
    if p = prev then
      if run = 61 then
        encodeLoop pixels channels remaining (pos + channels) p table 0 (flushRun out 62)
      else
        encodeLoop pixels channels remaining (pos + channels) p table (run + 1) out
    else
      let out := flushRun out run
      let (out, table) := emitNonRun out table prev p
      encodeLoop pixels channels remaining (pos + channels) p table 0 out

private def read32 (bytes : ByteArray) (pos : Nat) : Nat :=
  ((byteAt bytes pos).toNat * 256 + (byteAt bytes (pos + 1)).toNat) * 65536 +
    (byteAt bytes (pos + 2)).toNat * 256 + (byteAt bytes (pos + 3)).toNat

private def magic : Nat := 0x716f6966
private def endMark : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 1]⟩

private def headerList (h : Header) : List UInt8 :=
  [113, 111, 105, 102,
    UInt8.ofNat (h.width / 16777216), UInt8.ofNat (h.width / 65536),
    UInt8.ofNat (h.width / 256), UInt8.ofNat h.width,
    UInt8.ofNat (h.height / 16777216), UInt8.ofNat (h.height / 65536),
    UInt8.ofNat (h.height / 256), UInt8.ofNat h.height,
    UInt8.ofNat h.channels, 0]

private def encodeBody (img : Image) : ByteArray :=
  let h := img.header
  let out := ByteArray.emptyWithCapacity (22 + h.pixelCount * (h.channels + 1))
  let out := out ++ (headerList h).toByteArray
  encodeLoop img.pixels h.channels h.pixelCount 0 initial emptyIndex 0 out

/-- Encode valid packed RGB or RGBA pixels as a QOI file. -/
def encode (img : Image) : Option ByteArray :=
  if img.Valid then
    some (encodeBody img ++ endMark)
  else
    none

private def repeatPixel (channels : Nat) (p : Pixel) : Nat → ByteArray → ByteArray
  | 0, out => out
  | n + 1, out => repeatPixel channels p n (writePixel out channels p)

@[inline] private def parseNonRun (bytes : ByteArray) (pos : Nat) (prev : Pixel)
    (table : Array Pixel) (tag : UInt8) : Pixel × Nat :=
if tag < 64 then
  (table[tag.toNat]?.getD default, 1)
else if tag < 128 then
  (applyDiff prev tag, 1)
else if tag < 192 then
  (applyLuma prev tag (byteAt bytes (pos + 1)), 2)
else if tag = 254 then
  (readPixel bytes (pos + 1) 3 prev.a, 4)
else
  (readPixel bytes (pos + 1) 4 prev.a, 5)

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
      let (p, width) := parseNonRun bytes pos prev table tag
      if pos + width ≤ endPos then
        decodeLoop bytes channels endPos (left - 1) (pos + width) p
          (table.set! p.slot p) (writePixel out channels p)
      else
        none
termination_by left
decreasing_by
  · exact Nat.sub_lt (Nat.pos_of_ne_zero _hz) hr.1
  · omega

/-- Decode a complete QOI file into its header and packed RGB or RGBA pixels. -/
def decode (bytes : ByteArray) : Option Image := do
  let endPos := bytes.size - 8
  if endPos < 14 || read32 bytes 0 != magic || byteAt bytes 13 > 1 ||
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

/-! ## Round-trip proof -/

private theorem push_append (front tailBytes : ByteArray) (x : UInt8) :
    (front ++ tailBytes).push x = front ++ tailBytes.push x := by
  simp only [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc]

private theorem writePixel_append (front tailBytes : ByteArray)
    (channels : Nat) (p : Pixel) :
    writePixel (front ++ tailBytes) channels p = front ++ writePixel tailBytes channels p := by
  simp only [writePixel, push_append]
  split <;> rfl

private theorem emitNonRun_append (front tailBytes : ByteArray) (table : Array Pixel)
    (prev p : Pixel) :
    emitNonRun (front ++ tailBytes) table prev p =
      let (out, next) := emitNonRun tailBytes table prev p
      (front ++ out, next) := by
  unfold emitNonRun
  dsimp only
  split
  · simp [push_append]
  · split
    · split
      · simp [push_append]
      · split <;> simp [push_append, writePixel_append]
    · simp [push_append, writePixel_append]

private theorem flushRun_append (front tailBytes : ByteArray) (run : Nat) :
    flushRun (front ++ tailBytes) run = front ++ flushRun tailBytes run := by
  unfold flushRun
  split <;> simp [push_append]

private theorem encodeLoop_append (pixels : ByteArray) (channels n pos : Nat)
    (prev : Pixel) (table : Array Pixel) (run : Nat) (front tailBytes : ByteArray) :
    encodeLoop pixels channels n pos prev table run (front ++ tailBytes) =
      front ++ encodeLoop pixels channels n pos prev table run tailBytes := by
  induction n generalizing pos prev table run tailBytes with
  | zero => simp [encodeLoop, flushRun_append]
  | succ n ih =>
    rw [encodeLoop, encodeLoop]
    split
    · split <;> simp only [flushRun_append, ih]
    · simp only [flushRun_append, emitNonRun_append]
      simp only [ih]

private theorem slot_lt (p : Pixel) : p.slot < 64 := by
  exact UInt8.toNat_mod_lt _ (by decide)

private theorem slot_initial : initial.slot = 53 := rfl
private theorem slot_default : (default : Pixel).slot = 0 := rfl

/- The reference decoder remembers the initial opaque black on a RUN.
   The Scala encoder leaves that slot empty until it encodes a color there. -/
private structure CacheAgreement (e d : Array Pixel) (prev : Pixel) : Prop where
  sizeEnc : e.size = 64
  sizeDec : d.size = 64
  agree : ∀ i, e[i]?.getD default = d[i]?.getD default ∨
    (i = 53 ∧ e[i]?.getD default = default ∧ d[i]?.getD default = initial)
  previous : e[prev.slot]?.getD default = prev ∨
    (prev = initial ∧ e[prev.slot]?.getD default = default)

private theorem cache_initial : CacheAgreement emptyIndex emptyIndex initial := by
  refine ⟨by decide, by decide, fun _ => Or.inl rfl, Or.inr ⟨rfl, ?_⟩⟩
  rfl

private theorem cache_hit {e d : Array Pixel} {prev p : Pixel}
    (s : CacheAgreement e d prev) (h : e[p.slot]?.getD default = p) :
    d[p.slot]?.getD default = p := by
  rcases s.agree p.slot with same | ⟨hs, hz, _⟩
  · exact same.symm.trans h
  · have hp : p = default := h.symm.trans hz
    rw [hp, slot_default] at hs
    omega

private theorem cache_run {e d : Array Pixel} {prev : Pixel}
    (s : CacheAgreement e d prev) : CacheAgreement e (d.set! prev.slot prev) prev := by
  refine ⟨s.sizeEnc, by simpa using s.sizeDec, ?_, s.previous⟩
  intro i
  by_cases hi : i = prev.slot
  · subst i
    have hh : prev.slot < d.size := by rw [s.sizeDec]; exact slot_lt _
    simp only [Array.set!_eq_setIfInBounds, Array.getD_getElem?_setIfInBounds, if_pos hh]
    rcases s.previous with hp | ⟨hprev, hz⟩
    · exact Or.inl hp
    · exact Or.inr ⟨by rw [hprev, slot_initial], hz, hprev⟩
  · simpa [Ne.symm hi] using s.agree i

private theorem cache_color {e d : Array Pixel} {prev : Pixel} (p : Pixel)
    (s : CacheAgreement e d prev) :
    CacheAgreement (e.set! p.slot p) (d.set! p.slot p) p := by
  have he : p.slot < e.size := by rw [s.sizeEnc]; exact slot_lt _
  have hd : p.slot < d.size := by rw [s.sizeDec]; exact slot_lt _
  refine ⟨by simpa using s.sizeEnc, by simpa using s.sizeDec, ?_, Or.inl (by simp [he])⟩
  intro i
  by_cases hi : i = p.slot
  · subst i
    exact Or.inl (by simp [he, hd])
  · simpa [Ne.symm hi] using s.agree i

private theorem cache_hit_update {e d : Array Pixel} {prev p : Pixel}
    (s : CacheAgreement e d prev) (h : e[p.slot]?.getD default = p) :
    CacheAgreement e (d.set! p.slot p) p := by
  have s' : CacheAgreement e d p := ⟨s.sizeEnc, s.sizeDec, s.agree, Or.inl h⟩
  exact cache_run s'

private theorem byteAt_eq {bytes : ByteArray} {i : Nat} (h : i < bytes.size) :
    byteAt bytes i = bytes[i] := by
  simp [byteAt, h]

private theorem byteAt_append_right (front chunk tailBytes : ByteArray) (i : Nat)
    (h : i < chunk.size) :
    byteAt (front ++ chunk ++ tailBytes) (front.size + i) = byteAt chunk i := by
  have hi : front.size + i < (front ++ chunk).size := by simpa using h
  have ht : front.size + i < (front ++ chunk ++ tailBytes).size := by
    simp at hi ⊢
    omega
  rw [byteAt_eq ht, ByteArray.getElem_append_left hi, ByteArray.getElem_append_right (by omega)]
  simp [byteAt_eq h]

private theorem writeReadPixel (pixels out : ByteArray) (pos channels : Nat)
    (alpha : UInt8) (hc : channels = 3 ∨ channels = 4)
    (h : pos + channels ≤ pixels.size) :
    writePixel out channels (readPixel pixels pos channels alpha) =
      out ++ pixels.extract pos (pos + channels) := by
  rcases hc with rfl | rfl
  · rw [ByteArray.extract_add_three h]
    rw [show [pixels[pos], pixels[pos + 1], pixels[pos + 2]] =
      [pixels[pos]] ++ [pixels[pos + 1]] ++ [pixels[pos + 2]] by rfl]
    simp only [writePixel, readPixel, byteAt_eq (by omega : pos < pixels.size),
      byteAt_eq (by omega : pos + 1 < pixels.size),
      byteAt_eq (by omega : pos + 2 < pixels.size), List.toByteArray_append,
      ← ByteArray.append_assoc]
    simp [ByteArray.append_toByteArray_singleton]
  · rw [ByteArray.extract_add_four h]
    rw [show [pixels[pos], pixels[pos + 1], pixels[pos + 2], pixels[pos + 3]] =
      [pixels[pos]] ++ [pixels[pos + 1]] ++ [pixels[pos + 2]] ++ [pixels[pos + 3]] by rfl]
    simp only [writePixel, readPixel, byteAt_eq (by omega : pos < pixels.size),
      byteAt_eq (by omega : pos + 1 < pixels.size),
      byteAt_eq (by omega : pos + 2 < pixels.size),
      byteAt_eq (by omega : pos + 3 < pixels.size), List.toByteArray_append,
      ← ByteArray.append_assoc]
    simp [ByteArray.append_toByteArray_singleton]

local macro "uint8_omega" : tactic => `(tactic| (
  simp only [← UInt8.toNat_inj, UInt8.toNat_add, UInt8.toNat_sub,
    UInt8.toNat_mul, UInt8.toNat_div, UInt8.toNat_mod, UInt8.toNat_ofNat,
    UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, Nat.reducePow, Nat.reduceMod] at *
  omega))
/- The encoder subtracts and biases bytes modulo 256, matching the Scala
   signed-byte range tests. These lemmas also cover channel wraparound. -/
private theorem diffFields (r g b : UInt8) (hr : r < 4) (hg : g < 4)
    (hb : b < 4) :
    let tag := (64 : UInt8) + r * 16 + g * 4 + b
    64 ≤ tag ∧ tag < 128 ∧
      (tag / 16 % 4) = r ∧ (tag / 4 % 4) = g ∧ (tag % 4) = b := by
  dsimp
  uint8_omega

private theorem lumaFields (g r b : UInt8) (hg : g < 64)
    (hr : r < 16) (hb : b < 16) :
    let tag := (128 : UInt8) + g
    let payload := r * 16 + b
    128 ≤ tag ∧ tag < 192 ∧
      (tag % 64) = g ∧ (payload / 16) = r ∧ (payload % 16) = b := by
  dsimp
  uint8_omega

private theorem diffChannels (previous current : UInt8) :
    previous + (current - previous + 2) - 2 = current := by
  have hp := UInt8.toNat_lt previous
  have hc := UInt8.toNat_lt current
  uint8_omega

private theorem lumaChannels (previous current greenDelta : UInt8) :
    previous + greenDelta + (current - previous - greenDelta + 8) - 8 =
      current := by
  have hp := UInt8.toNat_lt previous
  have hc := UInt8.toNat_lt current
  have hg := UInt8.toNat_lt greenDelta
  uint8_omega

private theorem diffRoundTrip (prev p : Pixel) (alpha : p.a = prev.a)
    (hr : p.r - prev.r + 2 < 4) (hg : p.g - prev.g + 2 < 4)
    (hb : p.b - prev.b + 2 < 4) :
    let tag := (64 : UInt8) + (p.r - prev.r + 2) * 16 +
      (p.g - prev.g + 2) * 4 + (p.b - prev.b + 2)
    64 ≤ tag ∧ tag < 128 ∧ applyDiff prev tag = p := by
  dsimp
  have ⟨lo, hi, r, g, b⟩ := diffFields _ _ _ hr hg hb
  refine ⟨lo, hi, ?_⟩
  simp only [applyDiff, r, g, b, diffChannels, ← alpha]

private theorem lumaRoundTrip (prev p : Pixel) (alpha : p.a = prev.a)
    (hg : p.g - prev.g + 32 < 64)
    (hr : p.r - prev.r - (p.g - prev.g) + 8 < 16)
    (hb : p.b - prev.b - (p.g - prev.g) + 8 < 16) :
    let dg := p.g - prev.g
    let tag := (128 : UInt8) + (dg + 32)
    let payload := (p.r - prev.r - dg + 8) * 16 + (p.b - prev.b - dg + 8)
    128 ≤ tag ∧ tag < 192 ∧ applyLuma prev tag payload = p := by
  dsimp
  have ⟨lo, hi, g, r, b⟩ := lumaFields _ _ _ hg hr hb
  refine ⟨lo, hi, ?_⟩
  have dg : p.g - prev.g + 32 - 32 = p.g - prev.g := by
    generalize p.g - prev.g = v
    have hv := UInt8.toNat_lt v
    uint8_omega
  have green : prev.g + (p.g - prev.g) = p.g := by
    generalize prev.g = v
    generalize p.g = w
    have hv := UInt8.toNat_lt v
    have hw := UInt8.toNat_lt w
    uint8_omega
  simp only [applyLuma, r, g, b, dg, lumaChannels, green, ← alpha]

private theorem byteAt_list (front tailBytes : ByteArray) (xs : List UInt8)
    (i : Nat) (h : i < xs.length) :
    byteAt (front ++ xs.toByteArray ++ tailBytes) (front.size + i) = xs[i] := by
  rw [byteAt_append_right _ _ _ _ (by simpa), byteAt_eq (by simpa)]
  simp

private structure DecodesColor (bytes : ByteArray) (pos width : Nat)
    (prev p : Pixel) (table : Array Pixel) : Prop where
  positive : 0 < width
  notRun : ¬ (192 ≤ byteAt bytes pos ∧ byteAt bytes pos < 254)
  parse : parseNonRun bytes pos prev table (byteAt bytes pos) = (p, width)

private theorem parseIndex (front tailBytes : ByteArray) (d : Array Pixel)
    (prev p : Pixel) (h : d[p.slot]?.getD default = p) :
    let chunk := [UInt8.ofNat p.slot].toByteArray
    DecodesColor (front ++ chunk ++ tailBytes) front.size chunk.size prev p d := by
  let tag := UInt8.ofNat p.slot
  have hn : tag.toNat = p.slot := UInt8.toNat_ofNat_of_lt' (by
    have := slot_lt p
    change p.slot < 256
    omega)
  have h64 : tag < (64 : UInt8) := by
    change tag.toNat < 64
    simpa [hn] using slot_lt p
  have h192 : ¬(192 : UInt8) ≤ tag := by
    change ¬192 ≤ tag.toNat
    rw [hn]
    have := slot_lt p
    omega
  have htag : byteAt (front ++ [tag].toByteArray ++ tailBytes) front.size = tag := by
    simpa only [Nat.add_zero, List.getElem_cons_zero] using
      byteAt_list front tailBytes [tag] 0 (by simp)
  change DecodesColor (front ++ [tag].toByteArray ++ tailBytes) front.size 1 prev p d
  exact ⟨by decide, by simp only [htag, h192, false_and, not_false_eq_true],
    by simp only [htag, parseNonRun, h64, if_true, hn, h]⟩

private theorem parseDiff (front tailBytes : ByteArray) (d : Array Pixel)
    (prev p : Pixel) (tag : UInt8) (lo : 64 ≤ tag) (hi : tag < 128)
    (hp : applyDiff prev tag = p) :
    let chunk := [tag].toByteArray
    DecodesColor (front ++ chunk ++ tailBytes) front.size chunk.size prev p d := by
  have h64 : ¬tag < (64 : UInt8) := UInt8.not_lt.mpr lo
  have h192 : ¬(192 : UInt8) ≤ tag := by
    change tag.toNat < 128 at hi
    change ¬192 ≤ tag.toNat
    omega
  have htag : byteAt (front ++ [tag].toByteArray ++ tailBytes) front.size = tag := by
    simpa only [Nat.add_zero, List.getElem_cons_zero] using
      byteAt_list front tailBytes [tag] 0 (by simp)
  change DecodesColor (front ++ [tag].toByteArray ++ tailBytes) front.size 1 prev p d
  exact ⟨by decide, by simp only [htag, h192, false_and, not_false_eq_true],
    by simp only [htag, parseNonRun, h64, if_false, hi, if_true, hp]⟩

private theorem parseLuma (front tailBytes : ByteArray) (d : Array Pixel)
    (prev p : Pixel) (tag payload : UInt8) (lo : 128 ≤ tag) (hi : tag < 192)
    (hp : applyLuma prev tag payload = p) :
    let chunk := [tag, payload].toByteArray
    DecodesColor (front ++ chunk ++ tailBytes) front.size chunk.size prev p d := by
  have h64 : ¬tag < (64 : UInt8) := by
    change 128 ≤ tag.toNat at lo
    change ¬tag.toNat < 64
    omega
  have h128 : ¬tag < (128 : UInt8) := UInt8.not_lt.mpr lo
  have h192 : ¬(192 : UInt8) ≤ tag := UInt8.not_le.mpr hi
  have htag : byteAt (front ++ [tag, payload].toByteArray ++ tailBytes) front.size = tag := by
    simpa only [Nat.add_zero, List.getElem_cons_zero] using
      byteAt_list front tailBytes [tag, payload] 0 (by simp)
  have hp' : byteAt (front ++ [tag, payload].toByteArray ++ tailBytes) (front.size + 1) =
      payload := byteAt_list front tailBytes [tag, payload] 1 (by simp)
  change DecodesColor (front ++ [tag, payload].toByteArray ++ tailBytes) front.size 2 prev p d
  exact ⟨by decide, by simp only [htag, h192, false_and, not_false_eq_true],
    by simp only [htag, parseNonRun, h64, h128, hp', if_false, hi, if_true, hp]⟩

private theorem parseRGB (front tailBytes : ByteArray) (d : Array Pixel)
    (prev p : Pixel) (h : p.a = prev.a) :
    let chunk := ([254, p.r, p.g, p.b] : List UInt8).toByteArray
    DecodesColor (front ++ chunk ++ tailBytes) front.size chunk.size prev p d := by
  let xs : List UInt8 := [254, p.r, p.g, p.b]
  change DecodesColor (front ++ xs.toByteArray ++ tailBytes) front.size 4 prev p d
  have htag : byteAt (front ++ xs.toByteArray ++ tailBytes) front.size = 254 :=
    (Nat.add_zero front.size) ▸ byteAt_list front tailBytes xs 0 (by simp [xs])
  have hr := byteAt_list front tailBytes xs 1 (by simp [xs])
  have hg := byteAt_list front tailBytes xs 2 (by simp [xs])
  have hb := byteAt_list front tailBytes xs 3 (by simp [xs])
  refine ⟨by decide, by rw [htag]; decide, ?_⟩
  simp only [htag, parseNonRun, show ¬((254 : UInt8) < 64) by decide,
    show ¬((254 : UInt8) < 128) by decide, show ¬((254 : UInt8) < 192) by decide,
    if_false, readPixel, Nat.add_assoc, hr, hg, hb]
  cases p
  simp_all [xs]

private theorem parseRGBA (front tailBytes : ByteArray) (d : Array Pixel)
    (prev p : Pixel) :
    let chunk := ([255, p.r, p.g, p.b, p.a] : List UInt8).toByteArray
    DecodesColor (front ++ chunk ++ tailBytes) front.size chunk.size prev p d := by
  let xs : List UInt8 := [255, p.r, p.g, p.b, p.a]
  change DecodesColor (front ++ xs.toByteArray ++ tailBytes) front.size 5 prev p d
  have htag : byteAt (front ++ xs.toByteArray ++ tailBytes) front.size = 255 :=
    (Nat.add_zero front.size) ▸ byteAt_list front tailBytes xs 0 (by simp [xs])
  have hr := byteAt_list front tailBytes xs 1 (by simp [xs])
  have hg := byteAt_list front tailBytes xs 2 (by simp [xs])
  have hb := byteAt_list front tailBytes xs 3 (by simp [xs])
  have ha := byteAt_list front tailBytes xs 4 (by simp [xs])
  refine ⟨by decide, by rw [htag]; decide, ?_⟩
  simp only [htag, parseNonRun, show ¬((255 : UInt8) < 64) by decide,
    show ¬((255 : UInt8) < 128) by decide, show ¬((255 : UInt8) < 192) by decide,
    show (255 : UInt8) ≠ 254 by decide, if_false, readPixel,
    Nat.add_assoc, hr, hg, hb, ha]
  cases p
  rfl

private theorem emitNonRun_valid (front tailBytes : ByteArray) (e d : Array Pixel)
    (prev p : Pixel) (s : CacheAgreement e d prev) :
    let (chunk, next) := emitNonRun ByteArray.empty e prev p
    DecodesColor (front ++ chunk ++ tailBytes) front.size chunk.size prev p d ∧
      CacheAgreement next (d.set! p.slot p) p := by
  unfold emitNonRun
  dsimp only
  by_cases hit : e[p.slot]?.getD default = p
  · simp only [hit, if_true]
    exact ⟨parseIndex front tailBytes d prev p (cache_hit s hit), cache_hit_update s hit⟩
  simp only [hit, if_false]
  by_cases alpha : p.a = prev.a
  · simp only [alpha, if_true]
    split
    · rename_i range
      have ⟨lo, hi, pixel⟩ := diffRoundTrip prev p alpha range.1 range.2.1 range.2.2
      exact ⟨parseDiff front tailBytes d prev p _ lo hi pixel, cache_color p s⟩
    · split
      · rename_i range
        have ⟨lo, hi, pixel⟩ := lumaRoundTrip prev p alpha range.1 range.2.1 range.2.2
        exact ⟨parseLuma front tailBytes d prev p _ _ lo hi pixel, cache_color p s⟩
      · exact ⟨parseRGB front tailBytes d prev p alpha, cache_color p s⟩
  · simp only [alpha, if_false]
    exact ⟨parseRGBA front tailBytes d prev p, cache_color p s⟩

private theorem decode_nonRun (bytes : ByteArray) (channels endPos remaining pos width : Nat)
    (prev p : Pixel) (table : Array Pixel) (out : ByteArray)
    (hpos : pos < endPos) (hfit : pos + width ≤ endPos)
    (htag : ¬((192 : UInt8) ≤ byteAt bytes pos ∧ byteAt bytes pos < 254))
    (hparse : parseNonRun bytes pos prev table (byteAt bytes pos) = (p, width)) :
    decodeLoop bytes channels endPos (remaining + 1) pos prev table out =
      decodeLoop bytes channels endPos remaining (pos + width) p
        (table.set! p.slot p) (writePixel out channels p) := by
  rw [decodeLoop.eq_def]
  simp only [Nat.add_one_ne_zero, dite_false, Nat.not_le.mpr hpos, if_false,
    htag, hparse, hfit, if_true, Nat.add_sub_cancel]

private theorem decode_run (front tailBytes : ByteArray) (channels endPos remaining run : Nat)
    (p : Pixel) (table : Array Pixel) (out : ByteArray) (hr : 0 < run)
    (hr' : run ≤ 62) (he : front.size + 1 ≤ endPos) :
    let chunk := [UInt8.ofNat (191 + run)].toByteArray
    let bytes := front ++ chunk ++ tailBytes
    decodeLoop bytes channels endPos (remaining + run) front.size p table out =
      decodeLoop bytes channels endPos remaining (front.size + 1) p
        (table.set! p.slot p) (repeatPixel channels p run out) := by
  let tag := UInt8.ofNat (191 + run)
  have ht : tag.toNat = 191 + run := UInt8.toNat_ofNat_of_lt' (by
    change 191 + run < 256
    omega)
  have h192 : (192 : UInt8) ≤ tag := by
    change 192 ≤ tag.toNat
    omega
  have h254 : tag < (254 : UInt8) := by
    change tag.toNat < 254
    omega
  have hTag : byteAt (front ++ [tag].toByteArray ++ tailBytes) front.size = tag := by
    simpa [byteAt] using byteAt_append_right front [tag].toByteArray tailBytes 0 (by simp)
  change decodeLoop (front ++ [tag].toByteArray ++ tailBytes) channels endPos
    (remaining + run) front.size p table out =
      decodeLoop (front ++ [tag].toByteArray ++ tailBytes) channels endPos remaining
        (front.size + 1) p (table.set! p.slot p) (repeatPixel channels p run out)
  rw [decodeLoop.eq_def]
  simp only [hTag, h192, h254, ht, show remaining + run ≠ 0 by omega,
    show ¬front.size ≥ endPos by omega, show 191 + run - 191 = run by omega,
    show run ≤ remaining + run by omega, hr, and_self, dite_true, dite_false, if_false, if_true,
    Nat.add_sub_cancel]

private def indexAfterRun (d : Array Pixel) (p : Pixel) (run : Nat) : Array Pixel :=
  if run = 0 then d else d.set! p.slot p

private theorem cache_flush {e d : Array Pixel} {p : Pixel} (s : CacheAgreement e d p)
    (run : Nat) : CacheAgreement e (indexAfterRun d p run) p := by
  unfold indexAfterRun
  split
  · exact s
  · exact cache_run s

private theorem decode_flush (front suffixBytes tailBytes : ByteArray)
    (channels remaining run : Nat) (p : Pixel) (d : Array Pixel) (out : ByteArray)
    (hr : run ≤ 62) :
    let next := flushRun front run
    let body := next ++ suffixBytes
    let bytes := body ++ tailBytes
    decodeLoop bytes channels body.size (remaining + run) front.size p d out =
      decodeLoop bytes channels body.size remaining next.size p
        (indexAfterRun d p run) (repeatPixel channels p run out) := by
  by_cases hz : run = 0
  · subst run
    simp [flushRun, indexAfterRun, repeatPixel]
  let chunk := [UInt8.ofNat (191 + run)].toByteArray
  have sizeChunk : chunk.size = 1 := rfl
  have hnext : flushRun front run = front ++ chunk := by
    simp only [flushRun, hz, if_false, chunk, ByteArray.append_toByteArray_singleton]
  have hsize : (front ++ chunk).size = front.size + 1 := by
    simp [sizeChunk]
  have hend : front.size + 1 ≤ ((front ++ chunk) ++ suffixBytes).size := by
    simp [hsize]
  simp only [hnext, hsize, indexAfterRun, hz, if_false]
  simpa only [← ByteArray.append_assoc] using decode_run front (suffixBytes ++ tailBytes)
    channels ((front ++ chunk) ++ suffixBytes).size remaining run p d out
    (Nat.pos_of_ne_zero hz) hr hend

private theorem repeatPixel_next (channels : Nat) (p : Pixel) (n : Nat) (out : ByteArray) :
    repeatPixel channels p (n + 1) out = writePixel (repeatPixel channels p n out) channels p := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih => exact ih (writePixel out channels p)

private theorem extendRaw (pixels out : ByteArray) (pos channels : Nat) (alpha : UInt8)
    (hc : channels = 3 ∨ channels = 4) (hl : pos + channels ≤ pixels.size)
    (hout : out = pixels.extract 0 pos) :
    writePixel out channels (readPixel pixels pos channels alpha) =
      pixels.extract 0 (pos + channels) := by
  rw [writeReadPixel pixels out pos channels alpha hc hl, hout,
    ByteArray.extract_append_extract]
  simp

private theorem encodeLoop_roundTrip (pixels : ByteArray) (channels n pos : Nat)
    (prev : Pixel) (e d : Array Pixel) (run : Nat) (front tailBytes out : ByteArray)
    (hc : channels = 3 ∨ channels = 4) (hl : pos + n * channels = pixels.size)
    (hr : run ≤ 61) (s : CacheAgreement e d prev)
    (hout : repeatPixel channels prev run out = pixels.extract 0 pos) :
    let body := encodeLoop pixels channels n pos prev e run front
    decodeLoop (body ++ tailBytes) channels body.size (n + run) front.size prev d out =
      some pixels := by
  induction n generalizing pos prev e d run front out with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at hl
    have written : repeatPixel channels prev run out = pixels := by simpa [hl] using hout
    simp only [encodeLoop]
    have step := decode_flush front ByteArray.empty tailBytes channels 0 run prev d out (by omega)
    simp only [ByteArray.append_empty, written] at step
    rw [step, decodeLoop.eq_def]
    simp
  | succ n ih =>
    let p := readPixel pixels pos channels prev.a
    have nextLen : pos + channels + n * channels = pixels.size := by
      rw [Nat.succ_mul] at hl
      omega
    have nextFits : pos + channels ≤ pixels.size := by omega
    have nextBytes := extendRaw pixels (repeatPixel channels prev run out) pos channels prev.a
      hc nextFits hout
    change writePixel (repeatPixel channels prev run out) channels p =
      pixels.extract 0 (pos + channels) at nextBytes
    by_cases same : p = prev
    · have nextRun : repeatPixel channels prev (run + 1) out =
          pixels.extract 0 (pos + channels) := by
        rw [repeatPixel_next]
        simpa only [same] using nextBytes
      by_cases full : run = 61
      · subst run
        simp only [encodeLoop, show readPixel pixels pos channels prev.a = prev from same,
          if_true]
        let next := flushRun front 62
        let suffixBytes := encodeLoop pixels channels n (pos + channels) prev e 0 ByteArray.empty
        have eqBody : encodeLoop pixels channels n (pos + channels) prev e 0 next =
            next ++ suffixBytes := by
          simpa only [ByteArray.append_empty] using encodeLoop_append pixels channels n
            (pos + channels) prev e 0 next ByteArray.empty
        rw [eqBody]
        rw [show n + 1 + 61 = n + 62 by omega, decode_flush] <;> try omega
        have done := ih (pos + channels) prev e (indexAfterRun d prev 62) 0 next
          (repeatPixel channels prev 62 out) nextLen (by omega) (cache_flush s 62) nextRun
        simpa only [eqBody, Nat.add_zero] using done
      · simp only [encodeLoop, show readPixel pixels pos channels prev.a = prev from same,
          if_true, full, if_false]
        rw [show n + 1 + run = n + (run + 1) by omega]
        exact ih (pos + channels) prev e d (run + 1) front out nextLen (by omega) s nextRun
    · simp only [encodeLoop, show readPixel pixels pos channels prev.a ≠ prev from same, if_false]
      let next := flushRun front run
      generalize hchunk : emitNonRun ByteArray.empty e prev p = result
      obtain ⟨chunk, e'⟩ := result
      have compose : emitNonRun next e prev p = (next ++ chunk, e') := by
        simpa only [ByteArray.append_empty, hchunk] using
          emitNonRun_append next ByteArray.empty e prev p
      change (let body := (match emitNonRun next e prev p with
         | (bytes, table) => encodeLoop pixels channels n (pos + channels) p table 0 bytes)
        decodeLoop (body ++ tailBytes) channels body.size (n + 1 + run) front.size prev d out) = _
      rw [compose]
      dsimp only
      let suffixBytes := encodeLoop pixels channels n (pos + channels) p e' 0 ByteArray.empty
      have eqBody : encodeLoop pixels channels n (pos + channels) p e' 0 (next ++ chunk) =
          (next ++ chunk) ++ suffixBytes := by
        simpa only [ByteArray.append_empty] using encodeLoop_append pixels channels n
          (pos + channels) p e' 0 (next ++ chunk) ByteArray.empty
      rw [eqBody, ByteArray.append_assoc (a := next) (b := chunk), decode_flush] <;> try omega
      have hcolor := emitNonRun_valid next (suffixBytes ++ tailBytes) e
        (indexAfterRun d prev run) prev p (cache_flush s run)
      rw [hchunk] at hcolor
      obtain ⟨parsed, synced⟩ := hcolor
      let body := next ++ (chunk ++ suffixBytes)
      have fit : next.size + chunk.size ≤ body.size := by simp [body]
      have inputLeft : next.size < body.size := by have := parsed.positive; omega
      have step := decode_nonRun (body ++ tailBytes) channels body.size n next.size chunk.size
        prev p (indexAfterRun d prev run) (repeatPixel channels prev run out) inputLeft fit
        (by simpa only [body, ByteArray.append_assoc] using parsed.notRun)
        (by simpa only [body, ByteArray.append_assoc] using parsed.parse)
      rw [step]
      have done := ih (pos + channels) p e' ((indexAfterRun d prev run).set! p.slot p) 0
        (next ++ chunk) (writePixel (repeatPixel channels prev run out) channels p)
        nextLen (by omega) synced nextBytes
      simpa only [eqBody, body, ByteArray.append_assoc, ByteArray.size_append, Nat.add_zero] using done

private theorem headerByte (h : Header) (tailBytes : ByteArray) (i : Nat) (hi : i < 14) :
    byteAt ((headerList h).toByteArray ++ tailBytes) i =
      (headerList h)[i]'(by simpa [headerList] using hi) := by
  simpa only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add] using
    byteAt_list ByteArray.empty tailBytes (headerList h) i (by simpa [headerList] using hi)

private theorem be32_eq (x : Nat) (hx : x ≤ 8192) :
    ((UInt8.ofNat (x / 16777216)).toNat * 256 + (UInt8.ofNat (x / 65536)).toNat) *
      65536 + (UInt8.ofNat (x / 256)).toNat * 256 + (UInt8.ofNat x).toNat = x := by
  simp only [UInt8.toNat_ofNat']
  omega

private theorem headerRoundTrip (h : Header) (tailBytes : ByteArray) (hv : h.Valid) :
    let bytes := (headerList h).toByteArray ++ tailBytes
    read32 bytes 0 = magic ∧ read32 bytes 4 = h.width ∧ read32 bytes 8 = h.height ∧
      (byteAt bytes 12).toNat = h.channels ∧ byteAt bytes 13 = 0 := by
  obtain ⟨⟨_, hw⟩, ⟨_, hh⟩, hc⟩ := hv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [read32]
    simp only [Nat.zero_add, headerByte h tailBytes 0 (by decide),
      headerByte h tailBytes 1 (by decide), headerByte h tailBytes 2 (by decide),
      headerByte h tailBytes 3 (by decide)]
    simp [headerList, UInt8.toNat_ofNat, magic]
  · rw [read32]
    simp only [headerByte h tailBytes 4 (by decide), headerByte h tailBytes 5 (by decide),
      headerByte h tailBytes 6 (by decide), headerByte h tailBytes 7 (by decide)]
    exact be32_eq h.width hw
  · rw [read32]
    simp only [headerByte h tailBytes 8 (by decide), headerByte h tailBytes 9 (by decide),
      headerByte h tailBytes 10 (by decide), headerByte h tailBytes 11 (by decide)]
    exact be32_eq h.height hh
  · rw [headerByte h tailBytes 12 (by decide)]
    exact UInt8.toNat_ofNat_of_lt' (by change h.channels < 256; omega)
  · exact headerByte h tailBytes 13 (by decide)

/-- Encoding a valid RGB or RGBA buffer and decoding the resulting QOI file
    returns the original dimensions, channel count, and every pixel byte. -/
theorem decode_encode (img : Image) (valid : img.Valid) :
    (encode img >>= decode) = some img := by
  let h := img.header
  let front := (headerList h).toByteArray
  let body := encodeLoop img.pixels h.channels h.pixelCount 0 initial emptyIndex 0 front
  let suffixBytes := encodeLoop img.pixels h.channels h.pixelCount 0 initial emptyIndex 0
    ByteArray.empty
  have bodyEq : body = front ++ suffixBytes := by
    simpa only [ByteArray.append_empty] using encodeLoop_append img.pixels h.channels
      h.pixelCount 0 initial emptyIndex 0 front ByteArray.empty
  have frontSize : front.size = 14 := rfl
  have bodySize : 14 ≤ body.size := by rw [bodyEq, ByteArray.size_append, frontSize]; omega
  have trailerSize : endMark.size = 8 := rfl
  have endPos : (body ++ endMark).size - 8 = body.size := by
    rw [ByteArray.size_append, trailerSize]
    omega
  have trailer : (body ++ endMark).extract body.size (body ++ endMark).size = endMark :=
    ByteArray.extract_append_eq_right rfl ByteArray.size_append
  have allBytes : body ++ endMark = front ++ (suffixBytes ++ endMark) := by
    rw [bodyEq, ByteArray.append_assoc]
  have ⟨hm, hw, hh, hc, hcolor⟩ := headerRoundTrip h (suffixBytes ++ endMark) valid.1
  change read32 (front ++ (suffixBytes ++ endMark)) 0 = magic at hm
  rw [← allBytes] at hm hw hh hc hcolor
  have colorOK : ¬(byteAt (body ++ endMark) 13 > 1) := by rw [hcolor]; decide
  have loop := encodeLoop_roundTrip img.pixels h.channels h.pixelCount 0 initial
    emptyIndex emptyIndex 0 front endMark ByteArray.empty valid.1.2.2
    (by simpa only [Nat.zero_add] using valid.2.symm) (by decide) cache_initial
    (by simp [repeatPixel])
  simp only [Nat.add_zero, frontSize] at loop
  change decodeLoop (body ++ endMark) h.channels body.size h.pixelCount 14 initial
    emptyIndex ByteArray.empty = some img.pixels at loop
  simp only [encode, valid, if_true]
  change decode (body ++ endMark) = some img
  simp only [decode, endPos, hm, hw, hh, hc, trailer, Nat.not_lt.mpr bodySize,
    colorOK, decide_false, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, if_false]
  have headerEq : ({ width := h.width, height := h.height, channels := h.channels } : Header) = h := by
    cases h
    rfl
  rw [headerEq, if_pos valid.1]
  change (decodeLoop (body ++ endMark) h.channels body.size h.pixelCount 14 initial
    emptyIndex ByteArray.empty >>= fun pixels => some ⟨h, pixels⟩) = some img
  rw [loop]
  cases img
  rfl

end QOI
