import QOI.Fast.Common

namespace QOI.Fast

@[inline] private def laneHash (p : Pixel) : UInt8 :=
  -- The low halves cannot carry into the upper half. The upper half retains
  -- red*3 + green*5 + blue*7 + alpha*11 after the word arithmetic wraps.
  let even := p &&& (0x00ff00ff : UInt32)
  let odd := (p >>> 8) &&& (0x00ff00ff : UInt32)
  let lanes := even * 0x00030007 + odd * 0x0005000b
  ((lanes >>> 16).toUInt8) % 64

private theorem pair_mask (x : Nat) :
    x &&& 0x00ff00ff = x % 256 + (x / 65536 % 256) * 65536 := by
  have lo : (x &&& 0x00ff00ff) % 65536 = x % 256 := by
    rw [show (65536 : Nat) = 2^16 by decide, Nat.and_mod_two_pow]
    change x % 65536 &&& (2^8 - 1) = x % 256
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hi : (x &&& 0x00ff00ff) / 65536 = x / 65536 % 256 := by
    rw [show (65536 : Nat) = 2^16 by decide, Nat.and_div_two_pow]
    change x / 65536 &&& (2^8 - 1) = x / 65536 % 256
    rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem laneHash_eq (p : Pixel) : laneHash p = p.hash := by
  simp only [laneHash, Pixel.hash, Pixel.r, Pixel.g, Pixel.b, Pixel.a,
    ← UInt8.toNat_inj, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_add,
    UInt32.toNat_mul, UInt32.toNat_ofNat,
    UInt8.toNat_ofNat, UInt8.toNat_mul, UInt8.toNat_add, UInt8.toNat_mod, UInt32.toNat_toUInt8,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, pair_mask]
  rw [Nat.div_div_eq_div_mul]
  simp only [Nat.reduceMul]
  generalize hrEq : p.toNat % 256 = r
  generalize hgEq : p.toNat / 256 % 256 = g
  generalize hbEq : p.toNat / 65536 % 256 = b
  generalize haEq : p.toNat / 16777216 % 256 = a
  simp only [Nat.mod_add_mod, Nat.add_mod_mod,
    Nat.mod_mod_of_dvd _ (show 64 ∣ 256 by decide)]
  have hr : r < 256 := by omega
  have hg : g < 256 := by omega
  have hb : b < 256 := by omega
  have ha : a < 256 := by omega
  have expand :
      (r + b * 65536) * 196615 + (g + a * 65536) * 327691 =
        (7 * r + 11 * g) + (3 * r + 5 * g + 7 * b + 11 * a) * 65536 +
          (3 * b + 5 * a) * 4294967296 := by omega
  rw [expand, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : _ < 4294967296)]
  rw [Nat.add_mul_div_right _ _ (by decide)]
  rw [Nat.div_eq_of_lt (by omega : 7 * r + 11 * g < 65536), Nat.zero_add]
  congr 1
  omega

@[inline] private def colorSlot (p : Pixel) : USize :=
  (laneHash p).toUSize

private theorem colorSlot_eq (p : Pixel) : colorSlot p = p.slotU := by
  simp [colorSlot, laneHash_eq, Pixel.slotU]

@[inline] private def stride (rgba : Bool) : USize :=
  if rgba then 4 else 3

private theorem stride_toNat (rgba : Bool) : (stride rgba).toNat = if rgba then 4 else 3 := by
  cases rgba <;> simp [stride]

private theorem add_toNat (i d : USize) (h : i.toNat + d.toNat < USize.size) :
    (i + d).toNat = i.toNat + d.toNat :=
  USize.toNat_add i d |>.trans (Nat.mod_eq_of_lt h)

private theorem pred_toNat (n : USize) (positive : 0 < n.toNat) :
    (n - 1).toNat = n.toNat - 1 := by
  have h : (1 : USize) ≤ n := by
    simpa only [USize.le_iff_toNat_le, USize.toNat_one] using positive
  simpa only [USize.toNat_one] using USize.toNat_sub_of_le n 1 h

private theorem inputStep (rgba : Bool) (pos remaining : USize) (size : Nat)
    (hleft : 0 < remaining.toNat)
    (hsize : pos.toNat + remaining.toNat * (stride rgba).toNat = size) :
    pos.toNat + (stride rgba).toNat ≤ size ∧
      pos.toNat + (stride rgba).toNat + (remaining.toNat - 1) * (stride rgba).toNat = size := by
  simp only [stride_toNat] at *
  cases rgba <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_comm _ 3,
    Nat.mul_comm _ 4] at * <;> omega

@[inline] private def readWord (pixels : @& ByteArray) (rgba : Bool) (pos : USize)
    (hs : pixels.size < USize.size) (h : pos.toNat + (stride rgba).toNat ≤ pixels.size) : Pixel :=
  have h3 : pos.toNat + 3 ≤ pixels.size := by
    rw [stride_toNat] at h
    split at h <;> omega
  let r := pixels.uget pos (by omega)
  let g := pixels.uget (pos + 1) (by
    rw [add_toNat _ _ (by simp only [USize.reduceToNat]; omega)]
    simp only [USize.reduceToNat]
    omega)
  let b := pixels.uget (pos + 2) (by
    rw [add_toNat _ _ (by simp only [USize.reduceToNat]; omega)]
    simp only [USize.reduceToNat]
    omega)
  let a := if k : rgba then
    pixels.uget (pos + 3) (by
      rw [stride_toNat, if_pos k] at h
      rw [add_toNat _ _ (by simp only [USize.reduceToNat]; omega)]
      simp only [USize.reduceToNat]
      omega)
  else 255
  pack r g b a

@[inline] private def writeRun (out : ByteArray) (run : UInt8) : ByteArray :=
  if run == 0 then out else out.push (191 + run)

-- Keep the longer literal-emission paths out of the RUN and INDEX loop.
@[noinline] private def writeColor (out : ByteArray) (prev p : Pixel) : ByteArray :=
  if p.a == prev.a then
    let dr := p.r - prev.r
    let dg := p.g - prev.g
    let db := p.b - prev.b
    let rr := dr + 2
    let gg := dg + 2
    let bb := db + 2
    if rr < 4 ∧ gg < 4 ∧ bb < 4 then
      out.push (64 + rr * 16 + gg * 4 + bb)
    else
      let vg := dg + 32
      let rg := dr - dg + 8
      let bg := db - dg + 8
      if vg < 64 ∧ rg < 16 ∧ bg < 16 then
        (out.push (128 + vg)).push (rg * 16 + bg)
      else
        (((out.push 254).push p.r).push p.g).push p.b
  else
    ((((out.push 255).push p.r).push p.g).push p.b).push p.a

-- The input cursor and all remaining pixels cover exactly the source buffer.
-- This invariant supplies bounds for the direct byte loads.
private def encodeWords (pixels : @& ByteArray) (rgba : Bool) (hs : pixels.size < USize.size)
    (remaining pos : USize)
    (hsize : pos.toNat + remaining.toNat * (stride rgba).toNat = pixels.size)
    (prev : Pixel) (table : Cache) (run : UInt8) (out : ByteArray) : ByteArray :=
  if hz : remaining = 0 then
    writeRun out run
  else
    have hleft : 0 < remaining.toNat := by
      apply Nat.pos_of_ne_zero
      intro h
      exact hz (USize.toNat_inj.mp (by simpa using h))
    have step := inputStep rgba pos remaining pixels.size hleft hsize
    let p := readWord pixels rgba pos hs step.1
    let next := pos + stride rgba
    let left := remaining - 1
    have hpos : next.toNat = pos.toNat + (stride rgba).toNat :=
      add_toNat _ _ (Nat.lt_of_le_of_lt step.1 hs)
    have hrem : left.toNat = remaining.toNat - 1 := pred_toNat remaining hleft
    have hnext : next.toNat + left.toNat * (stride rgba).toNat = pixels.size := by
      rw [hpos, hrem]
      exact step.2
    if p == prev then
      if run == 61 then
        encodeWords pixels rgba hs left next hnext prev table 0 (out.push 253)
      else
        encodeWords pixels rgba hs left next hnext prev table (run + 1) out
    else
      let out := writeRun out run
      let slot := colorSlot p
      have slotFits : slot.toNat < 64 := by
        simpa only [slot, colorSlot_eq] using p.slotU_lt
      if table.lookupU slot slotFits == p then
        encodeWords pixels rgba hs left next hnext p table 0 (out.push slot.toUInt8)
      else
        encodeWords pixels rgba hs left next hnext p (table.storeU slot p slotFits) 0
          (writeColor out prev p)
termination_by remaining.toNat
decreasing_by all_goals rw [hrem]; omega

private theorem raw_size_bound (img : Image) (valid : img.Valid) :
    img.pixels.size ≤ 268435456 := by
  rcases valid with ⟨⟨⟨_, hw⟩, ⟨_, hh⟩, hc⟩, hsize⟩
  have hp := Nat.mul_le_mul hw hh
  have c : img.header.channels ≤ 4 := by omega
  rw [hsize]
  exact Nat.mul_le_mul hp c

/-- Encode RGB or RGBA pixels with a packed word and a fixed-size color cache. -/
def encode (img : Image) : Option ByteArray :=
  if valid : img.Valid then
    let header := img.header
    let rgba := header.channels == 4
    let count := header.pixelCount.toUSize
    have rawBound := raw_size_bound img valid
    have usizeBound := USize.le_size
    have pixelsFit : img.pixels.size < USize.size := by omega
    have pixelCountFit : header.pixelCount < USize.size := by
      have h := Nat.mul_le_mul valid.1.1.2 valid.1.2.1.2
      change img.header.width * img.header.height < USize.size
      omega
    have hstride : (stride rgba).toNat = header.channels := by
      rw [stride_toNat]
      rcases valid.1.2.2 with h | h <;> simp [rgba, header, h]
    have hs : (0 : USize).toNat + count.toNat * (stride rgba).toNat = img.pixels.size := by
      simp only [USize.toNat_zero, Nat.zero_add, hstride, count, Nat.toUSize,
        USize.toNat_ofNat_of_lt' pixelCountFit]
      exact valid.2.symm
    let output := ByteArray.emptyWithCapacity (22 + header.pixelCount * (header.channels + 1))
    let output := output ++ (QOI.headerList header).toByteArray
    some (encodeWords img.pixels rgba pixelsFit count 0 hs initial emptyCache 0 output ++ QOI.endMark)
  else
    none

private theorem uget_matches (pixels : ByteArray) (pos : USize)
    (h : pos.toNat < pixels.size) :
    pixels.uget pos h = QOI.byteAt pixels pos.toNat := by
  rw [QOI.byteAt, dif_pos h]
  rfl

private theorem readWord_matches (pixels : ByteArray) (rgba : Bool) (pos : USize)
    (hs : pixels.size < USize.size) (h : pos.toNat + (stride rgba).toNat ≤ pixels.size)
    (alpha : UInt8) (ha : rgba = false → alpha = 255) :
    toModel (readWord pixels rgba pos hs h) =
      QOI.readPixel pixels pos.toNat (stride rgba).toNat alpha := by
  have h3 : pos.toNat + 3 ≤ pixels.size := by
    rw [stride_toNat] at h
    split at h <;> omega
  have hg : (pos + 1).toNat = pos.toNat + 1 := by
    rw [add_toNat _ _ (by simp only [USize.reduceToNat]; omega)]
    simp only [USize.reduceToNat]
  have hb : (pos + 2).toNat = pos.toNat + 2 := by
    rw [add_toNat _ _ (by simp only [USize.reduceToNat]; omega)]
    simp only [USize.reduceToNat]
  cases rgba
  · simp [readWord, uget_matches, hg, hb, QOI.readPixel, stride_toNat, ha rfl]
  · have h4 : pos.toNat + 4 ≤ pixels.size := by simpa [stride_toNat] using h
    have hp : (pos + 3).toNat = pos.toNat + 3 := by
      rw [add_toNat _ _ (by simp only [USize.reduceToNat]; omega)]
      simp only [USize.reduceToNat]
    simp [readWord, uget_matches, hg, hb, hp, QOI.readPixel, stride_toNat]

private theorem writeRun_matches (out : ByteArray) (run : UInt8) :
    writeRun out run = QOI.flushRun out run.toNat := by
  by_cases h : run = 0
  · subst run
    rfl
  · have hn : run.toNat ≠ 0 := by
      intro h0
      exact h (UInt8.toNat_inj.mp (by simpa using h0))
    simp only [writeRun, beq_iff_eq, h, if_false, QOI.flushRun, hn]
    rw [UInt8.ofNat_add, UInt8.ofNat_toNat]
    rfl

private theorem emitNonRun_hit (out : ByteArray) (table : Array QOI.Pixel) (prev p : Pixel)
    (h : table[(toModel p).slot]?.getD default = toModel p) :
    QOI.emitNonRun out table (toModel prev) (toModel p) =
      (out.push p.slotU.toUInt8, table) := by
  simp only [QOI.emitNonRun, h, if_true]
  congr 1
private theorem emitNonRun_miss (out : ByteArray) (table : Array QOI.Pixel) (prev p : Pixel)
    (h : table[(toModel p).slot]?.getD default ≠ toModel p) :
    QOI.emitNonRun out table (toModel prev) (toModel p) =
      (writeColor out prev p, table.set! (toModel p).slot (toModel p)) := by
  simp only [QOI.emitNonRun, h, if_false]
  simp only [toModel, writeColor, beq_iff_eq]
  split
  · split
    · rfl
    · split <;> simp [QOI.writePixel]
  · simp [QOI.writePixel]

private theorem encodeWords_matches (pixels : ByteArray) (rgba : Bool) (hs : pixels.size < USize.size)
    (n : Nat) (remaining pos : USize)
    (hsize : pos.toNat + remaining.toNat * (stride rgba).toNat = pixels.size)
    (hn : remaining.toNat = n) (prev : Pixel) (table : Cache) (modelTable : Array QOI.Pixel)
    (run : UInt8) (out : ByteArray)
    (hcache : table.Agrees modelTable)
    (hrun : run.toNat ≤ 61) (ha : rgba = false → prev.a = 255) :
    encodeWords pixels rgba hs remaining pos hsize prev table run out =
      QOI.encodeLoop pixels (stride rgba).toNat n pos.toNat (toModel prev) modelTable run.toNat out := by
  induction n generalizing remaining pos prev table modelTable run out with
  | zero =>
    have hz : remaining = 0 := USize.toNat_inj.mp (by simpa using hn)
    rw [encodeWords.eq_def, dif_pos hz]
    exact writeRun_matches out run
  | succ n ih =>
    have hleft : 0 < remaining.toNat := by omega
    have hz : remaining ≠ 0 := by
      intro hh
      subst remaining
      simp at hn
    have step := inputStep rgba pos remaining pixels.size hleft hsize
    let p := readWord pixels rgba pos hs step.1
    have hp : toModel p = QOI.readPixel pixels pos.toNat (stride rgba).toNat (toModel prev).a :=
      readWord_matches pixels rgba pos hs step.1 prev.a ha
    have hpa : rgba = false → p.a = 255 := by
      intro h
      simp [p, readWord, h]
    let next := pos + stride rgba
    let left := remaining - 1
    have hpos : next.toNat = pos.toNat + (stride rgba).toNat :=
      add_toNat _ _ (Nat.lt_of_le_of_lt step.1 hs)
    have hrem : left.toNat = n := by
      simpa [left, hn] using pred_toNat remaining hleft
    have hnext : next.toNat + left.toNat * (stride rgba).toNat = pixels.size := by
      rw [hpos, hrem]
      simpa [hn] using step.2
    rw [encodeWords.eq_def, dif_neg hz, QOI.encodeLoop]
    dsimp only
    simp only [colorSlot_eq]
    change
      (if p == prev then
        if run == 61 then encodeWords pixels rgba hs left next hnext prev table 0 (out.push 253)
        else encodeWords pixels rgba hs left next hnext prev table (run + 1) out
      else
        if table.lookupU p.slotU p.slotU_lt == p then
          encodeWords pixels rgba hs left next hnext p table 0 ((writeRun out run).push p.slotU.toUInt8)
        else encodeWords pixels rgba hs left next hnext p (table.storeU p.slotU p p.slotU_lt) 0
          (writeColor (writeRun out run) prev p)) = _
    rw [← hp]
    by_cases same : p = prev
    · simp only [beq_iff_eq, same, if_true]
      by_cases full : run = 61
      · subst run
        simp only [if_true]
        rw [ih left next hnext hrem prev table modelTable 0 _ hcache (by decide) ha, hpos]
        rfl
      · have hfull : run.toNat ≠ 61 := by
          intro hh
          apply full
          rw [← UInt8.toNat_inj]
          simpa using hh
        have hrun' : (run + 1).toNat = run.toNat + 1 := by
          simp only [UInt8.toNat_add, UInt8.toNat_one, Nat.reducePow]
          omega
        simp only [full, hfull, if_false]
        rw [ih left next hnext hrem prev table modelTable (run + 1) _ hcache
          (by rw [hrun']; omega) ha, hpos, hrun']
    · have mSame : toModel p ≠ toModel prev := fun h => same (toModel_injective h)
      simp only [beq_iff_eq, same, mSame, if_false, writeRun_matches]
      have lookup := lookupU_agrees hcache p.slotU p.slotU_lt
      rw [slotU_toNat] at lookup
      by_cases hit : table.lookupU p.slotU p.slotU_lt = p
      · have modelHit := lookup.symm.trans (congrArg toModel hit)
        rw [if_pos hit, emitNonRun_hit _ _ _ _ modelHit]
        rw [ih left next hnext hrem p table modelTable 0 _ hcache (by decide) hpa, hpos]
        rfl
      · have modelMiss : modelTable[(toModel p).slot]?.getD default ≠ toModel p := by
          intro he
          exact hit (toModel_injective (lookup.trans he))
        rw [if_neg hit, emitNonRun_miss _ _ _ _ modelMiss]
        have store := storeU_agrees hcache p.slotU p p.slotU_lt
        rw [slotU_toNat] at store
        rw [ih left next hnext hrem p _ _ 0 _ store (by decide) hpa, hpos]
        rfl

/-- The packed encoder emits exactly the bytes of the verified encoder. -/
theorem encode_eq (img : Image) : encode img = QOI.encode img := by
  by_cases h : img.Valid
  · simp only [encode, QOI.encode, dif_pos h, if_pos h, QOI.encodeBody]
    have hc : img.header.pixelCount < USize.size := by
      have hmul := Nat.mul_le_mul h.1.1.2 h.1.2.1.2
      have usizeBound := USize.le_size
      unfold Header.pixelCount
      omega
    have hn : img.header.pixelCount.toUSize.toNat = img.header.pixelCount :=
      USize.toNat_ofNat_of_lt' hc
    have hstride : (stride (img.header.channels == 4)).toNat = img.header.channels := by
      rw [stride_toNat]
      rcases h.1.2.2 with c | c <;> simp [c]
    rw [encodeWords_matches (n := img.header.pixelCount) _ _ _ _ _ _ hn _ _ _ _ _
      emptyCache_agrees (by decide) (fun _ => rfl), hstride, toModel_initial]
    rfl
  · simp only [encode, QOI.encode, dif_neg h, if_neg h]

end QOI.Fast
