import QOI.Fast.Common

namespace QOI.Fast.Buffer

-- Reuse a small, constant source block to initialize an already-reserved
-- byte array with bulk copies rather than a boxed array of the output size.
private def zeroBlock : ByteArray := ⟨Array.replicate 4096 0⟩

private def appendZeroBlocks (tail : Nat) : Nat → ByteArray → ByteArray
  | 0, out => zeroBlock.copySlice 0 out out.size tail false
  | blocks + 1, out =>
    appendZeroBlocks tail blocks (zeroBlock.copySlice 0 out out.size 4096 false)

/-- Allocate an exact-length buffer for indexed output. -/
def zeroed (size : Nat) : ByteArray :=
  appendZeroBlocks (size % 4096) (size / 4096) (ByteArray.emptyWithCapacity size)

private theorem copyZero_append (out : ByteArray) (n : Nat) (hn : n ≤ 4096) :
    zeroBlock.copySlice 0 out out.size n false = out ++ ⟨Array.replicate n 0⟩ := by
  rw [ByteArray.copySlice_eq_append, ByteArray.ext_iff]
  simp [zeroBlock, ← ByteArray.size_data, Nat.min_eq_left hn]

private theorem appendZeroBlocks_eq (tail blocks : Nat) (out : ByteArray) (htail : tail ≤ 4096) :
    appendZeroBlocks tail blocks out = out ++ ⟨Array.replicate (blocks * 4096 + tail) 0⟩ := by
  induction blocks generalizing out with
  | zero => simpa [appendZeroBlocks] using copyZero_append out tail htail
  | succ blocks ih =>
    rw [appendZeroBlocks, ih, copyZero_append out 4096 (Nat.le_refl _), ByteArray.append_assoc]
    congr 1
    rw [ByteArray.ext_iff, ByteArray.data_append, Array.replicate_append_replicate]
    congr 1
    omega

theorem zeroed_eq (size : Nat) : zeroed size = ⟨Array.replicate size 0⟩ := by
  rw [zeroed, appendZeroBlocks_eq _ _ _ (by omega)]
  change ByteArray.empty ++ ⟨Array.replicate (size / 4096 * 4096 + size % 4096) 0⟩ = _
  rw [ByteArray.empty_append, show size / 4096 * 4096 + size % 4096 = size by omega]

@[simp] theorem size_zeroed (size : Nat) : (zeroed size).size = size := by
  simp [zeroed_eq, ← ByteArray.size_data]

@[simp] theorem prefix_zeroed (size : Nat) : (zeroed size).extract 0 0 = ByteArray.empty := by
  simp

/-- Write a byte using a machine-word index into the reserved output. -/
@[inline] def write (out : ByteArray) (pos : USize) (byte : UInt8)
    (h : pos.toNat < out.size) : ByteArray :=
  out.uset pos byte h

theorem write_eq_set (out : ByteArray) (pos : USize) (byte : UInt8)
    (h : pos.toNat < out.size) : write out pos byte h = out.set pos.toNat byte h := by
  cases out
  rfl

@[simp] theorem size_write (out : ByteArray) (pos : USize) (byte : UInt8)
    (h : pos.toNat < out.size) : (write out pos byte h).size = out.size := by
  simp [write_eq_set, ← ByteArray.size_data]

theorem prefix_write (out : ByteArray) (pos : USize) (byte : UInt8)
    (h : pos.toNat < out.size) :
    (write out pos byte h).extract 0 (pos.toNat + 1) = (out.extract 0 pos.toNat).push byte := by
  rw [write_eq_set, ByteArray.set_eq_push_extract_append_extract h]
  apply ByteArray.extract_append_eq_left
  simp [← ByteArray.size_data] at *
  omega

@[inline] def pixelSize (rgba : Bool) : Nat :=
  if rgba then 4 else 3

/-- Append the pixel representation used by the decoder's byte-stream model. -/
@[inline] def appendPixel (out : ByteArray) (rgba : Bool) (p : Pixel) : ByteArray :=
  let out := ((out.push p.r).push p.g).push p.b
  if rgba then out.push p.a else out

private theorem offsetNat (pos : USize) (n : Nat) (h : pos.toNat + n < USize.size) :
    (pos + n.toUSize).toNat = pos.toNat + n := by
  rw [USize.toNat_add, Nat.toUSize, USize.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt h]

private theorem pixelBound (rgba : Bool) : 3 ≤ pixelSize rgba := by
  cases rgba <;> decide

/-- Write a pixel to a fixed-length output array. The bounds proofs are erased. -/
@[inline] def writePixel (out : ByteArray) (rgba : Bool) (p : Pixel) (pos : USize)
    (hs : out.size ≤ USize.size) (h : pos.toNat + pixelSize rgba ≤ out.size) : ByteArray :=
  have hp := pixelBound rgba
  have h1 : (pos + 1).toNat = pos.toNat + 1 := offsetNat pos 1 (by omega)
  have h2 : (pos + 2).toNat = pos.toNat + 2 := offsetNat pos 2 (by omega)
  let r := write out pos p.r (by omega)
  let g := write r (pos + 1) p.g (by simp only [r, size_write, h1]; omega)
  let b := write g (pos + 2) p.b (by simp only [g, r, size_write, h2]; omega)
  if hr : rgba then
    have h3 : (pos + 3).toNat = pos.toNat + 3 :=
      offsetNat pos 3 (by simp only [pixelSize, if_pos hr] at h; omega)
    write b (pos + 3) p.a (by
      simp only [pixelSize, if_pos hr] at h
      simp only [b, g, r, size_write, h3]
      omega)
  else b

@[simp] theorem size_writePixel (out : ByteArray) (rgba : Bool) (p : Pixel) (pos : USize)
    (hs : out.size ≤ USize.size) (h : pos.toNat + pixelSize rgba ≤ out.size) :
    (writePixel out rgba p pos hs h).size = out.size := by
  cases rgba <;> simp [writePixel, size_write]

/-- The filled prefix grows by exactly the pixel's bytes. -/
theorem prefix_writePixel (out : ByteArray) (rgba : Bool) (p : Pixel) (pos : USize)
    (hs : out.size ≤ USize.size) (h : pos.toNat + pixelSize rgba ≤ out.size) :
    (writePixel out rgba p pos hs h).extract 0 (pos.toNat + pixelSize rgba) =
      appendPixel (out.extract 0 pos.toNat) rgba p := by
  have h1 : (pos + 1).toNat = pos.toNat + 1 := offsetNat pos 1 (by
    have := pixelBound rgba
    omega)
  have h2 : (pos + 2).toNat = pos.toNat + 2 := offsetNat pos 2 (by
    have := pixelBound rgba
    omega)
  cases rgba
  · simp only [writePixel, appendPixel, pixelSize, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    rw [show pos.toNat + 3 = (pos + 2).toNat + 1 by omega, prefix_write, h2,
      show pos.toNat + 2 = (pos + 1).toNat + 1 by omega, prefix_write, h1, prefix_write]
  · have h3 : (pos + 3).toNat = pos.toNat + 3 := offsetNat pos 3 (by
      simp [pixelSize] at h
      omega)
    simp only [writePixel, appendPixel, pixelSize, ↓reduceDIte, ↓reduceIte]
    rw [show pos.toNat + 4 = (pos + 3).toNat + 1 by omega, prefix_write, h3,
      show pos.toNat + 3 = (pos + 2).toNat + 1 by omega, prefix_write, h2,
      show pos.toNat + 2 = (pos + 1).toNat + 1 by omega, prefix_write, h1, prefix_write]

/-- Convert the number of emitted pixels to output bytes and move the cursor. -/
@[inline] def advance (rgba : Bool) (pos count : USize) : USize :=
  pos + count * (if rgba then 4 else 3)

private theorem stride_toNat (rgba : Bool) :
    (if rgba then (4 : USize) else 3).toNat = pixelSize rgba := by
  cases rgba <;> simp only [pixelSize, Bool.false_eq_true, ↓reduceIte] <;>
    apply USize.toNat_ofNat_of_lt_32 <;> decide

theorem advance_toNat (rgba : Bool) (pos count : USize)
    (h : pos.toNat + count.toNat * pixelSize rgba < USize.size) :
    (advance rgba pos count).toNat = pos.toNat + count.toNat * pixelSize rgba := by
  have hmul : count.toNat * pixelSize rgba < USize.size := by omega
  rw [advance, USize.toNat_add, USize.toNat_mul, ← USize.size_eq_two_pow,
    stride_toNat, Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt h]

theorem advance_fits (rgba : Bool) (pos left count : USize) (size : Nat)
    (hleft : count ≤ left) (hroom : pos.toNat + left.toNat * pixelSize rgba ≤ size) :
    pos.toNat + count.toNat * pixelSize rgba ≤ size :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (show count.toNat ≤ left.toNat from hleft)) _) hroom

theorem advance_remaining (rgba : Bool) (pos left count : USize) (size : Nat)
    (hs : size < USize.size) (hleft : count ≤ left)
    (hroom : pos.toNat + left.toNat * pixelSize rgba ≤ size) :
    (advance rgba pos count).toNat + (left - count).toNat * pixelSize rgba =
      pos.toNat + left.toNat * pixelSize rgba := by
  rw [advance_toNat _ _ _ (Nat.lt_of_le_of_lt (advance_fits _ _ _ _ _ hleft hroom) hs),
    USize.toNat_sub_of_le _ _ hleft, Nat.sub_mul]
  have hh := Nat.mul_le_mul_right (pixelSize rgba) (show count.toNat ≤ left.toNat from hleft)
  omega

private theorem one_le_of_nonzero (count : USize) (h : count ≠ 0) : 1 ≤ count := by
  have hn : count.toNat ≠ 0 := fun hz => h (USize.toNat_inj.1 hz)
  rw [USize.le_iff_toNat_le, USize.toNat_one]
  omega

private theorem dec_lt (count : USize) (h : count ≠ 0) : (count - 1).toNat < count.toNat := by
  rw [USize.toNat_sub_of_le _ _ (one_le_of_nonzero count h), USize.toNat_one]
  have hn : count.toNat ≠ 0 := fun hz => h (USize.toNat_inj.1 hz)
  omega

/-- Write a run of identical pixels into the existing buffer. -/
def writeRun (out : ByteArray) (rgba : Bool) (p : Pixel) (pos count : USize)
    (hsize : out.size < USize.size) (hroom : pos.toNat + count.toNat * pixelSize rgba ≤ out.size) :
    ByteArray :=
  if hz : count = 0 then out
  else
    have hleft := one_le_of_nonzero count hz
    have hp : pos.toNat + pixelSize rgba ≤ out.size := by
      simpa [USize.toNat_one] using advance_fits rgba pos count 1 out.size hleft hroom
    let written := writePixel out rgba p pos (Nat.le_of_lt hsize) hp
    writeRun written rgba p (advance rgba pos 1) (count - 1)
      (by simpa [written] using hsize)
      (by simpa only [advance_remaining rgba pos count 1 out.size hsize hleft hroom,
        written, size_writePixel] using hroom)
termination_by count.toNat
decreasing_by exact dec_lt count hz

@[simp] theorem size_writeRun (out : ByteArray) (rgba : Bool) (p : Pixel) (pos count : USize)
    (hsize : out.size < USize.size) (hroom : pos.toNat + count.toNat * pixelSize rgba ≤ out.size) :
    (writeRun out rgba p pos count hsize hroom).size = out.size := by
  rw [writeRun.eq_def]
  split
  · rfl
  · rw [size_writeRun, size_writePixel]
termination_by count.toNat
decreasing_by rename_i h; exact dec_lt count h

/-- Append repeated pixels to the output prefix model. -/
def appendRun (rgba : Bool) (p : Pixel) : Nat → ByteArray → ByteArray
  | 0, out => out
  | count + 1, out => appendRun rgba p count (appendPixel out rgba p)

theorem prefix_writeRun (out : ByteArray) (rgba : Bool) (p : Pixel) (pos count : USize)
    (hsize : out.size < USize.size) (hroom : pos.toNat + count.toNat * pixelSize rgba ≤ out.size) :
    (writeRun out rgba p pos count hsize hroom).extract 0 (advance rgba pos count).toNat =
      appendRun rgba p count.toNat (out.extract 0 pos.toNat) := by
  rw [writeRun.eq_def]
  split
  · rename_i hz
    subst count
    simp [advance, appendRun]
  · rename_i hz
    have hleft := one_le_of_nonzero count hz
    have hRoomPixel := advance_fits rgba pos count 1 out.size hleft hroom
    have hEnd := advance_toNat rgba pos count (Nat.lt_of_le_of_lt hroom hsize)
    have hMid := advance_toNat rgba pos 1 (Nat.lt_of_le_of_lt hRoomPixel hsize)
    have hNext := advance_remaining rgba pos count 1 out.size hsize hleft hroom
    have hFinish := advance_toNat rgba (advance rgba pos 1) (count - 1) (by
      rw [hNext]
      exact Nat.lt_of_le_of_lt hroom hsize)
    rw [hNext, ← hEnd] at hFinish
    rw [← hFinish, prefix_writeRun, hMid, USize.toNat_one, Nat.one_mul, prefix_writePixel]
    have hnat : (count - 1).toNat = count.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ hleft, USize.toNat_one]
    have hn : count.toNat ≠ 0 := fun h => hz (USize.toNat_inj.1 h)
    conv =>
      rhs
      rw [show count.toNat = (count.toNat - 1) + 1 by omega, appendRun]
    rw [hnat]
termination_by count.toNat
decreasing_by exact dec_lt count (by assumption)

end QOI.Fast.Buffer
