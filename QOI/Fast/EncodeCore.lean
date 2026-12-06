import QOI.Fast.Common

/-! Packed pixel and input-cursor helpers used by the encoders. -/

namespace QOI.Fast.EncodeCore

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

@[inline] def colorSlot (p : Pixel) : USize :=
  (laneHash p).toUSize

theorem colorSlot_eq (p : Pixel) : colorSlot p = p.slotU := by
  simp [colorSlot, laneHash_eq, Pixel.slotU]

@[inline] def stride (rgba : Bool) : USize :=
  if rgba then 4 else 3

theorem stride_toNat (rgba : Bool) : (stride rgba).toNat = if rgba then 4 else 3 := by
  cases rgba <;> simp [stride]

theorem add_toNat (i d : USize) (h : i.toNat + d.toNat < USize.size) :
    (i + d).toNat = i.toNat + d.toNat :=
  USize.toNat_add i d |>.trans (Nat.mod_eq_of_lt h)

theorem pred_toNat (n : USize) (positive : 0 < n.toNat) :
    (n - 1).toNat = n.toNat - 1 := by
  have h : (1 : USize) ≤ n := by
    simpa only [USize.le_iff_toNat_le, USize.toNat_one] using positive
  simpa only [USize.toNat_one] using USize.toNat_sub_of_le n 1 h

theorem inputStep (rgba : Bool) (pos remaining : USize) (size : Nat)
    (hleft : 0 < remaining.toNat)
    (hsize : pos.toNat + remaining.toNat * (stride rgba).toNat = size) :
    pos.toNat + (stride rgba).toNat ≤ size ∧
      pos.toNat + (stride rgba).toNat + (remaining.toNat - 1) * (stride rgba).toNat = size := by
  simp only [stride_toNat] at *
  cases rgba <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_comm _ 3,
    Nat.mul_comm _ 4] at * <;> omega

@[inline] def readWord (pixels : @& ByteArray) (rgba : Bool) (pos : USize)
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

theorem raw_size_bound (img : Image) (valid : img.Valid) :
    img.pixels.size ≤ 268435456 := by
  rcases valid with ⟨⟨⟨_, hw⟩, ⟨_, hh⟩, hc⟩, hsize⟩
  have hp := Nat.mul_le_mul hw hh
  have c : img.header.channels ≤ 4 := by omega
  rw [hsize]
  exact Nat.mul_le_mul hp c

end QOI.Fast.EncodeCore
