import QOI.Fast.EncodeCore

namespace QOI.Experiments

open Fast.EncodeCore

/-- Prepared dimensions and erased bounds for one valid pixel buffer. -/
structure Input (img : Image) where
  rgba : Bool
  count : USize
  pixelsFit : img.pixels.size < USize.size
  exactSize : (0 : USize).toNat + count.toNat * (stride rgba).toNat = img.pixels.size

@[inline] def prepare (img : Image) (valid : img.Valid) : Input img :=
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
  ⟨rgba, count, pixelsFit, hs⟩

end QOI.Experiments
