import QOI.Experiments.Input
import QOI.Experiments.Writer

namespace QOI.Experiments

open Fast.EncodeCore Writer

private def finalize (out : ByteArray) (pos : USize) (run : UInt8)
    (small : out.size < USize.size) (room : pos.toNat + 9 ≤ out.size) :
    ByteArray :=
  let w := emitRun out pos run small (by omega)
  let out := QOI.endMark.copySlice 0 w.bytes w.pos.toNat 8 false
  out.extract 0 (w.pos.toNat + 8)

-- The input cursor and all remaining pixels cover exactly the source buffer.
-- This invariant supplies bounds for the direct byte loads.
private def encodeWords (pixels : @& ByteArray) (rgba : Bool) (hs : pixels.size < USize.size)
    (remaining pos : USize)
    (hsize : pos.toNat + remaining.toNat * (stride rgba).toNat = pixels.size)
    (prev : Fast.Pixel) (table : Fast.Cache) (run : UInt8) (out : ByteArray) (outPos : USize)
    (small : out.size < USize.size)
    (room : outPos.toNat + remaining.toNat * 6 + 9 ≤ out.size) : ByteArray :=
  if hz : remaining = 0 then
    finalize out outPos run small (by simp [hz] at room; omega)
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
        let w := (Written.begin out outPos).append 253 small (by omega)
        have hw := w.bound
        encodeWords pixels rgba hs left next hnext prev table 0 w.bytes w.pos
          (by rwa [w.sameSize]) (by rw [w.sameSize, hrem]; omega)
      else
        encodeWords pixels rgba hs left next hnext prev table (run + 1) out outPos
          small (by rw [hrem]; omega)
    else
      -- Keep the cursor and buffer separate so code generation avoids allocating
      -- a pair on every changed pixel.
      let cursor := runCursor outPos run
      let buffer := runBuffer out outPos run (by omega)
      have hw : cursor.toNat ≤ outPos.toNat + 1 := runCursor_bound outPos run (by omega)
      have hwSize : buffer.size = out.size := size_runBuffer ..
      have smallW : buffer.size < USize.size := by rwa [hwSize]
      let slot := colorSlot p
      have slotFits : slot.toNat < 64 := by
        simpa only [slot, colorSlot_eq] using p.slotU_lt
      if table.lookupU slot slotFits == p then
        let written := (Written.begin buffer cursor).append slot.toUInt8 smallW (by
          rw [hwSize]
          omega)
        have hh := written.bound
        encodeWords pixels rgba hs left next hnext p table 0 written.bytes written.pos
          (by rwa [written.sameSize]) (by rw [written.sameSize, hrem]; omega)
      else
        let written := emitColor buffer cursor prev p smallW (by rw [hwSize]; omega)
        have hh := written.bound
        encodeWords pixels rgba hs left next hnext p (table.storeU slot p slotFits) 0
          written.bytes written.pos (by rwa [written.sameSize])
          (by rw [written.sameSize, hrem]; omega)
termination_by remaining.toNat
decreasing_by all_goals rw [hrem]; omega

/-- Experimental encoder that writes into one fixed-size allocation. -/
def encodeIndexed (img : Image) : Option ByteArray :=
  if valid : img.Valid then
    let input := prepare img valid
    let header := img.header
    let capacity := 23 + header.pixelCount * 6
    let zero := Fast.Buffer.zeroed capacity
    let headerBytes := (QOI.headerList header).toByteArray
    let output := headerBytes.copySlice 0 zero 0 14 false
    have hpre : headerBytes.size = 14 := by simp [headerBytes, QOI.headerList]
    have hout : output.size = capacity := by
      change (headerBytes.copySlice 0 zero 0 14 false).size = capacity
      rw [ByteArray.copySlice_eq_append]
      simp [zero, hpre, capacity]
      omega
    have hPlat := USize.le_size
    have hcount := Nat.mul_le_mul valid.1.1.2 valid.1.2.1.2
    have hcapacity : capacity < USize.size := by
      change 23 + img.header.width * img.header.height * 6 < USize.size
      omega
    have hstart : (14 : USize).toNat + input.count.toNat * 6 + 9 ≤ output.size := by
      rw [hout]
      have hc : img.header.pixelCount < USize.size := by
        change img.header.width * img.header.height < USize.size
        omega
      change (14 : USize).toNat + img.header.pixelCount.toUSize.toNat * 6 + 9 ≤
        23 + img.header.pixelCount * 6
      simp only [USize.reduceToNat, Nat.toUSize, USize.toNat_ofNat_of_lt' hc]
      omega
    some (encodeWords img.pixels input.rgba input.pixelsFit input.count 0 input.exactSize Fast.initial Fast.emptyCache 0 output 14 (by rwa [hout]) hstart)
  else
    none

end QOI.Experiments
