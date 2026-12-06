import QOI.Experiments.Input
import QOI.Experiments.Writer

namespace QOI.Experiments

open Fast.EncodeCore Writer

@[inline] private def nextPos (pos : USize) : USize :=
  if pos ≤ 4087 then pos else 0

@[inline] private def nextOutput (dest : ByteArray) (page : @& ByteArray) (pos : USize) :
    ByteArray :=
  if pos ≤ 4087 then dest else commit dest page pos

private theorem nextPos_room (pos : USize) : (nextPos pos).toNat + 9 ≤ 4096 := by
  unfold nextPos
  split
  · rename_i h
    rw [USize.le_iff_toNat_le] at h
    simp only [USize.reduceToNat] at h
    omega
  · decide

private def finalize (out : ByteArray) (pos : USize) (run : UInt8)
    (small : out.size < USize.size) (room : pos.toNat + 9 ≤ out.size) (dest : ByteArray) :
    ByteArray :=
  let w := emitRun out pos run small (by omega)
  commit dest w.bytes w.pos ++ QOI.endMark

-- The input cursor and all remaining pixels cover exactly the source buffer.
-- This invariant supplies bounds for the direct byte loads.
private def encodeWords (pixels : @& ByteArray) (rgba : Bool) (hs : pixels.size < USize.size)
    (remaining pos : USize)
    (hsize : pos.toNat + remaining.toNat * (stride rgba).toNat = pixels.size)
    (prev : Fast.Pixel) (table : Fast.Cache) (run : UInt8) (out : ByteArray) (outPos : USize)
    (pageSize : out.size = 4096)
    (room : outPos.toNat + 9 ≤ out.size) (dest : ByteArray) : ByteArray :=
  have hPlat := USize.le_size
  have small : out.size < USize.size := by omega
  if hz : remaining = 0 then
    finalize out outPos run small room dest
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
        let dest := nextOutput dest w.bytes w.pos
        encodeWords pixels rgba hs left next hnext prev table 0 w.bytes (nextPos w.pos)
          (w.sameSize.trans pageSize) (by rw [w.sameSize.trans pageSize]; exact nextPos_room w.pos) dest
      else
        encodeWords pixels rgba hs left next hnext prev table (run + 1) out outPos
          pageSize room dest
    else
      -- Keep the cursor and buffer separate so code generation avoids allocating
      -- a pair on every changed pixel.
      let cursor := if run == 0 then outPos else outPos + 1
      let buffer := if run == 0 then out else Fast.Buffer.write out outPos (191 + run) (by omega)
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
        let dest := nextOutput dest written.bytes written.pos
        have hSize : written.bytes.size = 4096 := written.sameSize.trans (hwSize.trans pageSize)
        encodeWords pixels rgba hs left next hnext p table 0 written.bytes (nextPos written.pos)
          hSize (by rw [hSize]; exact nextPos_room written.pos) dest
      else
        let written := emitColor buffer cursor prev p smallW (by rw [hwSize]; omega)
        let dest := nextOutput dest written.bytes written.pos
        have hSize : written.bytes.size = 4096 := written.sameSize.trans (hwSize.trans pageSize)
        encodeWords pixels rgba hs left next hnext p (table.storeU slot p slotFits) 0
          written.bytes (nextPos written.pos) hSize
          (by rw [hSize]; exact nextPos_room written.pos) dest
termination_by remaining.toNat
decreasing_by all_goals rw [hrem]; omega

/-- Experimental encoder that reuses a 4 KiB staging buffer. -/
def encodeStaged (img : Image) : Option ByteArray :=
  if valid : img.Valid then
    let input := prepare img valid
    let header := img.header
    let output := ByteArray.emptyWithCapacity (22 + header.pixelCount * (header.channels + 1))
    let output := output ++ (QOI.headerList header).toByteArray
    let page := Fast.Buffer.zeroed 4096
    have pageSize : page.size = 4096 := Fast.Buffer.size_zeroed _
    have pageRoom : (0 : USize).toNat + 9 ≤ page.size := by simp [page]
    some (encodeWords img.pixels input.rgba input.pixelsFit input.count 0 input.exactSize Fast.initial Fast.emptyCache 0 page 0
      pageSize pageRoom output)
  else
    none

end QOI.Experiments
