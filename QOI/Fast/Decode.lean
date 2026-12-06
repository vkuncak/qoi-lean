import QOI.Fast.Buffer

namespace QOI.Fast

private theorem cursor_one_toNat : (1 : USize).toNat = 1 :=
  USize.toNat_ofNat_of_lt_32 (by decide)

private theorem cursor_one_pos : 0 < (1 : USize).toNat := by rw [cursor_one_toNat]; decide

private theorem cursor_one_lt (n : USize) (h : n ≠ 0) : 1 ≤ n := by
  have hn : n.toNat ≠ 0 := fun hz => h (USize.toNat_inj.1 hz)
  rw [USize.le_iff_toNat_le, cursor_one_toNat]
  omega

private theorem cursor_sub_lt (a b : USize) (hab : b ≤ a) (hb : 0 < b.toNat) :
    (a - b).toNat < a.toNat := by
  rw [USize.toNat_sub_of_le _ _ hab]
  have hn : b.toNat ≤ a.toNat := hab
  omega

private theorem advance_room (rgba : Bool) (pos left count : USize) (size : Nat)
    (hleft : count ≤ left) (hroom : pos.toNat + left.toNat * Buffer.pixelSize rgba ≤ size) :
    pos.toNat + count.toNat * Buffer.pixelSize rgba ≤ size := by
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show count.toNat ≤ left.toNat from hleft)) _) hroom

-- Framing leaves eight trailer bytes in the input. A tag inside the body
-- therefore permits all four operand loads, even for a truncated last chunk.
@[inline] private def peekOperand (bytes : @& ByteArray) (pos : USize) (off : Nat)
    (h : pos.toNat + off < bytes.size) : UInt8 :=
  bytes.uget (pos + USize.ofNat off) (by
    rw [USize.toNat_add, USize.toNat_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _)
      (Nat.add_le_add_left (Nat.mod_le _ _) _)) h)

@[inline] private def diffPixel (p : Pixel) (tag : UInt8) : Pixel :=
  pack (p.r + (tag / 16 % 4) - 2) (p.g + (tag / 4 % 4) - 2)
    (p.b + (tag % 4) - 2) p.a

@[inline] private def lumaPixel (p : Pixel) (tag payload : UInt8) : Pixel :=
  let dg := tag % 64 - 32
  pack (p.r + dg + payload / 16 - 8) (p.g + dg)
    (p.b + dg + payload % 16 - 8) p.a

@[inline] private def nonRunWidth (tag : UInt8) : USize :=
  if tag = 255 then 5
  else if tag = 254 then 4
  else if 128 ≤ tag then 2
  else 1

@[inline] private def parseColor (bytes : @& ByteArray) (pos : USize) (prev : Pixel)
    (table : @& Cache) (tag : UInt8) (h : pos.toNat + 4 < bytes.size) : Pixel :=
  if tag = 255 then
    pack (peekOperand bytes pos 1 (by omega)) (peekOperand bytes pos 2 (by omega))
      (peekOperand bytes pos 3 (by omega)) (peekOperand bytes pos 4 h)
  else if tag = 254 then
    pack (peekOperand bytes pos 1 (by omega)) (peekOperand bytes pos 2 (by omega))
      (peekOperand bytes pos 3 (by omega)) prev.a
  else if hi : tag < 64 then
    table.lookupU tag.toUSize (by simpa using (show tag.toNat < 64 from hi))
  else if tag < 128 then diffPixel prev tag
  else lumaPixel prev tag (peekOperand bytes pos 1 (by omega))

private theorem runLength_toNat (tag : UInt8) (htag : 192 ≤ tag) :
    (tag - 191).toUSize.toNat = tag.toNat - 191 := by
  have hlo : (191 : UInt8) ≤ tag := by
    have hnat : 192 ≤ tag.toNat := htag
    change 191 ≤ tag.toNat
    omega
  rw [UInt8.toNat_toUSize, UInt8.toNat_sub_of_le _ _ hlo]
  rfl

private def decodeChunks (bytes : @& ByteArray) (rgba : Bool) (endPos : USize)
    (hEnd : endPos.toNat + 8 = bytes.size) (left pos : USize) (prev : Pixel)
    (table : Cache) (outPos : USize) (out : ByteArray) (hSize : out.size < USize.size)
    (hRoom : outPos.toNat + left.toNat * Buffer.pixelSize rgba ≤ out.size) : Option ByteArray :=
  if hz : left = 0 then
    if pos = endPos then some out else none
  else if hp : pos < endPos then
    have hpos : pos.toNat < endPos.toNat := hp
    let tag := bytes.uget pos (by omega)
    if ht : 192 ≤ tag ∧ tag < 254 then
      let run := (tag - 191).toUSize
      if hr : run ≤ left then
        let slot := prev.slotU
        let table := table.storeU slot prev (Pixel.slotU_lt prev)
        have hRoomRun := advance_room rgba outPos left run out.size hr hRoom
        let written := Buffer.writeRun out rgba prev outPos run hSize hRoomRun
        have hWritten := Buffer.size_writeRun out rgba prev outPos run hSize hRoomRun
        decodeChunks bytes rgba endPos hEnd (left - run) (pos + 1) prev table
          (Buffer.advance rgba outPos run) written (by simpa [written, hWritten] using hSize)
          (by simpa only [written, hWritten,
            Buffer.advance_remaining rgba outPos left run out.size hSize hr hRoom] using hRoom)
      else none
    else
      let width := nonRunWidth tag
      let next := pos + width
      if next ≤ endPos then
        let p := parseColor bytes pos prev table tag (by omega)
        let slot := p.slotU
        let table := table.storeU slot p (Pixel.slotU_lt p)
        have hleft := cursor_one_lt left hz
        have hp : outPos.toNat + Buffer.pixelSize rgba ≤ out.size := by
          simpa [cursor_one_toNat] using advance_room rgba outPos left 1 out.size hleft hRoom
        let written := Buffer.writePixel out rgba p outPos (Nat.le_of_lt hSize) hp
        decodeChunks bytes rgba endPos hEnd (left - 1) next p table
          (Buffer.advance rgba outPos 1) written (by simpa [written] using hSize)
          (by simpa only [written, Buffer.size_writePixel,
            Buffer.advance_remaining rgba outPos left 1 out.size hSize hleft hRoom] using hRoom)
      else none
  else none
termination_by left.toNat
decreasing_by
  · apply cursor_sub_lt _ _ hr
    change 0 < (tag - 191).toUSize.toNat
    rw [runLength_toNat tag ht.1]
    have hn : 192 ≤ tag.toNat := ht.1
    omega
  · exact cursor_sub_lt _ _ (cursor_one_lt left hz) cursor_one_pos

private theorem pixelCount_lt_usize {h : Header} (valid : h.Valid) :
    h.pixelCount < USize.size := by
  have hn : h.pixelCount ≤ 8192 * 8192 :=
    Nat.mul_le_mul valid.1.2 valid.2.1.2
  exact Nat.lt_of_le_of_lt hn (by
    have := USize.le_size
    omega)

private theorem pixelBytes_lt_usize {h : Header} (valid : h.Valid) :
    h.pixelCount * h.channels < USize.size := by
  have hcount : h.pixelCount ≤ 8192 * 8192 :=
    Nat.mul_le_mul valid.1.2 valid.2.1.2
  have hch : h.channels ≤ 4 := by have := valid.2.2; omega
  have htotal := Nat.mul_le_mul hcount hch
  have := USize.le_size
  omega

private theorem mode_pixelSize {h : Header} (hv : h.Valid) :
    Buffer.pixelSize (h.channels == 4) = h.channels := by
  rcases hv.2.2 with hc | hc <;> simp [Buffer.pixelSize, hc]

private def decodeSized (bytes : @& ByteArray) (h : Header) (valid : h.Valid)
    (hs : bytes.size < USize.size) (hroom : bytes.size - 8 + 8 = bytes.size) :
    Option ByteArray :=
  let endPos := bytes.size - 8
  let endCursor := USize.ofNat endPos
  let remaining := USize.ofNat h.pixelCount
  let capacity := h.pixelCount * h.channels
  let output := Buffer.zeroed capacity
  have hpix := pixelCount_lt_usize valid
  have hc := mode_pixelSize valid
  have hcap := pixelBytes_lt_usize valid
  decodeChunks bytes (h.channels == 4) endCursor
    (by
      change (USize.ofNat endPos).toNat + 8 = bytes.size
      rw [USize.toNat_ofNat_of_lt' (by omega : endPos < USize.size)]
      exact hroom)
    remaining 14 initial emptyCache 0 output
    (by simpa [output] using hcap)
    (by simp [remaining, output, capacity, hc, USize.toNat_ofNat_of_lt' hpix])

/-- Decode QOI using packed pixels, a fixed color cache, and machine-word cursors. -/
def decode (bytes : ByteArray) : Option Image := do
  if hs : bytes.size < USize.size then
    let endPos := bytes.size - 8
    if hframe : endPos < 14 || QOI.read32 bytes 0 != QOI.magic || QOI.byteAt bytes 13 > 1 ||
        (bytes.extract endPos bytes.size).data != QOI.endMark.data then
      none
    else
      let h : Header := ⟨QOI.read32 bytes 4, QOI.read32 bytes 8, (QOI.byteAt bytes 12).toNat⟩
      if valid : h.Valid then
        if h.pixelCount > 62 * (endPos - 14) then
          QOI.decode bytes
        else
          have hroom : endPos + 8 = bytes.size := by
            have hpos : ¬endPos < 14 := by
              intro h
              exact hframe (by simp [h])
            omega
          let pixels ← decodeSized bytes h valid hs hroom
          some ⟨h, pixels⟩
      else none
  else QOI.decode bytes

/-! ### Agreement with the baseline decoder -/

private theorem cursor_nat (n : Nat) (h : n < 4294967296) :
    (USize.ofNat n).toNat = n := USize.toNat_ofNat_of_lt_32 h

private theorem cursor_zero_toNat : (0 : USize).toNat = 0 := cursor_nat 0 (by decide)
private theorem cursor_two_toNat : (2 : USize).toNat = 2 := cursor_nat 2 (by decide)
private theorem cursor_four_toNat : (4 : USize).toNat = 4 := cursor_nat 4 (by decide)
private theorem cursor_five_toNat : (5 : USize).toNat = 5 := cursor_nat 5 (by decide)
private theorem cursor_fourteen_toNat : (14 : USize).toNat = 14 := cursor_nat 14 (by decide)

private theorem cursor_add_exact (pos off : USize)
    (h : pos.toNat + off.toNat < USize.size) :
    (pos + off).toNat = pos.toNat + off.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt h]

private theorem writeDecodedPixel_eq (out : ByteArray) (rgba : Bool) (p : Pixel) :
    Buffer.appendPixel out rgba p = QOI.writePixel out (Buffer.pixelSize rgba) (toModel p) := by
  cases rgba <;> rfl

private theorem appendRun_eq (rgba : Bool) (p : Pixel) (run : Nat) (out : ByteArray) :
    Buffer.appendRun rgba p run out = QOI.repeatPixel (Buffer.pixelSize rgba) (toModel p) run out := by
  induction run generalizing out with
  | zero => rfl
  | succ run ih =>
    rw [Buffer.appendRun, QOI.repeatPixel, ih, writeDecodedPixel_eq]

private theorem loadEq (bytes : ByteArray) (pos : USize) (h : pos.toNat < bytes.size) :
    bytes.uget pos h = QOI.byteAt bytes pos.toNat := by
  rw [QOI.byteAt, dif_pos h]
  cases bytes
  rfl

private theorem peekOperand_eq (bytes : ByteArray) (pos : USize) (off : Nat)
    (h : pos.toNat + off < bytes.size) (hs : bytes.size < USize.size) :
    peekOperand bytes pos off h = QOI.byteAt bytes (pos.toNat + off) := by
  unfold peekOperand
  rw [loadEq]
  rw [cursor_add_exact, USize.toNat_ofNat_of_lt' (by omega : off < USize.size)]
  rw [USize.toNat_ofNat_of_lt' (by omega : off < USize.size)]
  omega

private theorem nonRunWidth_le (tag : UInt8) : (nonRunWidth tag).toNat ≤ 5 := by
  unfold nonRunWidth
  repeat' first | split | simp only [cursor_one_toNat, cursor_two_toNat,
    cursor_four_toNat, cursor_five_toNat] | omega

private theorem parseColor_eq (bytes : ByteArray) (pos : USize) (prev : Pixel)
    (table : Cache) (slowTable : Array QOI.Pixel) (tag : UInt8)
    (htable : table.Agrees slowTable) (h : pos.toNat + 4 < bytes.size)
    (hs : bytes.size < USize.size) (hnr : ¬(192 ≤ tag ∧ tag < 254)) :
    (toModel (parseColor bytes pos prev table tag h), (nonRunWidth tag).toNat) =
      QOI.parseNonRun bytes pos.toNat (toModel prev) slowTable tag := by
  unfold parseColor nonRunWidth QOI.parseNonRun
  by_cases t255 : tag = 255
  · subst tag
    simp [show ¬((255 : UInt8) < 64) by decide, show ¬((255 : UInt8) < 128) by decide,
      show ¬((255 : UInt8) < 192) by decide, show (255 : UInt8) ≠ 254 by decide,
      QOI.readPixel, Nat.add_assoc, cursor_five_toNat, peekOperand_eq _ _ _ _ hs]
  by_cases t254 : tag = 254
  · subst tag
    simp [t255, show ¬((254 : UInt8) < 64) by decide,
      show ¬((254 : UInt8) < 128) by decide, show ¬((254 : UInt8) < 192) by decide,
      QOI.readPixel, Nat.add_assoc, cursor_four_toNat, peekOperand_eq _ _ _ _ hs, toModel]
  by_cases t64 : tag < 64
  · have th : ¬ 128 ≤ tag := by
      have ht : tag.toNat < 64 := t64
      change ¬128 ≤ tag.toNat
      omega
    simp [t255, t254, t64, th, cursor_one_toNat, lookupU_agrees htable]
  by_cases t128 : tag < 128
  · simp [t255, t254, t64, t128, UInt8.not_le.mpr t128, cursor_one_toNat,
      diffPixel, QOI.applyDiff, toModel]
  have t192 : tag < 192 := by
    have hmax : tag.toNat < 256 := tag.toNat_lt
    have hne254 : tag.toNat ≠ 254 := fun hz => t254 (UInt8.toNat_inj.mp hz)
    have hne255 : tag.toNat ≠ 255 := fun hz => t255 (UInt8.toNat_inj.mp hz)
    have hlo : ¬(192 ≤ tag.toNat ∧ tag.toNat < 254) := hnr
    change tag.toNat < 192
    omega
  simp [t255, t254, t64, t128, t192, UInt8.not_lt.mp t128, cursor_two_toNat,
    lumaPixel, QOI.applyLuma, peekOperand_eq _ _ _ _ hs, toModel]


private theorem decodeChunks_eq (bytes : ByteArray) (rgba : Bool) (endPos : USize)
    (hEnd : endPos.toNat + 8 = bytes.size) (hs : bytes.size < USize.size)
    (left pos : USize) (prev : Pixel) (table : Cache) (slowTable : Array QOI.Pixel)
    (outPos : USize) (out : ByteArray) (hSize : out.size < USize.size)
    (hRoom : outPos.toNat + left.toNat * Buffer.pixelSize rgba ≤ out.size)
    (hExact : outPos.toNat + left.toNat * Buffer.pixelSize rgba = out.size)
    (htable : table.Agrees slowTable) :
    decodeChunks bytes rgba endPos hEnd left pos prev table outPos out hSize hRoom =
      QOI.decodeLoop bytes (Buffer.pixelSize rgba) endPos.toNat left.toNat pos.toNat
        (toModel prev) slowTable (out.extract 0 outPos.toNat) := by
  generalize hn : left.toNat = n
  induction n using Nat.strongRecOn generalizing left pos prev table slowTable outPos out with
  | ind n ih =>
    rw [decodeChunks.eq_def, QOI.decodeLoop.eq_def]
    by_cases hz : left = 0
    · have hn0 : n = 0 := by rw [← hn, hz, cursor_zero_toNat]
      have hout : outPos.toNat = out.size := by simpa [hz, cursor_zero_toNat] using hExact
      simp [hz, hn0, USize.toNat_inj, hout]
    have hn0 : n ≠ 0 := by
      intro h
      apply hz
      apply USize.toNat_inj.mp
      rw [hn, h, cursor_zero_toNat]
    simp only [dif_neg hz, dif_neg hn0]
    by_cases hp : pos < endPos
    · have hpN : pos.toNat < endPos.toNat := hp
      have hpN' : ¬ endPos.toNat ≤ pos.toNat := Nat.not_le.mpr hpN
      have hload : pos.toNat < bytes.size := by omega
      let tag := bytes.uget pos hload
      have ht : QOI.byteAt bytes pos.toNat = tag := (loadEq bytes pos hload).symm
      simp only [dif_pos hp, if_neg hpN', ht]
      by_cases hr : 192 ≤ tag ∧ tag < 254
      · let run := (tag - 191).toUSize
        have hrFast : 192 ≤ bytes.uget pos hload ∧ bytes.uget pos hload < 254 := hr
        have hnrun : run.toNat = tag.toNat - 191 := runLength_toNat tag hr.1
        have hposrun : 0 < tag.toNat - 191 := by
          have hlow : 192 ≤ tag.toNat := hr.1
          omega
        simp only [dif_pos hrFast, if_pos hr, hposrun, true_and]
        by_cases hfit : run ≤ left
        · have hfitFast : (bytes.uget pos hload - 191).toUSize ≤ left := hfit
          have hfitN : tag.toNat - 191 ≤ n := by
            have hh : run.toNat ≤ left.toNat := hfit
            omega
          have hrest : (left - run).toNat = n - (tag.toNat - 191) := by
            rw [USize.toNat_sub_of_le _ _ hfit, hn, hnrun]
          have hnext : (pos + 1).toNat = pos.toNat + 1 := by
            rw [cursor_add_exact, cursor_one_toNat]
            rw [cursor_one_toNat]
            omega
          let nextOut := Buffer.advance rgba outPos run
          have hRoomRun := advance_room rgba outPos left run out.size hfit hRoom
          let written := Buffer.writeRun out rgba prev outPos run hSize hRoomRun
          have hWritten : written.size = out.size := Buffer.size_writeRun out rgba prev outPos run hSize hRoomRun
          have hpref : written.extract 0 nextOut.toNat =
              QOI.repeatPixel (Buffer.pixelSize rgba) (toModel prev) (tag.toNat - 191)
                (out.extract 0 outPos.toNat) := by
            have hpref := Buffer.prefix_writeRun out rgba prev outPos run hSize hRoomRun
            simpa only [appendRun_eq, hnrun] using hpref
          have hExactNext : nextOut.toNat + (left - run).toNat * Buffer.pixelSize rgba = written.size := by
            rw [hWritten, show nextOut = Buffer.advance rgba outPos run from rfl,
              Buffer.advance_remaining rgba outPos left run out.size hSize hfit hRoom, hExact]
          simp only [dif_pos hfitFast, dif_pos hfitN, ← hnext, ← hpref]
          have hcache := storeU_agrees htable prev.slotU prev (Pixel.slotU_lt prev)
          rw [slotU_toNat] at hcache
          exact ih (n - (tag.toNat - 191)) (by omega) (left - run) (pos + 1) prev
            _ _ nextOut written (hWritten ▸ hSize) (Nat.le_of_eq hExactNext) hExactNext hcache hrest
        · have hfitFast : ¬ (bytes.uget pos hload - 191).toUSize ≤ left := hfit
          have hfitN : ¬ (tag.toNat - 191 ≤ n) := by
            intro h
            apply hfit
            change run.toNat ≤ left.toNat
            omega
          simp only [dif_neg hfitFast, dif_neg hfitN]
      · let width := nonRunWidth tag
        let p := parseColor bytes pos prev table tag (by omega)
        have hrFast : ¬(192 ≤ bytes.uget pos hload ∧ bytes.uget pos hload < 254) := hr
        have parsed := parseColor_eq bytes pos prev table slowTable tag htable (by omega) hs hr
        have hnext : (pos + width).toNat = pos.toNat + width.toNat := by
          apply cursor_add_exact
          have : width.toNat ≤ 5 := nonRunWidth_le tag
          omega
        simp only [dif_neg hrFast, if_neg hr, ← parsed]
        by_cases hfit : pos + width ≤ endPos
        · have hfitFast : pos + nonRunWidth (bytes.uget pos hload) ≤ endPos := hfit
          have hfitN : pos.toNat + (nonRunWidth tag).toNat ≤ endPos.toNat := by
            rw [← show (pos + width).toNat = pos.toNat + (nonRunWidth tag).toNat from hnext]
            exact hfit
          have hrest : (left - 1).toNat = n - 1 := by
            rw [USize.toNat_sub_of_le _ _ (cursor_one_lt left hz), cursor_one_toNat, hn]
          let nextOut := Buffer.advance rgba outPos 1
          have hRoom1 : outPos.toNat + Buffer.pixelSize rgba ≤ out.size := by
            simpa [cursor_one_toNat] using advance_room rgba outPos left 1 out.size
              (cursor_one_lt left hz) hRoom
          let written := Buffer.writePixel out rgba p outPos (Nat.le_of_lt hSize) hRoom1
          have hWritten : written.size = out.size := Buffer.size_writePixel out rgba p outPos _ _
          have hExactNext : nextOut.toNat + (left - 1).toNat * Buffer.pixelSize rgba = written.size := by
            rw [hWritten, show nextOut = Buffer.advance rgba outPos 1 from rfl,
              Buffer.advance_remaining rgba outPos left 1 out.size hSize (cursor_one_lt left hz) hRoom, hExact]
          have hAdv : nextOut.toNat = outPos.toNat + Buffer.pixelSize rgba := by
            have habs : outPos.toNat + 1 * Buffer.pixelSize rgba < USize.size := by simpa using Nat.lt_of_le_of_lt hRoom1 hSize
            simpa [nextOut, cursor_one_toNat] using Buffer.advance_toNat rgba outPos 1 (by simpa [cursor_one_toNat] using habs)
          have hpref : written.extract 0 nextOut.toNat =
              QOI.writePixel (out.extract 0 outPos.toNat) (Buffer.pixelSize rgba) (toModel p) := by
            rw [hAdv]
            exact (Buffer.prefix_writePixel out rgba p outPos (Nat.le_of_lt hSize) hRoom1).trans
              (writeDecodedPixel_eq (out.extract 0 outPos.toNat) rgba p)
          simp only [if_pos hfitFast, if_pos hfitN]
          have hcache := storeU_agrees htable p.slotU p (Pixel.slotU_lt p)
          rw [slotU_toNat] at hcache
          have hi := ih (n - 1) (by omega) (left - 1) (pos + width) p
            _ _ nextOut written (hWritten ▸ hSize) (Nat.le_of_eq hExactNext) hExactNext hcache hrest
          rw [hnext, hpref] at hi
          exact hi
        · have hfitFast : ¬ pos + nonRunWidth (bytes.uget pos hload) ≤ endPos := hfit
          have hfitN : ¬ pos.toNat + (nonRunWidth tag).toNat ≤ endPos.toNat := by
            rw [← show (pos + width).toNat = pos.toNat + (nonRunWidth tag).toNat from hnext]
            exact hfit
          simp only [if_neg hfitFast, if_neg hfitN]
    · have hpN : endPos.toNat ≤ pos.toNat := Nat.not_lt.mp hp
      simp [hp, hpN]

private theorem decodeSized_eq (bytes : ByteArray) (h : Header) (valid : h.Valid)
    (hs : bytes.size < USize.size) (hroom : bytes.size - 8 + 8 = bytes.size) :
    decodeSized bytes h valid hs hroom =
      QOI.decodeLoop bytes h.channels (bytes.size - 8) h.pixelCount 14 QOI.initial QOI.emptyIndex
        (ByteArray.emptyWithCapacity (min (h.pixelCount * h.channels) (bytes.size * h.channels))) := by
  have hEndNat : (USize.ofNat (bytes.size - 8)).toNat = bytes.size - 8 :=
    USize.toNat_ofNat_of_lt' (by omega)
  have hEnd : (USize.ofNat (bytes.size - 8)).toNat + 8 = bytes.size := by rw [hEndNat]; exact hroom
  have hPixels := USize.toNat_ofNat_of_lt' (pixelCount_lt_usize valid)
  have hCh := mode_pixelSize valid
  let capacity := h.pixelCount * h.channels
  let out := Buffer.zeroed capacity
  have hCap : out.size < USize.size := by
    simpa [out, capacity] using pixelBytes_lt_usize valid
  have hExact : (0 : USize).toNat +
      (USize.ofNat h.pixelCount).toNat * Buffer.pixelSize (h.channels == 4) = out.size := by
    simp [hPixels, hCh, out, capacity]
  have heq := decodeChunks_eq bytes (h.channels == 4) (USize.ofNat (bytes.size - 8))
    hEnd hs (USize.ofNat h.pixelCount) 14 initial emptyCache QOI.emptyIndex
    0 out hCap (Nat.le_of_eq hExact) hExact emptyCache_agrees
  conv at heq =>
    rhs
    rw [hEndNat, hPixels, cursor_fourteen_toNat, hCh, toModel_initial,
      cursor_zero_toNat, ByteArray.extract_same]
  exact heq

/-- The optimized decoder agrees with the verified decoder on all byte arrays. -/
theorem decode_eq (bytes : ByteArray) : decode bytes = QOI.decode bytes := by
  unfold decode
  by_cases hs : bytes.size < USize.size
  · rw [dif_pos hs]
    unfold QOI.decode
    dsimp only
    by_cases hf : bytes.size - 8 < 14 || QOI.read32 bytes 0 != QOI.magic ||
        QOI.byteAt bytes 13 > 1 ||
        (bytes.extract (bytes.size - 8) bytes.size).data != QOI.endMark.data
    · rw [dif_pos hf, if_pos hf]
    rw [dif_neg hf, if_neg hf]
    let h : Header := ⟨QOI.read32 bytes 4, QOI.read32 bytes 8, (QOI.byteAt bytes 12).toNat⟩
    by_cases hv : h.Valid
    · rw [dif_pos hv, if_pos hv]
      by_cases hShort : h.pixelCount > 62 * (bytes.size - 8 - 14)
      · rw [if_pos hShort]
      · rw [if_neg hShort, decodeSized_eq]
    · rw [dif_neg hv, if_neg hv]
  · rw [dif_neg hs]

end QOI.Fast
