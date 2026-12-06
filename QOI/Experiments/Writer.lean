import QOI.Fast.Buffer

namespace QOI.Experiments.Writer

/-- A fixed allocation with a filled prefix whose growth is bounded. -/
structure Written (size : Nat) (start : USize) (added : Nat) where
  bytes : ByteArray
  pos : USize
  sameSize : bytes.size = size
  bound : pos.toNat ≤ start.toNat + added

@[inline] def Written.begin (bytes : ByteArray) (pos : USize) : Written bytes.size pos 0 :=
  ⟨bytes, pos, rfl, by simp⟩

@[inline] def Written.widen (out : Written size start n) (bound : n ≤ k) :
    Written size start k :=
  ⟨out.bytes, out.pos, out.sameSize, by have := out.bound; omega⟩

theorem cursor_succ (pos : USize) (h : pos.toNat + 1 < USize.size) :
    (pos + 1).toNat = pos.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt h]

@[inline] def Written.append (out : Written size start n) (byte : UInt8)
    (small : size < USize.size) (room : start.toNat + n < size) :
    Written size start (n + 1) :=
  have fits : out.pos.toNat < out.bytes.size := by
    rw [out.sameSize]
    exact Nat.lt_of_le_of_lt out.bound room
  let next := out.pos + 1
  ⟨Fast.Buffer.write out.bytes out.pos byte fits, next, by simp [out.sameSize], by
    rw [cursor_succ out.pos]
    · have := out.bound; omega
    · have := out.bound; omega⟩

theorem Written.append_prefix (out : Written size start n) (byte : UInt8)
    (small : size < USize.size) (room : start.toNat + n < size) :
    (out.append byte small room).bytes.extract 0 (out.append byte small room).pos.toNat =
      (out.bytes.extract 0 out.pos.toNat).push byte := by
  have hnext : out.pos.toNat + 1 < USize.size := by have := out.bound; omega
  simp only [Written.append, cursor_succ out.pos hnext, Fast.Buffer.prefix_write]


/-- Append the initialized part of a staging buffer to the final stream. -/
@[inline] def commit (dest : ByteArray) (scratch : @& ByteArray) (pos : USize) : ByteArray :=
  scratch.copySlice 0 dest dest.size pos.toNat false

theorem commit_eq (dest scratch : ByteArray) (pos : USize) :
    commit dest scratch pos = dest ++ scratch.extract 0 pos.toNat := by
  simp [commit, ByteArray.copySlice_eq_append]

/-- Flushing changes where the bytes are stored, while preserving the stream. -/
theorem reserve_preserves (dest scratch : ByteArray) (threshold pos : USize) :
    (if pos ≤ threshold then dest else commit dest scratch pos) ++
        scratch.extract 0 (if pos ≤ threshold then pos else 0).toNat =
      dest ++ scratch.extract 0 pos.toNat := by
  by_cases h : pos ≤ threshold
  · simp [h]
  · simp [h, commit_eq]
@[inline] def emitRun (out : ByteArray) (pos : USize) (run : UInt8)
    (small : out.size < USize.size) (room : pos.toNat < out.size) :
    Written out.size pos 1 :=
  let w := Written.begin out pos
  if run == 0 then w.widen (by decide) else w.append (191 + run) small room

@[inline] def emitColor (out : ByteArray) (pos : USize) (prev p : Fast.Pixel)
    (small : out.size < USize.size) (room : pos.toNat + 5 ≤ out.size) :
    Written out.size pos 5 :=
  let w := Written.begin out pos
  if p.a == prev.a then
    let dr := p.r - prev.r
    let dg := p.g - prev.g
    let db := p.b - prev.b
    let rr := dr + 2
    let gg := dg + 2
    let bb := db + 2
    if rr < 4 ∧ gg < 4 ∧ bb < 4 then
      (w.append (64 + rr * 16 + gg * 4 + bb) small (by omega)).widen (by decide)
    else
      let vg := dg + 32
      let rg := dr - dg + 8
      let bg := db - dg + 8
      if vg < 64 ∧ rg < 16 ∧ bg < 16 then
        let w := w.append (128 + vg) small (by omega)
        (w.append (rg * 16 + bg) small (by omega)).widen (by decide)
      else
        let w := w.append 254 small (by omega)
        let w := w.append p.r small (by omega)
        let w := w.append p.g small (by omega)
        (w.append p.b small (by omega)).widen (by decide)
  else
    let w := w.append 255 small (by omega)
    let w := w.append p.r small (by omega)
    let w := w.append p.g small (by omega)
    let w := w.append p.b small (by omega)
    w.append p.a small (by omega)


/-- Advance the pending-run cursor only when a run byte is present. -/
@[inline] def runCursor (pos : USize) (run : UInt8) : USize :=
  if run == 0 then pos else pos + 1

/-- Write a pending run while leaving the cursor as a separate scalar. -/
@[inline] def runBuffer (out : ByteArray) (pos : USize) (run : UInt8)
    (fits : pos.toNat < out.size) : ByteArray :=
  if run == 0 then out else Fast.Buffer.write out pos (191 + run) fits

theorem runCursor_bound (pos : USize) (run : UInt8) (small : pos.toNat + 1 < USize.size) :
    (runCursor pos run).toNat ≤ pos.toNat + 1 := by
  unfold runCursor
  split
  · omega
  · rw [cursor_succ pos small]
    omega

@[simp] theorem size_runBuffer (out : ByteArray) (pos : USize) (run : UInt8)
    (fits : pos.toNat < out.size) : (runBuffer out pos run fits).size = out.size := by
  unfold runBuffer
  split
  · rfl
  · apply Fast.Buffer.size_write

end QOI.Experiments.Writer
