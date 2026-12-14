import Std.Tactic.BVDecide
import Lasp.Regex.ByteSet

/-!
# Lasp.Proofs.ByteSet

Formal machine-checked proofs for 256-bit `ByteSet` Boolean algebra and
the exactness of the compile-time `ByteSetPred` optimizer (`synthesizePred_sound`).
-/

namespace Lasp.ByteSet

theorem mem_empty (b : UInt8) : empty.mem b = false := by
  unfold mem empty
  simp

theorem mem_full (b : UInt8) : full.mem b = true := by
  unfold mem full
  simp only [bne]
  bv_decide

theorem mem_union (a b : ByteSet) (x : UInt8) :
    (a.union b).mem x = (a.mem x || b.mem x) := by
  cases a; cases b
  unfold union mem
  simp only [bne]
  bv_decide

theorem mem_inter (a b : ByteSet) (x : UInt8) :
    (a.inter b).mem x = (a.mem x && b.mem x) := by
  cases a; cases b
  unfold inter mem
  simp only [bne]
  bv_decide

theorem mem_compl (a : ByteSet) (x : UInt8) :
    a.compl.mem x = !a.mem x := by
  cases a
  unfold compl mem
  simp only [bne]
  bv_decide

theorem mem_diff (a b : ByteSet) (x : UInt8) :
    (a.diff b).mem x = (a.mem x && !b.mem x) := by
  cases a; cases b
  unfold diff mem
  simp only [bne]
  bv_decide

theorem mem_singleton (b x : UInt8) :
    (singleton b).mem x = (x == b) := by
  unfold singleton mem
  simp only [bne]
  bv_decide

theorem isEmpty_mem_false (s : ByteSet) (h : s.isEmpty = true) (b : UInt8) :
    s.mem b = false := by
  cases s
  unfold isEmpty at h
  unfold mem
  simp only [bne] at *
  bv_decide

theorem isFull_mem_true (s : ByteSet) (h : s.isFull = true) (b : UInt8) :
    s.mem b = true := by
  cases s
  unfold isFull at h
  unfold mem
  simp only [bne] at *
  bv_decide

theorem isAsciiOnly_mem_false (s : ByteSet) (h : s.isAsciiOnly = true) (b : UInt8)
    (hb : b >= 128) : s.mem b = false := by
  cases s
  unfold isAsciiOnly at h
  unfold mem
  simp only [bne] at *
  bv_decide

/-- If `predMatchesSet p s = true`, then `evalPred p b = s.mem b` for EVERY `b : UInt8`. -/
theorem predMatchesSet_sound (p : ByteSetPred) (s : ByteSet)
    (h : predMatchesSet p s = true) (b : UInt8) :
    evalPred p b = s.mem b := by
  unfold predMatchesSet at h
  rw [List.all_eq_true] at h
  have hmem : b.toNat ∈ List.range 256 := List.mem_range.mpr b.toNat_lt
  have hb := h b.toNat hmem
  simp only [UInt8.ofNat_toNat, beq_iff_eq] at hb
  exact hb

theorem tryOrRange_sound (s : ByteSet) (rs : List (UInt8 × UInt8)) (p : ByteSetPred)
    (h : tryOrRange s rs = some p) (b : UInt8) :
    evalPred p b = s.mem b := by
  unfold tryOrRange at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · injection h with hp
        rw [← hp]
        exact predMatchesSet_sound _ s ‹_› b
      · contradiction
    · contradiction
  · contradiction

theorem tryBitmask64_sound (s : ByteSet) (rs : List (UInt8 × UInt8)) (p : ByteSetPred)
    (h : tryBitmask64 s rs = some p) (b : UInt8) :
    evalPred p b = s.mem b := by
  unfold tryBitmask64 at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · injection h with hp
        rw [← hp]
        exact predMatchesSet_sound _ s ‹_› b
      · contradiction
    · contradiction
  · contradiction

/--
**Main ByteSet Optimizer Soundness Theorem**:
For ANY 256-bit `ByteSet s` and ANY byte `b : UInt8`, the synthesized low-cost
predicate (`empty`, `any`, `eq`, `range`, generalized `orRange`, 64-bit register
`bitmask64`, or `lut`) evaluates to the exact same boolean as `s.mem b`.
-/
theorem synthesizePred_sound (s : ByteSet) (b : UInt8) :
    evalPred (synthesizePred s) b = s.mem b := by
  unfold synthesizePred
  split
  · rename_i hEmpty
    simp [evalPred, isEmpty_mem_false s hEmpty b]
  · split
    · rename_i hFull
      simp [evalPred, isFull_mem_true s hFull b]
    · dsimp only
      split
      · split
        · split
          · exact predMatchesSet_sound _ s ‹_› b
          · rfl
        · split
          · exact predMatchesSet_sound _ s ‹_› b
          · rfl
      · cases hOr : tryOrRange s s.toRanges with
        | some p => exact tryOrRange_sound s s.toRanges p hOr b
        | none =>
          cases hBm : tryBitmask64 s s.toRanges with
          | some p => exact tryBitmask64_sound s s.toRanges p hBm b
          | none => rfl

/-- Exactness of the low-nibble bitmask column for any ASCII byte (`b < 128`). -/
theorem asciiNibbleEntry_sound (s : ByteSet) (b : UInt8) (hb : b < 128) :
    ((asciiNibbleEntry s (b &&& 0x0F) &&& ((1 : UInt8) <<< (b >>> 4))) != 0) = s.mem b := by
  cases s
  unfold asciiNibbleEntry mem
  simp only [bne]
  bv_decide

/--
**SIMD 16-Byte ASCII Nibble-LUT Exactness Theorem**:
For any ASCII-only `ByteSet s` (`s.isAsciiOnly = true`) and ANY byte `b : UInt8`,
evaluating the 16-byte `vpshufb` nibble LUT (`buildAsciiNibbleLut s`) is bit-for-bit
identical to `s.mem b`.
-/
theorem buildAsciiNibbleLut_sound (s : ByteSet) (hAscii : s.isAsciiOnly = true) (b : UInt8) :
    evalAsciiNibbleLut (buildAsciiNibbleLut s) b = s.mem b := by
  unfold evalAsciiNibbleLut
  split
  · rename_i hge
    exact (isAsciiOnly_mem_false s hAscii b hge).symm
  · rename_i hlt
    have hb : b < 128 := by
      have hnot : ¬ (128 ≤ b) := hlt
      bv_decide
    have hlo : (b &&& 0x0F).toNat < 16 := by
      have : (b &&& 0x0F) <= 15 := by bv_decide
      exact Nat.lt_succ_of_le this
    have hsz : (buildAsciiNibbleLut s).size = 16 := by
      simp only [buildAsciiNibbleLut, ByteArray.size, Array.size_ofFn]
    have hidx : (b &&& 0x0F).toNat < (buildAsciiNibbleLut s).size := by
      rw [hsz]; exact hlo
    simp only [hidx, ↓reduceDIte]
    change (((buildAsciiNibbleLut s).data[(b &&& 0x0F).toNat]'(by
      simp only [buildAsciiNibbleLut, Array.size_ofFn]; exact hlo)) &&& ((1 : UInt8) <<< (b >>> 4)) != 0) = s.mem b
    simp only [buildAsciiNibbleLut, Array.getElem_ofFn, UInt8.ofNat_toNat]
    exact asciiNibbleEntry_sound s b hb

end Lasp.ByteSet
