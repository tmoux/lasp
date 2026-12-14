import Lasp.Runtime

/-!
# Lasp.Proofs.Runtime

Formal machine-checked safety and progress theorems for `lasp`'s `USize`-indexed
bulk scanning runtime primitives:
1. **Cursor Monotonicity** (`pos ≤ scan... bs len hlen pos ...`): scanners never move backward.
2. **Buffer Bounds Safety** (`pos ≤ len → scan... bs len hlen pos ... ≤ len`): scanners never
   read or return past `len`.
3. **Stop-Byte Exactness** (`scanUntil1_stop`): whenever `scanUntil1` stops before `len`,
   the byte at the returned cursor is guaranteed equal to `c0`.
-/

namespace Lasp.Runtime

private theorem usize_le_add_one {a b : USize} (h : a < b) : a <= a + 1 := by
  rw [USize.le_iff_toNat_le, usize_toNat_add_one h]
  omega

private theorem usize_add_one_le {a b : USize} (h : a < b) : a + 1 <= b := by
  rw [USize.le_iff_toNat_le, usize_toNat_add_one h]
  have := USize.lt_iff_toNat_lt.mp h
  omega

theorem scanUntil1_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 : UInt8) : pos <= scanUntil1 bs len hlen pos c0 := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    unfold scanUntil1
    split
    · rename_i hlt; have := USize.lt_iff_toNat_lt.mp hlt; omega
    · exact USize.le_refl pos
  | succ k ih =>
    unfold scanUntil1
    split
    · rename_i hlt
      split
      · exact USize.le_refl pos
      · have hAdd := usize_toNat_add_one hlt
        have hStep := ih (pos + 1) (by have := USize.lt_iff_toNat_lt.mp hlt; omega)
        exact USize.le_trans (usize_le_add_one hlt) hStep
    · exact USize.le_refl pos

theorem scanUntil1_le (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 : UInt8) (hpos : pos <= len) :
    scanUntil1 bs len hlen pos c0 <= len := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    unfold scanUntil1
    split
    · rename_i hlt; have := USize.lt_iff_toNat_lt.mp hlt; omega
    · exact hpos
  | succ k ih =>
    unfold scanUntil1
    split
    · rename_i hlt
      split
      · exact hpos
      · have hAdd := usize_toNat_add_one hlt
        exact ih (pos + 1) (usize_add_one_le hlt) (by have := USize.lt_iff_toNat_lt.mp hlt; omega)
    · exact hpos

private theorem getByte_congr {bs : ByteArray} {len : USize} {hlen : len = bs.usize}
    {p q : USize} (h : p = q) (hp : p < len) (hq : q < len) :
    getByte bs len hlen p hp = getByte bs len hlen q hq := by
  subst h; rfl

theorem scanUntil1_stop (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 : UInt8)
    (hlt : scanUntil1 bs len hlen pos c0 < len) :
    getByte bs len hlen (scanUntil1 bs len hlen pos c0) hlt = c0 := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    have hNotLt : ¬ (pos < len) := by
      intro h; have := USize.lt_iff_toNat_lt.mp h; omega
    have hEq : scanUntil1 bs len hlen pos c0 = pos := by
      unfold scanUntil1
      exact dite_eq_right_iff.mpr (fun h => absurd h hNotLt)
    rw [hEq] at hlt
    exact absurd hlt hNotLt
  | succ k ih =>
    have hpos : pos < len := by
      rw [USize.lt_iff_toNat_lt]; omega
    by_cases heq : (getByte bs len hlen pos hpos == c0) = true
    · have hEqPos : scanUntil1 bs len hlen pos c0 = pos := by
        unfold scanUntil1
        simp [hpos, heq]
      rw [getByte_congr hEqPos hlt hpos]
      exact beq_iff_eq.mp heq
    · have hStep : scanUntil1 bs len hlen pos c0 = scanUntil1 bs len hlen (pos + 1) c0 := by
        conv => lhs; unfold scanUntil1
        simp [hpos, heq]
      have hlt' : scanUntil1 bs len hlen (pos + 1) c0 < len := by
        rw [← hStep]; exact hlt
      have hFuel' : len.toNat - (pos + 1).toNat = k := by
        rw [usize_toNat_add_one hpos]; omega
      rw [getByte_congr hStep hlt hlt']
      exact ih (pos + 1) hlt' hFuel'

theorem scanUntil2_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 c1 : UInt8) : pos <= scanUntil2 bs len hlen pos c0 c1 := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    unfold scanUntil2
    split
    · rename_i hlt; have := USize.lt_iff_toNat_lt.mp hlt; omega
    · exact USize.le_refl pos
  | succ k ih =>
    unfold scanUntil2
    split
    · rename_i hlt
      dsimp only
      split
      · exact USize.le_refl pos
      · have hAdd := usize_toNat_add_one hlt
        have hStep := ih (pos + 1) (by have := USize.lt_iff_toNat_lt.mp hlt; omega)
        exact USize.le_trans (usize_le_add_one hlt) hStep
    · exact USize.le_refl pos

theorem scanWhileRange_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (lo hi : UInt8) : pos <= scanWhileRange bs len hlen pos lo hi := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    unfold scanWhileRange
    split
    · rename_i hlt; have := USize.lt_iff_toNat_lt.mp hlt; omega
    · exact USize.le_refl pos
  | succ k ih =>
    unfold scanWhileRange
    split
    · rename_i hlt
      dsimp only
      split
      · have hAdd := usize_toNat_add_one hlt
        have hStep := ih (pos + 1) (by have := USize.lt_iff_toNat_lt.mp hlt; omega)
        exact USize.le_trans (usize_le_add_one hlt) hStep
      · exact USize.le_refl pos
    · exact USize.le_refl pos

theorem scanWhileRange_le (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (lo hi : UInt8) (hpos : pos <= len) :
    scanWhileRange bs len hlen pos lo hi <= len := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    unfold scanWhileRange
    split
    · rename_i hlt; have := USize.lt_iff_toNat_lt.mp hlt; omega
    · exact hpos
  | succ k ih =>
    unfold scanWhileRange
    split
    · rename_i hlt
      dsimp only
      split
      · have hAdd := usize_toNat_add_one hlt
        exact ih (pos + 1) (usize_add_one_le hlt) (by have := USize.lt_iff_toNat_lt.mp hlt; omega)
      · exact hpos
    · exact hpos

theorem scanWhileBitmask64_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (base : UInt8) (mask : UInt64) :
    pos <= scanWhileBitmask64 bs len hlen pos base mask := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    unfold scanWhileBitmask64
    split
    · rename_i hlt; have := USize.lt_iff_toNat_lt.mp hlt; omega
    · exact USize.le_refl pos
  | succ k ih =>
    unfold scanWhileBitmask64
    split
    · rename_i hlt
      dsimp only
      split
      · have hAdd := usize_toNat_add_one hlt
        have hStep := ih (pos + 1) (by have := USize.lt_iff_toNat_lt.mp hlt; omega)
        exact USize.le_trans (usize_le_add_one hlt) hStep
      · exact USize.le_refl pos
    · exact USize.le_refl pos

theorem scanWhileLut_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (tbl : { b : ByteArray // b.size = 256 }) :
    pos <= scanWhileLut bs len hlen pos tbl := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    unfold scanWhileLut
    split
    · rename_i hlt; have := USize.lt_iff_toNat_lt.mp hlt; omega
    · exact USize.le_refl pos
  | succ k ih =>
    unfold scanWhileLut
    split
    · rename_i hlt
      split
      · have hAdd := usize_toNat_add_one hlt
        have hStep := ih (pos + 1) (by have := USize.lt_iff_toNat_lt.mp hlt; omega)
        exact USize.le_trans (usize_le_add_one hlt) hStep
      · exact USize.le_refl pos
    · exact USize.le_refl pos

end Lasp.Runtime
