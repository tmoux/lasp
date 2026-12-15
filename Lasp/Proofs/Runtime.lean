import Lasp.Runtime

/-!
# Lasp.Proofs.Runtime

Formal machine-checked safety and progress theorems for `lasp`'s `USize`-indexed
bulk scanning runtime primitives, derived from one shared well-founded scanner
induction scheme (`scan_ge_of_step`, `scan_le_of_step`, `scan_stop_of_step`):
1. **Cursor Monotonicity** (`pos ≤ scan... bs len hlen pos ...`): scanners never move backward.
2. **Buffer Bounds Safety** (`pos ≤ len → scan... bs len hlen pos ... ≤ len`): scanners never
   read or return past `len`.
3. **Stop-Byte Exactness** (`scanUntil1_stop`): whenever `scanUntil1` stops before `len`,
   the byte at the returned cursor is guaranteed equal to `c0`.
-/

namespace Lasp.Runtime

-- ---------------------------------------------------------------------------
-- 1. Generic `USize` Scanner Induction Combinators
-- ---------------------------------------------------------------------------

private theorem usize_le_add_one {a b : USize} (h : a < b) : a <= a + 1 := by
  rw [USize.le_iff_toNat_le, usize_toNat_add_one h]; omega

private theorem usize_add_one_le {a b : USize} (h : a < b) : a + 1 <= b := by
  rw [USize.le_iff_toNat_le, usize_toNat_add_one h]
  have := USize.lt_iff_toNat_lt.mp h; omega

/-- Any scanner advancing by `+1` while `pos < len` and `step` holds is monotone (`pos ≤ f pos`). -/
private theorem scan_ge_of_step (len : USize) (f : USize → USize)
    (hStep : ∀ p, (h : p < len) → f p = p ∨ f p = f (p + 1))
    (hEnd : ∀ p, ¬ (p < len) → f p = p) (pos : USize) : pos <= f pos := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    have hNot : ¬ (pos < len) := by intro h; have := USize.lt_iff_toNat_lt.mp h; omega
    rw [hEnd pos hNot]; exact USize.le_refl pos
  | succ k ih =>
    have hlt : pos < len := USize.lt_iff_toNat_lt.mpr (by omega)
    rcases hStep pos hlt with hEq | hRec
    · rw [hEq]; exact USize.le_refl pos
    · rw [hRec]
      have hAdd := usize_toNat_add_one hlt
      exact USize.le_trans (usize_le_add_one hlt) (ih (pos + 1) (by omega))

/-- Any scanner advancing by `+1` while `pos < len` preserves the upper bound `pos ≤ len → f pos ≤ len`. -/
private theorem scan_le_of_step (len : USize) (f : USize → USize)
    (hStep : ∀ p, (h : p < len) → f p = p ∨ f p = f (p + 1))
    (hEnd : ∀ p, ¬ (p < len) → f p = p) (pos : USize) (hpos : pos <= len) : f pos <= len := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    have hNot : ¬ (pos < len) := by intro h; have := USize.lt_iff_toNat_lt.mp h; omega
    rw [hEnd pos hNot]; exact hpos
  | succ k ih =>
    have hlt : pos < len := USize.lt_iff_toNat_lt.mpr (by omega)
    rcases hStep pos hlt with hEq | hRec
    · rw [hEq]; exact hpos
    · rw [hRec]
      have hAdd := usize_toNat_add_one hlt
      exact ih (pos + 1) (usize_add_one_le hlt) (by omega)

/-- Any scanner stopping when `stopPred` holds satisfies `stopPred` at any returned index `< len`. -/
private theorem scan_stop_of_step (len : USize) (f : USize → USize)
    (stopPred : (p : USize) → p < len → Prop)
    (hStep : ∀ p (h : p < len), (f p = p ∧ stopPred p h) ∨ f p = f (p + 1))
    (hEnd : ∀ p, ¬ (p < len) → f p = p)
    (pos : USize) (hlt : f pos < len) : stopPred (f pos) hlt := by
  induction hFuel : (len.toNat - pos.toNat) generalizing pos with
  | zero =>
    have hNot : ¬ (pos < len) := by intro h; have := USize.lt_iff_toNat_lt.mp h; omega
    rw [hEnd pos hNot] at hlt; exact absurd hlt hNot
  | succ k ih =>
    have hpos : pos < len := USize.lt_iff_toNat_lt.mpr (by omega)
    rcases hStep pos hpos with ⟨hEq, hP⟩ | hRec
    · exact (show ∀ q (hq : q < len), q = pos → stopPred q hq from fun _ _ h => h ▸ hP) _ hlt hEq
    · have hAdd := usize_toNat_add_one hpos
      have hRes := ih (pos + 1) (hRec ▸ hlt) (by omega)
      exact (show ∀ q (hq : q < len), q = f (pos + 1) → stopPred q hq from fun _ _ h => h ▸ hRes) _ hlt hRec

-- ---------------------------------------------------------------------------
-- 2. Concrete Scanner Safety & Exactness Theorems (all 1–3 line instances)
-- ---------------------------------------------------------------------------

private theorem scanUntil1_step (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (c0 : UInt8)
    (p : USize) (h : p < len) :
    (scanUntil1 bs len hlen p c0 = p ∧ getByte bs len hlen p h = c0) ∨
    scanUntil1 bs len hlen p c0 = scanUntil1 bs len hlen (p + 1) c0 := by
  by_cases heq : (getByte bs len hlen p h == c0) = true
  · left; exact ⟨by conv => lhs; unfold scanUntil1; simp [h, heq], beq_iff_eq.mp heq⟩
  · right; conv => lhs; unfold scanUntil1; simp [h, heq]

theorem scanUntil1_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 : UInt8) : pos <= scanUntil1 bs len hlen pos c0 :=
  scan_ge_of_step len (scanUntil1 bs len hlen · c0)
    (fun p h => (scanUntil1_step bs len hlen c0 p h).imp And.left id)
    (fun p h => by unfold scanUntil1; simp [h]) pos

theorem scanUntil1_le (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 : UInt8) (hpos : pos <= len) :
    scanUntil1 bs len hlen pos c0 <= len :=
  scan_le_of_step len (scanUntil1 bs len hlen · c0)
    (fun p h => (scanUntil1_step bs len hlen c0 p h).imp And.left id)
    (fun p h => by unfold scanUntil1; simp [h]) pos hpos

theorem scanUntil1_stop (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 : UInt8) (hlt : scanUntil1 bs len hlen pos c0 < len) :
    getByte bs len hlen (scanUntil1 bs len hlen pos c0) hlt = c0 :=
  scan_stop_of_step len (scanUntil1 bs len hlen · c0)
    (fun p h => getByte bs len hlen p h = c0)
    (scanUntil1_step bs len hlen c0)
    (fun p h => by unfold scanUntil1; simp [h]) pos hlt

private theorem scanUntil2_step (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (c0 c1 : UInt8)
    (p : USize) (h : p < len) :
    scanUntil2 bs len hlen p c0 c1 = p ∨
    scanUntil2 bs len hlen p c0 c1 = scanUntil2 bs len hlen (p + 1) c0 c1 := by
  have hUnf : scanUntil2 bs len hlen p c0 c1 =
      (let b := getByte bs len hlen p h
       if b == c0 || b == c1 then p else scanUntil2 bs len hlen (p + 1) c0 c1) := by
    conv => lhs; unfold scanUntil2
    simp [h]
  rw [hUnf]; dsimp only; split <;> simp

theorem scanUntil2_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 c1 : UInt8) : pos <= scanUntil2 bs len hlen pos c0 c1 :=
  scan_ge_of_step len (scanUntil2 bs len hlen · c0 c1)
    (scanUntil2_step bs len hlen c0 c1) (fun p h => by unfold scanUntil2; simp [h]) pos

theorem scanUntil2_le (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 c1 : UInt8) (hpos : pos <= len) :
    scanUntil2 bs len hlen pos c0 c1 <= len :=
  scan_le_of_step len (scanUntil2 bs len hlen · c0 c1)
    (scanUntil2_step bs len hlen c0 c1) (fun p h => by unfold scanUntil2; simp [h]) pos hpos

private theorem scanWhileRange_step (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (lo hi : UInt8)
    (p : USize) (h : p < len) :
    scanWhileRange bs len hlen p lo hi = p ∨
    scanWhileRange bs len hlen p lo hi = scanWhileRange bs len hlen (p + 1) lo hi := by
  have hUnf : scanWhileRange bs len hlen p lo hi =
      (let b := getByte bs len hlen p h
       if decide (lo <= b) && decide (b <= hi) then scanWhileRange bs len hlen (p + 1) lo hi else p) := by
    conv => lhs; unfold scanWhileRange
    simp [h]
  rw [hUnf]; dsimp only; split <;> simp

theorem scanWhileRange_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (lo hi : UInt8) : pos <= scanWhileRange bs len hlen pos lo hi :=
  scan_ge_of_step len (scanWhileRange bs len hlen · lo hi)
    (scanWhileRange_step bs len hlen lo hi) (fun p h => by unfold scanWhileRange; simp [h]) pos

theorem scanWhileRange_le (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (lo hi : UInt8) (hpos : pos <= len) :
    scanWhileRange bs len hlen pos lo hi <= len :=
  scan_le_of_step len (scanWhileRange bs len hlen · lo hi)
    (scanWhileRange_step bs len hlen lo hi) (fun p h => by unfold scanWhileRange; simp [h]) pos hpos

private theorem scanWhileBitmask64_step (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (base : UInt8) (mask : UInt64) (p : USize) (h : p < len) :
    scanWhileBitmask64 bs len hlen p base mask = p ∨
    scanWhileBitmask64 bs len hlen p base mask = scanWhileBitmask64 bs len hlen (p + 1) base mask := by
  have hUnf : scanWhileBitmask64 bs len hlen p base mask =
      (let d := (getByte bs len hlen p h).toUInt64 - base.toUInt64
       if decide (d < 64) && ((mask >>> d) &&& 1 != 0) then scanWhileBitmask64 bs len hlen (p + 1) base mask else p) := by
    conv => lhs; unfold scanWhileBitmask64
    simp [h]
  rw [hUnf]; dsimp only; split <;> simp

theorem scanWhileBitmask64_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (base : UInt8) (mask : UInt64) :
    pos <= scanWhileBitmask64 bs len hlen pos base mask :=
  scan_ge_of_step len (scanWhileBitmask64 bs len hlen · base mask)
    (scanWhileBitmask64_step bs len hlen base mask) (fun p h => by unfold scanWhileBitmask64; simp [h]) pos

theorem scanWhileBitmask64_le (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (base : UInt8) (mask : UInt64) (hpos : pos <= len) :
    scanWhileBitmask64 bs len hlen pos base mask <= len :=
  scan_le_of_step len (scanWhileBitmask64 bs len hlen · base mask)
    (scanWhileBitmask64_step bs len hlen base mask) (fun p h => by unfold scanWhileBitmask64; simp [h]) pos hpos

private theorem scanWhileLut_step (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (tbl : { b : ByteArray // b.size = 256 }) (p : USize) (h : p < len) :
    scanWhileLut bs len hlen p tbl = p ∨
    scanWhileLut bs len hlen p tbl = scanWhileLut bs len hlen (p + 1) tbl := by
  have hUnf : scanWhileLut bs len hlen p tbl =
      if lutMem tbl (getByte bs len hlen p h) then scanWhileLut bs len hlen (p + 1) tbl else p := by
    conv => lhs; unfold scanWhileLut
    simp [h]
  rw [hUnf]; split <;> simp

theorem scanWhileLut_ge (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (tbl : { b : ByteArray // b.size = 256 }) :
    pos <= scanWhileLut bs len hlen pos tbl :=
  scan_ge_of_step len (scanWhileLut bs len hlen · tbl)
    (scanWhileLut_step bs len hlen tbl) (fun p h => by unfold scanWhileLut; simp [h]) pos

theorem scanWhileLut_le (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (tbl : { b : ByteArray // b.size = 256 }) (hpos : pos <= len) :
    scanWhileLut bs len hlen pos tbl <= len :=
  scan_le_of_step len (scanWhileLut bs len hlen · tbl)
    (scanWhileLut_step bs len hlen tbl) (fun p h => by unfold scanWhileLut; simp [h]) pos hpos

end Lasp.Runtime
