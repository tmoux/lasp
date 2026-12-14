import Lasp.Error
import Lasp.Regex.ByteSet

/-!
# Lasp.Runtime

Zero-copy, `USize`-indexed runtime primitives for staged `lasp` parsers.
All hot-path buffer loads use erased proof-carrying `ByteArray.uget` guarded by
native `USize` (`size_t`) comparisons, compiling to single unchecked C loads
with zero `Nat` conversions, zero boxed closures, and zero `unsafe`.
-/

namespace Lasp.Runtime

/-- Parse result carrying an unboxed `USize` cursor (no `Inhabited α` needed). -/
inductive ParseRes (α : Type) where
  | err
  | ok (pos : USize) (val : α)

instance : Inhabited (ParseRes α) := ⟨.err⟩

/-- Sentinel failure offset (`len + 1`, strictly greater than `len`). -/
@[inline] def failPos (len : USize) : USize := len + 1

/-- Check whether a cursor offset represents success (`pos ≤ len`). -/
@[inline] def isOk (pos len : USize) : Bool := pos <= len

/-- Helper lemma: if `a < b` as `USize`, then `(a + 1).toNat = a.toNat + 1` (no overflow). -/
theorem usize_toNat_add_one {a b : USize} (h : a < b) : (a + 1).toNat = a.toNat + 1 := by
  have h1 : a.toNat < b.toNat := USize.lt_iff_toNat_lt.mp h
  have h2 : b.toNat < USize.size := b.toFin.isLt
  have h3 : a.toNat + 1 < USize.size := Nat.lt_of_le_of_lt h1 h2
  rw [USize.toNat_add, USize.toNat_ofNat_of_lt (by have := USize.size_pos; cases System.Platform.numBits_eq <;> simp_all [USize.size])]
  exact Nat.mod_eq_of_lt h3

/-- Proof-carrying zero-overhead byte load from `ByteArray` using a native `USize` bound. -/
@[inline] def getByte (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (h : pos < len) : UInt8 :=
  bs.uget pos (by
    have h1 : pos.toNat < len.toNat := USize.lt_iff_toNat_lt.mp h
    rw [hlen] at h1
    simp only [ByteArray.usize, USize.toNat_ofNat'] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.mod_le _ _))

/-- Build a 256-byte LUT with an erased proof `tbl.size = 256` directly from a 4-word `ByteSet`
    (O(1) compile-time kernel cost — avoids 256-element literal `rfl` recursion depth). -/
def mkLut256 (w0 w1 w2 w3 : UInt64) : { tbl : ByteArray // tbl.size = 256 } :=
  let s : Lasp.ByteSet := ⟨w0, w1, w2, w3⟩
  let arr := Array.ofFn (n := 256) fun (i : Fin 256) =>
    if s.mem (UInt8.ofNat i.val) then (1 : UInt8) else (0 : UInt8)
  ⟨ByteArray.mk arr, by simp [arr, ByteArray.size]⟩

/-- Zero-overhead 256-byte LUT lookup (`tbl.size = 256` erased proof). -/
@[inline] def lutMem (tbl : { b : ByteArray // b.size = 256 }) (b : UInt8) : Bool :=
  (tbl.val.uget b.toUSize (by
    rw [tbl.property]
    simpa using b.toNat_lt)) != 0

/-- Slice `bs[start..stop)` as a `ByteArray`. -/
@[inline] def sliceBytes (bs : ByteArray) (start stop : USize) : ByteArray :=
  bs.extract start.toNat stop.toNat

/-- Unsigned ASCII base-10 integer parser over `[start, stop)` using pure `USize` indexing. -/
@[inline] def parseAsciiIntFast (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (start stop : USize) : Int :=
  let s := if stop <= len then stop else len
  have hs : s <= len := by
    dsimp [s]
    split
    · assumption
    · exact USize.le_refl len
  go start 0 s hs
where
  go (i : USize) (acc : UInt64) (s : USize) (hs : s <= len) : Int :=
    if h : i < s then
      have hlt : i < len := USize.lt_of_lt_of_le h hs
      let b := getByte bs len hlen i hlt
      go (i + 1) (acc * 10 + (b - 48).toUInt64) s hs
    else
      Int.ofNat acc.toNat
  termination_by s.toNat - i.toNat
  decreasing_by
    have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := usize_toNat_add_one h
    omega

-- ---------------------------------------------------------------------------
-- First-Order Zero-Closure Self-Loop Scanners (compiled to tight C `while` loops)
-- ---------------------------------------------------------------------------

/-- Scan forward while `pos < len` and byte `!= c0`. -/
def scanUntil1 (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 : UInt8) : USize :=
  if h : pos < len then
    if getByte bs len hlen pos h == c0 then pos
    else scanUntil1 bs len hlen (pos + 1) c0
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- Scan forward while `pos < len` and byte `∉ {c0, c1}`. -/
def scanUntil2 (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 c1 : UInt8) : USize :=
  if h : pos < len then
    let b := getByte bs len hlen pos h
    if b == c0 || b == c1 then pos
    else scanUntil2 bs len hlen (pos + 1) c0 c1
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- Scan forward while `pos < len` and byte `∉ {c0, c1, c2}`. -/
def scanUntil3 (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 c1 c2 : UInt8) : USize :=
  if h : pos < len then
    let b := getByte bs len hlen pos h
    if b == c0 || b == c1 || b == c2 then pos
    else scanUntil3 bs len hlen (pos + 1) c0 c1 c2
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- Scan forward while `pos < len` and byte `∉ {c0, c1, c2, c3}`. -/
def scanUntil4 (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c0 c1 c2 c3 : UInt8) : USize :=
  if h : pos < len then
    let b := getByte bs len hlen pos h
    if b == c0 || b == c1 || b == c2 || b == c3 then pos
    else scanUntil4 bs len hlen (pos + 1) c0 c1 c2 c3
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- First-order scan while byte `== c`. -/
def scanWhileEq (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (c : UInt8) : USize :=
  if h : pos < len then
    if getByte bs len hlen pos h == c then scanWhileEq bs len hlen (pos + 1) c
    else pos
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- First-order scan while byte `∈ [lo, hi]` (e.g. `[0-9]*`). -/
def scanWhileRange (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (lo hi : UInt8) : USize :=
  if h : pos < len then
    let b := getByte bs len hlen pos h
    if lo <= b && b <= hi then scanWhileRange bs len hlen (pos + 1) lo hi
    else pos
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- First-order scan while `(b ||| mask) ∈ [lo, hi]` (e.g. `[A-Za-z]*`). -/
def scanWhileOrRange (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (mask lo hi : UInt8) : USize :=
  if h : pos < len then
    let m := getByte bs len hlen pos h ||| mask
    if lo <= m && m <= hi then scanWhileOrRange bs len hlen (pos + 1) mask lo hi
    else pos
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- First-order scan while `b` is in 64-bit register bitmask `(base, mask)` (e.g. `[ \t\r\n]*`). -/
def scanWhileBitmask64 (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (base : UInt8) (mask : UInt64) : USize :=
  if h : pos < len then
    let d := (getByte bs len hlen pos h).toUInt64 - base.toUInt64
    if d < 64 && ((mask >>> d) &&& 1) != 0 then
      scanWhileBitmask64 bs len hlen (pos + 1) base mask
    else pos
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- First-order scan while `b` is in a 256-byte LUT (e.g. `[A-Za-z0-9_-]*`). -/
def scanWhileLut (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (tbl : { b : ByteArray // b.size = 256 }) : USize :=
  if h : pos < len then
    if lutMem tbl (getByte bs len hlen pos h) then
      scanWhileLut bs len hlen (pos + 1) tbl
    else pos
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- Fast single-loop skipper for `ws+ | #[^\r\n]*` (used by PPM, TOML, Prometheus). -/
def scanWsAndLineComment (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (wsBase : UInt8) (wsMask : UInt64) (commentByte : UInt8) : USize :=
  if h : pos < len then
    let b := getByte bs len hlen pos h
    let d := b.toUInt64 - wsBase.toUInt64
    if d < 64 && ((wsMask >>> d) &&& 1) != 0 then
      scanWsAndLineComment bs len hlen (pos + 1) wsBase wsMask commentByte
    else if b == commentByte then
      let afterComment := scanUntil2 bs len hlen (pos + 1) 10 13
      scanWsAndLineComment bs len hlen afterComment wsBase wsMask commentByte
    else pos
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  · have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := usize_toNat_add_one h
    omega
  · have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := usize_toNat_add_one h
    have hGe : ∀ (p : USize), p <= scanUntil2 bs len hlen p 10 13 := by
      intro p
      induction hFuel : (len.toNat - p.toNat) generalizing p with
      | zero =>
        unfold scanUntil2
        split
        · rename_i hlt; have := USize.lt_iff_toNat_lt.mp hlt; omega
        · exact USize.le_refl p
      | succ k ih =>
        unfold scanUntil2
        split
        · dsimp only; split
          · exact USize.le_refl p
          · rename_i hlt _
            have hAdd := usize_toNat_add_one hlt
            have hStep := ih (p + 1) (by have := USize.lt_iff_toNat_lt.mp hlt; omega)
            have hLe1 : p <= p + 1 := by
              rw [USize.le_iff_toNat_le, hAdd]; omega
            exact USize.le_trans hLe1 hStep
        · exact USize.le_refl p
    have hAfter := hGe (pos + 1)
    have hAfterNat := USize.le_iff_toNat_le.mp hAfter
    omega

end Lasp.Runtime
