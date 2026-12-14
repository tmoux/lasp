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

/-- Build a 16-byte ASCII low-nibble bitmask table (`tbl.size = 16`) for SIMD `vpshufb` scanning. -/
def mkAsciiNibbleLut (w0 w1 : UInt64) : { tbl : ByteArray // tbl.size = 16 } :=
  let s : Lasp.ByteSet := ⟨w0, w1, 0, 0⟩
  let arr := Array.ofFn (n := 16) fun (lo : Fin 16) =>
    let rec go (hi : Nat) (acc : UInt8) : UInt8 :=
      if hi >= 8 then acc
      else
        let b := UInt8.ofNat (hi * 16 + lo.val)
        let acc' := if s.mem b then acc ||| ((1 : UInt8) <<< UInt8.ofNat hi) else acc
        go (hi + 1) acc'
    go 0 0
  ⟨ByteArray.mk arr, by simp [arr, ByteArray.size]⟩

/-- Slice `bs[start..stop)` as a `ByteArray`. -/
@[inline] def sliceBytes (bs : ByteArray) (start stop : USize) : ByteArray :=
  bs.extract start.toNat stop.toNat

/-- Zero-copy borrowed view into a `ByteArray` slice `[start, stop)`. -/
structure ByteSpan where
  bs    : ByteArray
  start : USize
  stop  : USize

/-- Direct `ByteArray` slice `[start, stop)` → `String` conversion (single allocation,
    no intermediate `ByteArray`). Callers must ensure `[start, stop)` is valid UTF-8
    (e.g., validated by the lexer DFA using `Regex.utf8NonAscii` / ASCII byte sets). -/
@[extern "lasp_bytes_to_string"]
def sliceToStringUnchecked (bs : @& ByteArray) (start stop : USize) : String :=
  String.fromUTF8! (bs.extract start.toNat stop.toNat)

/-- SIMD-accelerated check for whether byte `needle` appears in `bs[start..stop)`. -/
@[extern "lasp_span_contains_byte"]
def spanContainsByte (bs : @& ByteArray) (start stop : USize) (needle : UInt8) : Bool :=
  let e := min stop.toNat bs.size
  go e (Nat.min_le_right _ _) start.toNat
where
  go (e : Nat) (he : e ≤ bs.size) (i : Nat) : Bool :=
    if h : i < e then
      if bs[i]'(Nat.lt_of_lt_of_le h he) == needle then true
      else go e he (i + 1)
    else false
  termination_by e - i

namespace ByteSpan

@[inline] def empty : ByteSpan := ⟨ByteArray.empty, 0, 0⟩

@[inline] def size (s : ByteSpan) : USize :=
  if s.start <= s.stop then s.stop - s.start else 0

@[inline] def extract (s : ByteSpan) : ByteArray :=
  s.bs.extract s.start.toNat s.stop.toNat

@[inline] def toStringUnchecked (s : ByteSpan) : String :=
  sliceToStringUnchecked s.bs s.start s.stop

/-- Extract `[start + trimL, stop - trimR)` directly as a `String` (ideal for quoted tokens). -/
@[inline] def toSubStringUnchecked (s : ByteSpan) (trimL trimR : USize) : String :=
  if s.start + trimL <= s.stop && trimR <= s.stop - (s.start + trimL) then
    sliceToStringUnchecked s.bs (s.start + trimL) (s.stop - trimR)
  else
    ""

@[inline] def containsByte (s : ByteSpan) (needle : UInt8) : Bool :=
  spanContainsByte s.bs s.start s.stop needle

end ByteSpan

/-- Unsigned ASCII base-10 integer parser over `[start, stop)` (inlined, 1-3 digit unrolled). -/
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

/-- Scan forward while `pos < len` and byte `!= c0` (AVX2/SSE2 accelerated). -/
@[extern "lasp_scan_until1"]
def scanUntil1 (bs : @& ByteArray) (len : USize) (hlen : len = bs.usize)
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

/-- Scan forward while `pos < len` and byte `∉ {c0, c1}` (AVX2/SSE2 accelerated). -/
@[extern "lasp_scan_until2"]
def scanUntil2 (bs : @& ByteArray) (len : USize) (hlen : len = bs.usize)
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

/-- Scan forward while `pos < len` and byte `∉ {c0, c1, c2}` (AVX2/SSE2 accelerated). -/
@[extern "lasp_scan_until3"]
def scanUntil3 (bs : @& ByteArray) (len : USize) (hlen : len = bs.usize)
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

/-- Scan forward while `pos < len` and byte `∉ {c0, c1, c2, c3}` (AVX2/SSE2 accelerated). -/
@[extern "lasp_scan_until4"]
def scanUntil4 (bs : @& ByteArray) (len : USize) (hlen : len = bs.usize)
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

/-- First-order scan while `b` is in a 16-byte ASCII nibble LUT (AVX2 `vpshufb` accelerated). -/
@[extern "lasp_scan_while_ascii_lut"]
def scanWhileAsciiLut (bs : @& ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (lo16 : @& { b : ByteArray // b.size = 16 }) : USize :=
  if h : pos < len then
    let b := getByte bs len hlen pos h
    if b < 128 then
      let lo : USize := (b % 16).toUSize
      let entry := lo16.val.uget lo (by
        rw [lo16.property]
        have h1 : (b % 16).toNat < 16 := by
          rw [UInt8.toNat_mod]
          exact Nat.mod_lt _ (by decide)
        simpa [lo] using h1)
      if (entry &&& ((1 : UInt8) <<< (b >>> 4))) != 0 then
        scanWhileAsciiLut bs len hlen (pos + 1) lo16
      else pos
    else pos
  else pos
termination_by len.toNat - pos.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := usize_toNat_add_one h
  omega

/-- Fast single-loop skipper for `ws+ | #[^\r\n]*` (used by PPM, TOML, Prometheus; AVX2 comment skip). -/
@[extern "lasp_scan_ws_comment"]
def scanWsAndLineComment (bs : @& ByteArray) (len : USize) (hlen : len = bs.usize)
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

/-- Inline 0-or-1-byte fast-path peel for `scanWhileBitmask64`
    (zero function calls on 0 whitespace or single-space token separators!). -/
@[inline] def scanWhileBitmask64Fast (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (base : UInt8) (base64 : UInt64) (mask : UInt64) : USize :=
  if h0 : pos < len then
    let d0 := (getByte bs len hlen pos h0).toUInt64 - base64
    if d0 < 64 && ((mask >>> d0) &&& 1) != 0 then
      let p1 := pos + 1
      if h1 : p1 < len then
        let d1 := (getByte bs len hlen p1 h1).toUInt64 - base64
        if d1 < 64 && ((mask >>> d1) &&& 1) != 0 then
          scanWhileBitmask64 bs len hlen (p1 + 1) base mask
        else p1
      else p1
    else pos
  else pos

/-- Inline 0-or-1-byte fast-path peel for `scanWsAndLineComment`
    (zero function calls on 0 whitespace or single-space/newline separators!). -/
@[inline] def scanWsAndLineCommentFast (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (pos : USize) (wsBase : UInt8) (wsBase64 : UInt64) (wsMask : UInt64) (commentByte : UInt8) : USize :=
  if h0 : pos < len then
    let b0 := getByte bs len hlen pos h0
    let d0 := b0.toUInt64 - wsBase64
    if d0 < 64 && ((wsMask >>> d0) &&& 1) != 0 then
      let p1 := pos + 1
      if h1 : p1 < len then
        let b1 := getByte bs len hlen p1 h1
        let d1 := b1.toUInt64 - wsBase64
        if d1 < 64 && ((wsMask >>> d1) &&& 1) != 0 then
          scanWsAndLineComment bs len hlen (p1 + 1) wsBase wsMask commentByte
        else if b1 == commentByte then
          scanWsAndLineComment bs len hlen p1 wsBase wsMask commentByte
        else p1
      else p1
    else if b0 == commentByte then
      scanWsAndLineComment bs len hlen pos wsBase wsMask commentByte
    else pos
  else pos

/-- Non-recursive `@[inline]` 1-3 digit unrolled unsigned ASCII integer scanner+parser
    (falls back to `scanWhileRange` + `parseAsciiIntFast` for ≥ 4 digits).
    Guarantees 100% inlining with zero heap allocations and a single pass over 1-3 digit ints. -/
@[inline] def scanParseUIntInline {ρ : Type}
    (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (tokStart pos : USize) (d0 : UInt8) (k : USize → Int → ρ) : ρ :=
  let a0 := (d0 - 48).toUInt64
  if h1 : pos < len then
    let b1 := getByte bs len hlen pos h1
    if (48 : UInt8) <= b1 && b1 <= (57 : UInt8) then
      let a1 := a0 * 10 + (b1 - 48).toUInt64
      let p1 := pos + 1
      if h2 : p1 < len then
        let b2 := getByte bs len hlen p1 h2
        if (48 : UInt8) <= b2 && b2 <= (57 : UInt8) then
          let a2 := a1 * 10 + (b2 - 48).toUInt64
          let p2 := p1 + 1
          if h3 : p2 < len then
            let b3 := getByte bs len hlen p2 h3
            if (48 : UInt8) <= b3 && b3 <= (57 : UInt8) then
              let pEnd := scanWhileRange bs len hlen (p2 + 1) 48 57
              k pEnd (parseAsciiIntFast bs len hlen tokStart pEnd)
            else k p2 (Int.ofNat a2.toNat)
          else k p2 (Int.ofNat a2.toNat)
        else k p1 (Int.ofNat a1.toNat)
      else k p1 (Int.ofNat a1.toNat)
    else k pos (Int.ofNat a0.toNat)
  else k pos (Int.ofNat a0.toNat)

end Lasp.Runtime
