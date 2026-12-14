/-!
# Lasp.Regex.ByteSet

256-bit byte sets (`w0..w3 : UInt64`), Boolean algebra operations,
compile-time `ByteSetPred` predicate synthesis (`eq`, `range`, generalized
`orRange`, 64-bit register `bitmask64`, and 256-byte `lut`), and exact
16-byte ASCII low-nibble bitmask tables for SIMD (`vpshufb`) scanning.
-/

namespace Lasp

/-- Exact 256-bit set of bytes represented as four unboxed `UInt64` words. -/
structure ByteSet where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving BEq, DecidableEq, Repr, Hashable, Inhabited

namespace ByteSet

instance : Ord ByteSet where
  compare a b :=
    match compare a.w0 b.w0 with
    | .eq =>
      match compare a.w1 b.w1 with
      | .eq =>
        match compare a.w2 b.w2 with
        | .eq => compare a.w3 b.w3
        | o => o
      | o => o
    | o => o

def empty : ByteSet := ⟨0, 0, 0, 0⟩

def full : ByteSet :=
  ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩

@[inline] def isEmpty (s : ByteSet) : Bool :=
  (s.w0 ||| s.w1 ||| s.w2 ||| s.w3) == 0

@[inline] def isFull (s : ByteSet) : Bool :=
  (s.w0 &&& s.w1 &&& s.w2 &&& s.w3) == 0xFFFFFFFFFFFFFFFF

@[inline] def isAsciiOnly (s : ByteSet) : Bool :=
  (s.w2 ||| s.w3) == 0

@[inline] def union (a b : ByteSet) : ByteSet :=
  ⟨a.w0 ||| b.w0, a.w1 ||| b.w1, a.w2 ||| b.w2, a.w3 ||| b.w3⟩

@[inline] def inter (a b : ByteSet) : ByteSet :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3⟩

@[inline] def compl (a : ByteSet) : ByteSet :=
  ⟨~~~a.w0, ~~~a.w1, ~~~a.w2, ~~~a.w3⟩

@[inline] def diff (a b : ByteSet) : ByteSet :=
  ⟨a.w0 &&& ~~~b.w0, a.w1 &&& ~~~b.w1, a.w2 &&& ~~~b.w2, a.w3 &&& ~~~b.w3⟩

@[inline] def disjoint (a b : ByteSet) : Bool :=
  (inter a b).isEmpty

@[inline] def subset (a b : ByteSet) : Bool :=
  (diff a b).isEmpty

/-- Membership test for byte `b`. -/
@[inline] def mem (s : ByteSet) (b : UInt8) : Bool :=
  let v := b.toUInt64
  let bit := (1 : UInt64) <<< (v &&& 63)
  let word := v >>> 6
  if word == 0 then (s.w0 &&& bit) != 0
  else if word == 1 then (s.w1 &&& bit) != 0
  else if word == 2 then (s.w2 &&& bit) != 0
  else (s.w3 &&& bit) != 0

/-- Construct a singleton `ByteSet` containing only byte `b`. -/
@[inline] def singleton (b : UInt8) : ByteSet :=
  let v := b.toUInt64
  let bit := (1 : UInt64) <<< (v &&& 63)
  let word := v >>> 6
  if word == 0 then ⟨bit, 0, 0, 0⟩
  else if word == 1 then ⟨0, bit, 0, 0⟩
  else if word == 2 then ⟨0, 0, bit, 0⟩
  else ⟨0, 0, 0, bit⟩

/-- Insert a single byte `b` into `s`. -/
@[inline] def insert (s : ByteSet) (b : UInt8) : ByteSet :=
  union s (singleton b)

/-- Construct a `ByteSet` from an inclusive range `[lo, hi]`. -/
def range (lo hi : UInt8) : ByteSet :=
  if lo > hi then empty
  else Id.run do
    let mut s := empty
    for i in [lo.toNat : hi.toNat + 1] do
      s := s.insert (UInt8.ofNat i)
    return s

def ofList (bs : List UInt8) : ByteSet :=
  bs.foldl insert empty

def ofString (str : String) : ByteSet :=
  ofList str.toUTF8.toList

def toList (s : ByteSet) : List UInt8 := Id.run do
  let mut acc : Array UInt8 := #[]
  for i in [0 : 256] do
    let b := UInt8.ofNat i
    if s.mem b then
      acc := acc.push b
  return acc.toList

def firstByte (s : ByteSet) : Option UInt8 := Id.run do
  for i in [0 : 256] do
    let b := UInt8.ofNat i
    if s.mem b then
      return some b
  return none

def count (s : ByteSet) : Nat := Id.run do
  let mut n := 0
  for i in [0 : 256] do
    if s.mem (UInt8.ofNat i) then
      n := n + 1
  return n

/-- Decompose a `ByteSet` into minimal sorted disjoint inclusive ranges `[(lo, hi)]`. -/
def toRanges (s : ByteSet) : List (UInt8 × UInt8) := Id.run do
  let mut res : Array (UInt8 × UInt8) := #[]
  let mut inRange := false
  let mut lo : UInt8 := 0
  for i in [0 : 256] do
    let b := UInt8.ofNat i
    if s.mem b then
      if !inRange then
        inRange := true
        lo := b
    else
      if inRange then
        res := res.push (lo, UInt8.ofNat (i - 1))
        inRange := false
  if inRange then
    res := res.push (lo, 255)
  return res.toList

/-- Build a `ByteSet` from a predicate `p : UInt8 → Bool`. -/
def ofPred (p : UInt8 → Bool) : ByteSet := Id.run do
  let mut s := empty
  for i in [0 : 256] do
    let b := UInt8.ofNat i
    if p b then
      s := s.insert b
  return s

/--
Cost-ordered compile-time predicate representation for testing byte membership.
Ordered from cheapest to most general:
1. `empty` / `any` (0 instructions)
2. `eq b` (1 compare)
3. `range lo hi` (1 sub + 1 unsigned compare)
4. `orRange mask lo hi` (`(b ||| mask) ∈ [lo, hi]`, e.g., `[A-Za-z]`, `[A-Fa-f]`, `[eE]`)
5. `bitmask64 base mask` (single-register shift+mask for span < 64)
6. `lut s` (exact 256-byte table or 4-word fallback)
-/
inductive ByteSetPred where
  | empty
  | any
  | eq (b : UInt8)
  | range (lo hi : UInt8)
  | orRange (mask lo hi : UInt8)
  | bitmask64 (base : UInt8) (mask : UInt64)
  | lut (s : ByteSet)
  deriving BEq, DecidableEq, Repr

/-- Semantics of a synthesized `ByteSetPred` on byte `b`. -/
@[inline] def evalPred (p : ByteSetPred) (b : UInt8) : Bool :=
  match p with
  | .empty => false
  | .any => true
  | .eq c => b == c
  | .range lo hi => lo <= b && b <= hi
  | .orRange mask lo hi =>
    let m := b ||| mask
    lo <= m && m <= hi
  | .bitmask64 base mask =>
    let d := b.toUInt64 - base.toUInt64
    d < 64 && ((mask >>> d) &&& 1) != 0
  | .lut s => s.mem b

/-- Exactness check over all 256 byte values (decidable!). -/
def predMatchesSet (p : ByteSetPred) (s : ByteSet) : Bool :=
  (List.range 256).all fun i =>
    let b := UInt8.ofNat i
    evalPred p b == s.mem b

/-- Try to synthesize a single-bit `orRange` predicate `(b ||| mask) ∈ [lo', hi']`. -/
def tryOrRange (s : ByteSet) (ranges : List (UInt8 × UInt8)) : Option ByteSetPred :=
  match ranges with
  | [(lo1, hi1), (lo2, hi2)] =>
    let diff1 := lo1 ^^^ lo2
    let diff2 := hi1 ^^^ hi2
    -- Check that diff1 == diff2 is a single power-of-two bit, and clearing it in lo1..hi1
    -- matches setting it in lo2..hi2.
    if diff1 != 0 && diff1 == diff2 && (diff1 &&& (diff1 - 1)) == 0 then
      let cand := ByteSetPred.orRange diff1 (lo1 ||| diff1) (hi1 ||| diff1)
      if predMatchesSet cand s then some cand else none
    else
      none
  | _ => none

/-- Try to synthesize a 64-bit register bitmask predicate when `maxByte - minByte < 64`. -/
def tryBitmask64 (s : ByteSet) (ranges : List (UInt8 × UInt8)) : Option ByteSetPred :=
  match ranges.head?, ranges.getLast? with
  | some (lo, _), some (_, hi) =>
    if hi.toNat - lo.toNat < 64 then
      let mask := Id.run do
        let mut m : UInt64 := 0
        for i in [lo.toNat : hi.toNat + 1] do
          if s.mem (UInt8.ofNat i) then
            m := m ||| ((1 : UInt64) <<< (i - lo.toNat).toUInt64)
        return m
      let cand := ByteSetPred.bitmask64 lo mask
      if predMatchesSet cand s then some cand else none
    else
      none
  | _, _ => none

/--
Synthesize the lowest-cost exact predicate for `s`.
Every non-fallback branch is verified by `predMatchesSet` (or directly
discharged by exactness of `empty`/`any`/`eq`/`range`), making the
soundness theorem `evalPred (synthesizePred s) b = s.mem b` provable!
-/
def synthesizePred (s : ByteSet) : ByteSetPred :=
  if s.isEmpty then .empty
  else if s.isFull then .any
  else
    let ranges := s.toRanges
    match ranges with
    | [(lo, hi)] =>
      let cand := if lo == hi then ByteSetPred.eq lo else ByteSetPred.range lo hi
      if predMatchesSet cand s then cand else .lut s
    | _ =>
      match tryOrRange s ranges with
      | some p => p
      | none =>
        match tryBitmask64 s ranges with
        | some p => p
        | none => .lut s

/-- Exact 8-bit low-nibble column for the 16-byte ASCII nibble LUT (`lo < 16`). -/
@[inline] def asciiNibbleEntry (s : ByteSet) (lo : UInt8) : UInt8 :=
  (if s.mem lo then 1 else 0) |||
  (if s.mem (16 + lo) then 2 else 0) |||
  (if s.mem (32 + lo) then 4 else 0) |||
  (if s.mem (48 + lo) then 8 else 0) |||
  (if s.mem (64 + lo) then 16 else 0) |||
  (if s.mem (80 + lo) then 32 else 0) |||
  (if s.mem (96 + lo) then 64 else 0) |||
  (if s.mem (112 + lo) then 128 else 0)

/--
Build an exact 16-byte low-nibble bitmask table for any ASCII-only `ByteSet` (`b < 128`).
For byte `b < 128`, let `lo = b &&& 0x0F` and `hi = b >>> 4` (so `hi ∈ [0, 7]`).
Then `b ∈ s ↔ (tbl[lo] &&& (1 <<< hi)) != 0`.
This matches the x86 AVX2 `vpshufb` nibble-LUT SIMD kernel directly.
-/
def buildAsciiNibbleLut (s : ByteSet) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 16) fun (lo : Fin 16) => asciiNibbleEntry s (UInt8.ofNat lo.val))

/-- Reference evaluator for the 16-byte ASCII nibble LUT. -/
@[inline] def evalAsciiNibbleLut (tbl : ByteArray) (b : UInt8) : Bool :=
  if b >= 128 then false
  else
    let lo := (b &&& 0x0F).toNat
    let hi := b >>> 4
    let entry := if h : lo < tbl.size then tbl[lo] else 0
    (entry &&& ((1 : UInt8) <<< hi)) != 0

/-- Build a 256-byte lookup table (`0` or `1` per byte). -/
def toByteTable (s : ByteSet) : ByteArray := Id.run do
  let mut tbl := ByteArray.mk (Array.replicate 256 0)
  for i in [0 : 256] do
    if s.mem (UInt8.ofNat i) then
      tbl := tbl.set! i 1
  return tbl

end ByteSet
end Lasp
