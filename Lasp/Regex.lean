import Lasp.Regex.ByteSet

/-!
# Lasp.Regex

Extended regular expressions over 256-bit `ByteSet`s with Brzozowski
derivatives, smart constructors, derivative equivalence-class partitioning
(`charClasses`), and formal language semantics (`Regex.Matches`).
-/

namespace Lasp

/-- Extended regular expressions over raw bytes (`UInt8`). -/
inductive Regex where
  | bot
  | eps
  | bytes (s : ByteSet)
  | seq (r1 r2 : Regex)
  | alt (r1 r2 : Regex)
  | star (r : Regex)
  | inter (r1 r2 : Regex)
  | compl (r : Regex)
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Regex

/-- Formal denotational language semantics of a `Regex` over byte lists. -/
def Matches : Regex → List UInt8 → Prop
  | .bot, _ => False
  | .eps, w => w = []
  | .bytes s, w => ∃ b, w = [b] ∧ s.mem b = true
  | .seq r1 r2, w => ∃ w1 w2, w = w1 ++ w2 ∧ Matches r1 w1 ∧ Matches r2 w2
  | .alt r1 r2, w => Matches r1 w ∨ Matches r2 w
  | .star r, w => ∃ ws : List (List UInt8), w = ws.flatten ∧ ∀ x ∈ ws, Matches r x
  | .inter r1 r2, w => Matches r1 w ∧ Matches r2 w
  | .compl r, w => ¬ Matches r w

/-- Decidable nullability predicate (`nullable r = true ↔ r.Matches []`). -/
def nullable : Regex → Bool
  | .bot => false
  | .eps => true
  | .bytes _ => false
  | .seq r1 r2 => r1.nullable && r2.nullable
  | .alt r1 r2 => r1.nullable || r2.nullable
  | .star _ => true
  | .inter r1 r2 => r1.nullable && r2.nullable
  | .compl r => !r.nullable

/-- Smart constructor for byte sets: empty set collapses to `.bot`. -/
def mkBytes (s : ByteSet) : Regex :=
  if s.isEmpty then .bot else .bytes s

/-- Smart constructor for concatenation (preserves `Matches` and normalizes). -/
def mkSeq : Regex → Regex → Regex
  | .bot, _ => .bot
  | _, .bot => .bot
  | .eps, r => r
  | r, .eps => r
  | .seq a b, c => mkSeq a (mkSeq b c)
  | a, b => .seq a b

/-- Try merging two `.bytes` regexes under alternation. -/
def tryMergeAltBytes : Regex → Regex → Option Regex
  | .bytes s1, .bytes s2 => some (mkBytes (s1.union s2))
  | _, _ => none

/-- Insert a non-`.alt`, non-`.bot` branch `a` into a right-associated `.alt` chain `b`,
    merging `.bytes` leaves and deduplicating identical branches across the spine. -/
def insertAlt (a : Regex) : Regex → Regex
  | .bot => a
  | .alt x y =>
    if a == x then .alt x y
    else
      match tryMergeAltBytes a x with
      | some m => if m == .bot then y else .alt m y
      | none => .alt x (insertAlt a y)
  | b =>
    if a == b then b
    else
      match tryMergeAltBytes a b with
      | some m => m
      | none => .alt a b

/-- Smart constructor for alternation (flattens nested `.alt`, merges `ByteSet`s,
    and eliminates `.bot` and duplicate branches across nested trees). -/
def mkAlt : Regex → Regex → Regex
  | .bot, r => r
  | r, .bot => r
  | .alt a b, c => mkAlt a (mkAlt b c)
  | a, b => insertAlt a b

/-- Smart constructor for Kleene star. -/
def mkStar : Regex → Regex
  | .bot => .eps
  | .eps => .eps
  | .star r => .star r
  | r => .star r

/-- Try merging two `.bytes` regexes under intersection. -/
def tryMergeInterBytes : Regex → Regex → Option Regex
  | .bytes s1, .bytes s2 => some (mkBytes (s1.inter s2))
  | _, _ => none

/-- Insert a non-`.inter`, non-`.bot` conjunct `a` into a right-associated `.inter` chain `b`,
    merging `.bytes` leaves, short-circuiting `.bot`, and deduplicating identical conjuncts. -/
def insertInter (a : Regex) : Regex → Regex
  | .bot => .bot
  | .inter x y =>
    if a == x then .inter x y
    else
      match tryMergeInterBytes a x with
      | some m => if m == .bot then .bot else .inter m y
      | none =>
        let rest := insertInter a y
        if rest == .bot then .bot else .inter x rest
  | b =>
    if a == b then b
    else
      match tryMergeInterBytes a b with
      | some m => m
      | none => .inter a b

/-- Smart constructor for intersection (flattens nested `.inter`, merges `ByteSet`s,
    eliminates `.compl .bot` and duplicate conjuncts across nested trees). -/
def mkInter : Regex → Regex → Regex
  | .bot, _ => .bot
  | _, .bot => .bot
  | .compl .bot, r => r
  | r, .compl .bot => r
  | .inter a b, c => mkInter a (mkInter b c)
  | a, b => insertInter a b

/-- Smart constructor for complement. -/
def mkCompl : Regex → Regex
  | .compl r => r
  | r => .compl r

/-- Exact Brzozowski derivative with respect to byte `b`. -/
def deriv (b : UInt8) : Regex → Regex
  | .bot => .bot
  | .eps => .bot
  | .bytes s => if s.mem b then .eps else .bot
  | .seq r1 r2 =>
    let d1 := mkSeq (deriv b r1) r2
    if r1.nullable then mkAlt d1 (deriv b r2) else d1
  | .alt r1 r2 => mkAlt (deriv b r1) (deriv b r2)
  | .star r => mkSeq (deriv b r) (.star r)
  | .inter r1 r2 => mkInter (deriv b r1) (deriv b r2)
  | .compl r => mkCompl (deriv b r)

/-- Executable regex match via iterated Brzozowski derivatives. -/
def matchList (r : Regex) : List UInt8 → Bool
  | [] => r.nullable
  | b :: bs => matchList (r.deriv b) bs

def matchBytes (r : Regex) (bs : ByteArray) : Bool :=
  matchList r bs.toList

/-- Refine two partitions of the 256-byte alphabet into their coarsest common refinement. -/
def refinePartitions (p1 p2 : List ByteSet) : List ByteSet :=
  p1.foldl (init := []) fun acc s1 =>
    p2.foldl (init := acc) fun acc2 s2 =>
      let inter := s1.inter s2
      if inter.isEmpty then acc2 else inter :: acc2

/-- Derivative equivalence classes of a regex (every byte in a class has the same derivative). -/
def charClasses : Regex → List ByteSet
  | .bot => [ByteSet.full]
  | .eps => [ByteSet.full]
  | .bytes s =>
    if s.isEmpty || s.isFull then [ByteSet.full]
    else [s, s.compl]
  | .seq r1 r2 =>
    if r1.nullable then refinePartitions (charClasses r1) (charClasses r2)
    else charClasses r1
  | .alt r1 r2 => refinePartitions (charClasses r1) (charClasses r2)
  | .star r => charClasses r
  | .inter r1 r2 => refinePartitions (charClasses r1) (charClasses r2)
  | .compl r => charClasses r

/-- Common derivative equivalence classes across a list of regexes. -/
def charClassesMany (rs : List Regex) : List ByteSet :=
  rs.foldl (fun acc r => refinePartitions acc (charClasses r)) [ByteSet.full]

-- ---------------------------------------------------------------------------
-- Ergonomic Regex Combinators
-- ---------------------------------------------------------------------------

def byte (b : UInt8) : Regex := mkBytes (ByteSet.singleton b)

def char (c : Char) : Regex :=
  let bs := c.toString.toUTF8.toList
  bs.foldr (fun b acc => mkSeq (byte b) acc) .eps

def byteRange (lo hi : UInt8) : Regex := mkBytes (ByteSet.range lo hi)

/-- ASCII character range `[lo, hi]`. -/
def charRange (lo hi : Char) : Regex :=
  if lo.toNat < 128 && hi.toNat < 128 then
    byteRange (UInt8.ofNat lo.toNat) (UInt8.ofNat hi.toNat)
  else
    .bot

def oneOf (s : String) : Regex := mkBytes (ByteSet.ofString s)

def noneOf (s : String) : Regex := mkBytes (ByteSet.ofString s).compl

def anyByte : Regex := .bytes ByteSet.full

def string (s : String) : Regex :=
  s.toUTF8.toList.foldr (fun b acc => mkSeq (byte b) acc) .eps

def plus (r : Regex) : Regex := mkSeq r (mkStar r)

def opt (r : Regex) : Regex := mkAlt r .eps

def rep : Nat → Regex → Regex
  | 0, _ => .eps
  | n + 1, r => mkSeq r (rep n r)

def alts (rs : List Regex) : Regex :=
  rs.foldr mkAlt .bot

def digit : Regex := byteRange 48 57
def lower : Regex := byteRange 97 122
def upper : Regex := byteRange 65 90
def alpha : Regex := mkAlt lower upper
def alphaNum : Regex := mkAlt alpha digit
def hexDigit : Regex := mkAlt digit (mkAlt (byteRange 65 70) (byteRange 97 102))
def space : Regex := oneOf " \t\r\n"

/-- UTF-8 continuation byte (`0x80..0xBF`). -/
def utf8Cont : Regex := byteRange 0x80 0xBF

/-- RFC 3629 exact multi-byte UTF-8 scalar value (`U+0080..U+10FFFF`, excluding
    overlong encodings and UTF-16 surrogates `U+D800..U+DFFF`). -/
def utf8NonAscii : Regex :=
  let b2 := mkSeq (byteRange 0xC2 0xDF) utf8Cont
  let b3 := alts [
    mkSeq (byte 0xE0) (mkSeq (byteRange 0xA0 0xBF) utf8Cont),
    mkSeq (byteRange 0xE1 0xEC) (mkSeq utf8Cont utf8Cont),
    mkSeq (byte 0xED) (mkSeq (byteRange 0x80 0x9F) utf8Cont),
    mkSeq (byteRange 0xEE 0xEF) (mkSeq utf8Cont utf8Cont)
  ]
  let b4 := alts [
    mkSeq (byte 0xF0) (mkSeq (byteRange 0x90 0xBF) (mkSeq utf8Cont utf8Cont)),
    mkSeq (byteRange 0xF1 0xF3) (mkSeq utf8Cont (mkSeq utf8Cont utf8Cont)),
    mkSeq (byte 0xF4) (mkSeq (byteRange 0x80 0x8F) (mkSeq utf8Cont utf8Cont))
  ]
  mkAlt b2 (mkAlt b3 b4)

/-- Any valid RFC 3629 UTF-8 Unicode scalar value (`U+0000..U+10FFFF`). -/
def utf8Char : Regex := mkAlt (byteRange 0x00 0x7F) utf8NonAscii

/-- Any valid RFC 3629 UTF-8 scalar value with ASCII code point `>= lo` (e.g. `0x20` for JSON). -/
def utf8From (lo : UInt8) : Regex := mkAlt (byteRange lo 0x7F) utf8NonAscii

infixr:65 " ++ᵣ " => Regex.mkSeq
infixr:60 " |ᵣ " => Regex.mkAlt

end Regex
end Lasp
