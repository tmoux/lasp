import Lasp.Regex
import Lasp.Proofs.Regex
import Lasp.Action
import Lasp.Token
import Lasp.Runtime

/-!
# Lasp.Lexer

Regular-expression lexer specification and priority-preserving canonicalizer
with statically enforced non-nullability proofs (`hNonNull : regex.nullable = false`)
and pairwise-disjoint canonicalized rules (`flap` §4.1).
-/

namespace Lasp

/-- Action attached to a lexer rule producing tokens of family `(Tok, Payload)`. -/
inductive LexAction (arr : Type → Type → Type) (S : Type) (Tok : Type) (Payload : Tok → Type) where
  | skip
  | emitUnit (t : Tok) (h : Payload t = Unit := by rfl)
  | emitConst (t : Tok) (val : arr Unit (Payload t))
  | emitSlice (t : Tok) (h : Payload t = S := by rfl)
  | emitWith (t : Tok) (f : arr S (Payload t))
  | emitWithSpan (t : Tok) (f : arr Runtime.ByteSpan (Payload t))
  | emitInt (t : Tok) (h : Payload t = Int := by rfl)

/-- A single lexer rule pairing a regex with its action. -/
structure LexRule (arr : Type → Type → Type) (S : Type) (Tok : Type) (Payload : Tok → Type) where
  regex  : Regex
  action : LexAction arr S Tok Payload

/-- A lexer is a priority-ordered list of rules (earlier rules win ties). -/
abbrev Lexer (arr : Type → Type → Type) (S : Type) (Tok : Type) (Payload : Tok → Type) :=
  List (LexRule arr S Tok Payload)

abbrev StagedLexer (S : Type) (Tok : Type) (Payload : Tok → Type) :=
  Lexer SAct S Tok Payload

abbrev EnumLexer (S : Type) (Tok : Type) :=
  Lexer SAct S Tok (UnitPayload Tok)

/-- Errors rejected statically during lexer canonicalization. -/
inductive LexerError where
  | emptyLexer
  | nullableRule (ruleIndex : Nat)
  deriving BEq, DecidableEq, Repr

instance : ToString LexerError where
  toString
    | .emptyLexer => "lexer has no rules"
    | .nullableRule i => s!"lexer rule #{i} is nullable (matches empty input); all lexer rules must consume ≥ 1 byte"

/--
A canonicalized lexer rule carrying a **compile-time proof** that its regex is
non-nullable (`hNonNull : regex.nullable = false`). This statically guarantees
every matched token or skipped lexeme strictly advances the input cursor.
-/
structure CanonRule (arr : Type → Type → Type) (S : Type) (Tok : Type) (Payload : Tok → Type) where
  regex    : Regex
  action   : LexAction arr S Tok Payload
  hNonNull : regex.nullable = false

/--
Canonicalized lexer:
- `skipRegex` is the union of all canonicalized skip rules (also proved non-nullable).
- `tokenRules` are the canonicalized token-emitting rules, each proved non-nullable
  and constructed to be pairwise disjoint via priority-respecting complementation.
- `allRules` preserves the full list of canonicalized rules (skip + token) for
  formal disjointness and priority-preservation proofs.
-/
structure CanonicalLexer (arr : Type → Type → Type) (S : Type) (Tok : Type) (Payload : Tok → Type) where
  skipRegex    : Regex
  hSkipNonNull : skipRegex.nullable = false
  tokenRules   : List (CanonRule arr S Tok Payload)
  allRules     : List (CanonRule arr S Tok Payload)

namespace Lexer

/-- Smart-constructor helper lemma: `mkInter r1 r2` is non-nullable if `r1` is non-nullable. -/
theorem mkInter_nonNull_left (r1 r2 : Regex) (h : r1.nullable = false) :
    (Regex.mkInter r1 r2).nullable = false := by
  cases hN : (Regex.mkInter r1 r2).nullable with
  | false => rfl
  | true =>
    have hm := (Regex.nullable_iff _).mp hN
    rw [Regex.matches_mkInter] at hm
    have ht := (Regex.nullable_iff r1).mpr hm.1
    rw [h] at ht
    contradiction

/-- `mkAlt r1 r2` is non-nullable whenever both `r1` and `r2` are non-nullable. -/
theorem mkAlt_nonNull (r1 r2 : Regex) (h1 : r1.nullable = false) (h2 : r2.nullable = false) :
    (Regex.mkAlt r1 r2).nullable = false := by
  cases hN : (Regex.mkAlt r1 r2).nullable with
  | false => rfl
  | true =>
    have hm := (Regex.nullable_iff _).mp hN
    rw [Regex.matches_mkAlt] at hm
    rcases hm with hm1 | hm2
    · have ht := (Regex.nullable_iff r1).mpr hm1; rw [h1] at ht; contradiction
    · have ht := (Regex.nullable_iff r2).mpr hm2; rw [h2] at ht; contradiction

def canonLoop
    (idx : Nat)
    (seen : Regex)
    (skipAcc : Regex)
    (hSkipAcc : skipAcc.nullable = false)
    (tokAcc : List (CanonRule arr S Tok Payload))
    (allAcc : List (CanonRule arr S Tok Payload)) :
    List (LexRule arr S Tok Payload) →
    Except LexerError (CanonicalLexer arr S Tok Payload)
  | [] =>
    .ok {
      skipRegex := skipAcc
      hSkipNonNull := hSkipAcc
      tokenRules := tokAcc.reverse
      allRules := allAcc.reverse
    }
  | rule :: rest =>
    if hNull : rule.regex.nullable = true then
      .error (.nullableRule idx)
    else
      have hFalse : rule.regex.nullable = false := Bool.eq_false_iff.mpr hNull
      let disj := Regex.mkInter rule.regex (Regex.mkCompl seen)
      have hDisj : disj.nullable = false := mkInter_nonNull_left rule.regex (Regex.mkCompl seen) hFalse
      let seen' := Regex.mkAlt seen rule.regex
      let crule : CanonRule arr S Tok Payload := ⟨disj, rule.action, hDisj⟩
      match rule.action with
      | .skip =>
        let skipAcc' := Regex.mkAlt skipAcc disj
        have hSkipAcc' : skipAcc'.nullable = false := mkAlt_nonNull skipAcc disj hSkipAcc hDisj
        canonLoop (idx + 1) seen' skipAcc' hSkipAcc' tokAcc (crule :: allAcc) rest
      | _ =>
        canonLoop (idx + 1) seen' skipAcc hSkipAcc (crule :: tokAcc) (crule :: allAcc) rest

/--
Canonicalize a priority-ordered `Lexer`:
1. Rejects empty lexers and any nullable rule.
2. Replaces each rule `r_i` with `r_i ∩ ¬(r_0 ∪ ... ∪ r_{i-1})` so all
   canonicalized rules are **pairwise disjoint** while preserving longest-match
   and priority semantics.
3. Attaches a static proof `hNonNull : r_i'.nullable = false` to every rule!
-/
def canonicalize (rules : Lexer arr S Tok Payload) :
    Except LexerError (CanonicalLexer arr S Tok Payload) :=
  match rules with
  | [] => .error .emptyLexer
  | _ => canonLoop 0 .bot .bot rfl [] [] rules

/-- Parse an unsigned ASCII base-10 integer from a `ByteArray` slice `[start, stop)`. -/
@[inline] def parseAsciiInt (bs : ByteArray) (start stop : Nat) : Int := Id.run do
  let mut acc : Int := 0
  let mut i := start
  while i < stop do
    if h : i < bs.size then
      let b := bs[i]
      acc := acc * 10 + Int.ofNat (b.toNat - 48)
    i := i + 1
  return acc

-- ---------------------------------------------------------------------------
-- Ergonomic Lexer Builders
-- ---------------------------------------------------------------------------

def skip : LexAction arr S Tok Payload := .skip

def emit (t : Tok) (h : Payload t = Unit := by rfl) : LexAction arr S Tok Payload :=
  .emitUnit t h

def emitEnum (t : Tok) : LexAction arr S Tok (UnitPayload Tok) :=
  .emitUnit t rfl

def emitConst (t : Tok) (v : arr Unit (Payload t)) : LexAction arr S Tok Payload :=
  .emitConst t v

def emitSlice (t : Tok) (h : Payload t = S := by rfl) : LexAction arr S Tok Payload :=
  .emitSlice t h

def emitWith (t : Tok) (f : arr S (Payload t)) : LexAction arr S Tok Payload :=
  .emitWith t f

/-- Zero-copy slice decoder receiving a `Runtime.ByteSpan` `(bs, start, stop)` without
    allocating an intermediate `ByteArray`. -/
def emitWithSpan (t : Tok) (f : arr Runtime.ByteSpan (Payload t)) : LexAction arr S Tok Payload :=
  .emitWithSpan t f

def emitInt (t : Tok) (h : Payload t = Int := by rfl) : LexAction arr S Tok Payload :=
  .emitInt t h

infixr:50 " ==> " => LexRule.mk

end Lexer
end Lasp
