/-!
# Lasp.Types

Algebraic context-free grammar types `(nullable, first, flast, guarded)`
from Krishnaswami & Yallop (PLDI 2019), *A Typed, Algebraic Approach to Parsing*,
together with decidable `apart` and `separable` predicates and terminating
fixed-point iteration.
-/

namespace Lasp

/-- Canonical deduplicated token set represented as a `List Tok`. -/
abbrev TokSet (Tok : Type) := List Tok

namespace TokSet

variable {Tok : Type} [DecidableEq Tok]

def empty : TokSet Tok := []

def singleton (t : Tok) : TokSet Tok := [t]

def mem (t : Tok) (s : TokSet Tok) : Bool :=
  s.contains t

def insert (t : Tok) (s : TokSet Tok) : TokSet Tok :=
  if s.contains t then s else t :: s

def union (s1 s2 : TokSet Tok) : TokSet Tok :=
  s1.foldr insert s2

def inter (s1 s2 : TokSet Tok) : TokSet Tok :=
  s1.filter (fun t => s2.contains t)

def isEmpty (s : TokSet Tok) : Bool :=
  List.isEmpty s

def disjoint (s1 s2 : TokSet Tok) : Bool :=
  (inter s1 s2).isEmpty

/-- Set equality (order-independent) for fixed-point convergence checks. -/
def setEq (s1 s2 : TokSet Tok) : Bool :=
  s1.all (fun t => s2.contains t) && s2.all (fun t => s1.contains t)

end TokSet

/--
Semantic type of a context-free grammar expression (Krishnaswami & Yallop, PLDI 2019):
- `nullable`: whether the grammar may match the empty token string `[]`.
- `first`: set of tokens that may appear at the start of a matched string.
- `flast`: set of tokens that may immediately follow a matched prefix (follow-last).
- `guarded`: whether every recursive variable reference is guarded by a non-nullable prefix.
-/
structure Tp (Tok : Type) where
  nullable : Bool
  first    : TokSet Tok
  flast    : TokSet Tok
  guarded  : Bool
  deriving Repr

namespace Tp

variable {Tok : Type} [DecidableEq Tok]

def tpEq (t1 t2 : Tp Tok) : Bool :=
  t1.nullable == t2.nullable &&
  TokSet.setEq t1.first t2.first &&
  TokSet.setEq t1.flast t2.flast &&
  t1.guarded == t2.guarded

/-- True when the type denotes the empty language (independent of `guarded`). -/
def isEmptyType (t : Tp Tok) : Bool :=
  !t.nullable && t.first.isEmpty && t.flast.isEmpty

def makeGuarded (t : Tp Tok) : Tp Tok :=
  { t with guarded := true }

/-- Loop separability predicate: is `L1 · L2` unambiguous with a non-nullable left operand
    (required for Kleene-star / `foldL` / `foldL1` bodies so loops always make progress)? -/
def separable (t1 t2 : Tp Tok) : Bool :=
  TokSet.disjoint t1.flast t2.first && !t1.nullable

/-- Full LL(1) sequence separability: is `L1 · L2` unambiguous with 1-token lookahead,
    allowing a nullable left operand `L1` whenever `FIRST(L1) ∩ FIRST(L2) = ∅`? -/
def seqSeparable (t1 t2 : Tp Tok) : Bool :=
  TokSet.disjoint t1.flast t2.first && (!t1.nullable || TokSet.disjoint t1.first t2.first)

/-- Apartness predicate: is `L1 ∨ L2` unambiguous with 1-token lookahead? -/
def apart (t1 t2 : Tp Tok) : Bool :=
  TokSet.disjoint t1.first t2.first && !(t1.nullable && t2.nullable)

def tBot : Tp Tok :=
  { nullable := false, first := [], flast := [], guarded := true }

def tEps : Tp Tok :=
  { nullable := true, first := [], flast := [], guarded := true }

def tTok (c : Tok) : Tp Tok :=
  { nullable := false, first := [c], flast := [], guarded := true }

/-- Bottom element of the type lattice for fixed-point iteration.
    Note: `guarded` is ordered antithetically (`true ⊑ false`, i.e. `unguarded := !guarded`
    grows monotonically from `false` to `true`) so that `tConcat` remains monotone in `TpLe4`
    even when `t1.nullable` flips from `false` to `true` under full LL(1) sequencing. -/
def tMin : Tp Tok :=
  { nullable := false, first := [], flast := [], guarded := true }

/-- Disjunction type (assumes `apart t1 t2`). -/
def tDisj (t1 t2 : Tp Tok) : Tp Tok :=
  { nullable := t1.nullable || t2.nullable
    first    := TokSet.union t1.first t2.first
    flast    := TokSet.union t1.flast t2.flast
    guarded  := t1.guarded && t2.guarded }

/-- Concatenation type (assumes `seqSeparable t1 t2`).
    Preserves `t1.guarded` when either side is empty; when non-empty and `t1` is nullable,
    requires `t2` to be guarded as well because `t1` may consume zero tokens before entering `t2`. -/
def tConcat (t1 t2 : Tp Tok) : Tp Tok :=
  if isEmptyType t1 || isEmptyType t2 then
    { tBot with guarded := t1.guarded }
  else
    { nullable := t1.nullable && t2.nullable
      first    := TokSet.union t1.first (if t1.nullable then t2.first else [])
      flast    := TokSet.union t2.flast (if t2.nullable then TokSet.union t2.first t1.flast else [])
      guarded  := t1.guarded && (!t1.nullable || t2.guarded) }

/-- Kleene star / `FoldL` type (assumes `separable t (tStar t)`). -/
def tStar (t : Tp Tok) : Tp Tok :=
  { nullable := true
    first    := t.first
    flast    := TokSet.union t.flast t.first
    guarded  := t.guarded }

end Tp
end Lasp
