import Lasp.Ctx
import Lasp.Grammar
import Lasp.Token
import Lasp.Types

/-!
# Lasp.Typecheck

Formal algebraic type system (`HasType` / `RecHasType`, Krishnaswami & Yallop
PLDI 2019 Fig. 3) and intrinsically verified executable typechecker
(`typecheck`) that returns BOTH a type-annotated AST (`AnnGrammar`) AND a
machine-checked proof `HasType Γ g tp`.
-/

namespace Lasp

/-- Static type error reported at compile time when a grammar falls outside the
    unambiguous, zero-backtracking linear-time class. -/
inductive TypeError where
  | notApart (context : String) (overlapFirst : List String) (bothNullable : Bool)
  | notSeparable (context : String) (overlap : List String) (leftNullable : Bool)
  | unguardedFix (bindingIndex : Nat)
  deriving BEq, DecidableEq, Repr

instance : ToString TypeError where
  toString
    | .notApart ctx overlap bothNull =>
      let nullMsg := if bothNull then " (both branches are nullable)" else ""
      let ovMsg := if overlap.isEmpty then "" else s!" (overlapping FIRST tokens: {overlap})"
      s!"grammar ambiguity in {ctx}: alternatives are not apart{ovMsg}{nullMsg}"
    | .notSeparable ctx overlap leftNull =>
      let nullMsg := if leftNull then " (left operand is nullable)" else ""
      let ovMsg := if overlap.isEmpty then "" else s!" (overlapping FLAST/FIRST tokens: {overlap})"
      s!"grammar ambiguity in {ctx}: operands are not separable{ovMsg}{nullMsg}"
    | .unguardedFix idx =>
      s!"unguarded recursion (left recursion or unguarded cycle) in fix binding #{idx}"

section TypingJudgment
variable {Tok : Type} [DecidableEq Tok]
variable {arr : Type → Type → Type} {Payload : Tok → Type}

/-- Mark every type in a context as unguarded (`guarded := false`) for recursion checking. -/
def unmarkGuarded : CtxTp Tok ctx → CtxTp Tok ctx
  | .nil => .nil
  | .cons t ts => .cons { t with guarded := false } (unmarkGuarded ts)

/-- True iff every type in a context is guarded (`guarded = true`). -/
def allGuarded : CtxTp Tok ctx → Bool
  | .nil => true
  | .cons t ts => t.guarded && allGuarded ts

/-- Pointwise set-based equality on two `CtxTp` contexts of identical shape. -/
def ctxTpEq : CtxTp Tok ctx → CtxTp Tok ctx → Bool
  | .nil, .nil => true
  | .cons t1 ts1, .cons t2 ts2 => Tp.tpEq t1 t2 && ctxTpEq ts1 ts2

/-- Create an all-`tMin` context for initializing fixed-point iteration. -/
def initMinCtx : (recs : List Type) → CtxTp Tok recs
  | [] => .nil
  | _ :: rs => .cons Tp.tMin (initMinCtx rs)

/-- Find the first unguarded binding index in a `CtxTp`, if any. -/
def firstUnguarded (idx : Nat := 0) : CtxTp Tok ctx → Option Nat
  | .nil => none
  | .cons t ts => if !t.guarded then some idx else firstUnguarded (idx + 1) ts

mutual
/--
Formal algebraic typing judgment `Γ ⊢ g : tp` (Krishnaswami & Yallop PLDI '19 Fig. 3).
Every accepted grammar carries an explicit derivation tree in `HasType`.
-/
inductive HasType :
    {ctx : List Type} → CtxTp Tok ctx →
    {α : Type} → Grammar arr Tok Payload ctx α → Tp Tok → Prop where
  | eps {Γ : CtxTp Tok ctx} {v : arr Unit α} :
      HasType Γ (.eps v) Tp.tEps
  | tok {Γ : CtxTp Tok ctx} {t : Tok} :
      HasType Γ (.tok t) (Tp.tTok t)
  | bot {Γ : CtxTp Tok ctx} :
      HasType Γ (.bot : Grammar arr Tok Payload ctx α) Tp.tBot
  | map {Γ : CtxTp Tok ctx} {f : arr α β} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok} :
      HasType Γ g tp →
      HasType Γ (.map f g) tp
  | seq {Γ : CtxTp Tok ctx}
      {g1 : Grammar arr Tok Payload ctx α} {g2 : Grammar arr Tok Payload ctx β}
      {tp1 tp2 : Tp Tok} :
      HasType Γ g1 tp1 →
      HasType Γ g2 tp2 →
      Tp.separable tp1 tp2 = true →
      HasType Γ (.seq g1 g2) (Tp.tConcat tp1 tp2)
  | alt {Γ : CtxTp Tok ctx}
      {g1 g2 : Grammar arr Tok Payload ctx α}
      {tp1 tp2 : Tp Tok} :
      HasType Γ g1 tp1 →
      HasType Γ g2 tp2 →
      Tp.apart tp1 tp2 = true →
      HasType Γ (.alt g1 g2) (Tp.tDisj tp1 tp2)
  | var {Γ : CtxTp Tok ctx} {i : Idx ctx α} :
      HasType Γ (.var i) (CtxTp.lookup i Γ)
  | letIn {Γ : CtxTp Tok ctx}
      {g : Grammar arr Tok Payload ctx α}
      {body : Grammar arr Tok Payload (α :: ctx) β}
      {tp1 tp2 : Tp Tok} :
      HasType Γ g tp1 →
      HasType (.cons tp1 Γ) body tp2 →
      HasType Γ (.letIn g body) tp2
  | label {Γ : CtxTp Tok ctx} {lbl : String}
      {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok} :
      HasType Γ g tp →
      HasType Γ (.label lbl g) tp
  | foldL {Γ : CtxTp Tok ctx}
      {step : arr (acc × α) acc} {init : arr Unit acc}
      {body : Grammar arr Tok Payload ctx α} {tp : Tp Tok} :
      HasType Γ body tp →
      Tp.separable tp (Tp.tStar tp) = true →
      HasType Γ (.foldL step init body) (Tp.tStar tp)
  | foldL1 {Γ : CtxTp Tok ctx}
      {step : arr (acc × α) acc}
      {seed : Grammar arr Tok Payload ctx acc}
      {body : Grammar arr Tok Payload ctx α}
      {tpS tpB : Tp Tok} :
      HasType Γ seed tpS →
      HasType Γ body tpB →
      Tp.separable tpB (Tp.tStar tpB) = true →
      Tp.separable tpS (Tp.tStar tpB) = true →
      HasType Γ (.foldL1 step seed body) (Tp.tConcat tpS (Tp.tStar tpB))
  | fixRec {Γ : CtxTp Tok ctx} {recs : List Type}
      {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
      {idx : Idx recs α} {tps tps' : CtxTp Tok recs} :
      RecHasType (HList.append (unmarkGuarded tps) Γ) binds tps' →
      ctxTpEq tps tps' = true →
      allGuarded tps' = true →
      HasType Γ (.fixRec binds idx) (CtxTp.lookup idx tps')

/-- Typing judgment for mutually recursive bindings `RecBinds`. -/
inductive RecHasType :
    {fullCtx : List Type} → CtxTp Tok fullCtx →
    {recs : List Type} → RecBinds arr Tok Payload fullCtx recs →
    CtxTp Tok recs → Prop where
  | nil {Γ : CtxTp Tok fullCtx} :
      RecHasType Γ .nil .nil
  | cons {Γ : CtxTp Tok fullCtx}
      {g : Grammar arr Tok Payload fullCtx α}
      {rest : RecBinds arr Tok Payload fullCtx rs}
      {tp : Tp Tok} {tps : CtxTp Tok rs} :
      HasType Γ g tp →
      RecHasType Γ rest tps →
      RecHasType Γ (.cons g rest) (.cons tp tps)
end

mutual
/-- Formal typing relation pairing a raw `Grammar` with its type-annotated `AnnGrammar`.
    Guarantees that `ann` has the exact same structure as `g`, that every subnode's cached `.tp`
    matches its computed algebraic type, and that all unambiguity/guardedness side conditions hold. -/
inductive AnnChecked :
    {ctx : List Type} → CtxTp Tok ctx →
    {α : Type} → Grammar arr Tok Payload ctx α →
    AnnGrammar arr Tok Payload ctx α → Prop where
  | eps {Γ : CtxTp Tok ctx} {v : arr Unit α} :
      AnnChecked Γ (.eps v) (.eps Tp.tEps v)
  | tok {Γ : CtxTp Tok ctx} {t : Tok} :
      AnnChecked Γ (.tok t) (.tok (Tp.tTok t) t)
  | bot {Γ : CtxTp Tok ctx} :
      AnnChecked Γ (.bot : Grammar arr Tok Payload ctx α) (.bot Tp.tBot)
  | map {Γ : CtxTp Tok ctx} {f : arr α β}
      {g : Grammar arr Tok Payload ctx α} {a : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ g a →
      AnnChecked Γ (.map f g) (.map a.tp f a)
  | seq {Γ : CtxTp Tok ctx}
      {g1 : Grammar arr Tok Payload ctx α} {a1 : AnnGrammar arr Tok Payload ctx α}
      {g2 : Grammar arr Tok Payload ctx β} {a2 : AnnGrammar arr Tok Payload ctx β} :
      AnnChecked Γ g1 a1 →
      AnnChecked Γ g2 a2 →
      Tp.separable a1.tp a2.tp = true →
      AnnChecked Γ (.seq g1 g2) (.seq (Tp.tConcat a1.tp a2.tp) a1 a2)
  | alt {Γ : CtxTp Tok ctx}
      {g1 g2 : Grammar arr Tok Payload ctx α}
      {a1 a2 : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ g1 a1 →
      AnnChecked Γ g2 a2 →
      Tp.apart a1.tp a2.tp = true →
      AnnChecked Γ (.alt g1 g2) (.alt (Tp.tDisj a1.tp a2.tp) a1 a2)
  | var {Γ : CtxTp Tok ctx} {i : Idx ctx α} :
      AnnChecked Γ (.var i) (.var (CtxTp.lookup i Γ) i)
  | letIn {Γ : CtxTp Tok ctx}
      {g : Grammar arr Tok Payload ctx α} {ag : AnnGrammar arr Tok Payload ctx α}
      {body : Grammar arr Tok Payload (α :: ctx) β} {ab : AnnGrammar arr Tok Payload (α :: ctx) β} :
      AnnChecked Γ g ag →
      AnnChecked (.cons ag.tp Γ) body ab →
      AnnChecked Γ (.letIn g body) (.letIn ab.tp ag ab)
  | label {Γ : CtxTp Tok ctx} {lbl : String}
      {g : Grammar arr Tok Payload ctx α} {a : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ g a →
      AnnChecked Γ (.label lbl g) (.label a.tp lbl a)
  | foldL {Γ : CtxTp Tok ctx}
      {step : arr (acc × α) acc} {init : arr Unit acc}
      {body : Grammar arr Tok Payload ctx α} {ab : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ body ab →
      Tp.separable ab.tp (Tp.tStar ab.tp) = true →
      AnnChecked Γ (.foldL step init body) (.foldL (Tp.tStar ab.tp) step init ab)
  | foldL1 {Γ : CtxTp Tok ctx}
      {step : arr (acc × α) acc}
      {seed : Grammar arr Tok Payload ctx acc} {as_ : AnnGrammar arr Tok Payload ctx acc}
      {body : Grammar arr Tok Payload ctx α} {ab : AnnGrammar arr Tok Payload ctx α} :
      AnnChecked Γ seed as_ →
      AnnChecked Γ body ab →
      Tp.separable ab.tp (Tp.tStar ab.tp) = true →
      Tp.separable as_.tp (Tp.tStar ab.tp) = true →
      AnnChecked Γ (.foldL1 step seed body) (.foldL1 (Tp.tConcat as_.tp (Tp.tStar ab.tp)) step as_ ab)
  | fixRec {Γ : CtxTp Tok ctx} {recs : List Type}
      {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
      {annBinds : AnnRecBinds arr Tok Payload (recs ++ ctx) recs}
      {idx : Idx recs α} {tps tps' : CtxTp Tok recs} :
      AnnRecChecked (HList.append (unmarkGuarded tps) Γ) binds annBinds tps' →
      ctxTpEq tps tps' = true →
      allGuarded tps' = true →
      AnnChecked Γ (.fixRec binds idx) (.fixRec (CtxTp.lookup idx tps') annBinds idx)

inductive AnnRecChecked :
    {fullCtx : List Type} → CtxTp Tok fullCtx →
    {recs : List Type} → RecBinds arr Tok Payload fullCtx recs →
    AnnRecBinds arr Tok Payload fullCtx recs →
    CtxTp Tok recs → Prop where
  | nil {Γ : CtxTp Tok fullCtx} :
      AnnRecChecked Γ .nil .nil .nil
  | cons {Γ : CtxTp Tok fullCtx}
      {g : Grammar arr Tok Payload fullCtx α}
      {a : AnnGrammar arr Tok Payload fullCtx α}
      {rest : RecBinds arr Tok Payload fullCtx rs}
      {arest : AnnRecBinds arr Tok Payload fullCtx rs}
      {tps : CtxTp Tok rs} :
      AnnChecked Γ g a →
      AnnRecChecked Γ rest arest tps →
      AnnRecChecked Γ (.cons g rest) (.cons a arest) (.cons a.tp tps)
end

mutual
theorem annChecked_hasType :
    {ctx : List Type} → {Γ : CtxTp Tok ctx} →
    {α : Type} → {g : Grammar arr Tok Payload ctx α} →
    {a : AnnGrammar arr Tok Payload ctx α} →
    AnnChecked Γ g a → HasType Γ g a.tp
  | _, _, _, _, _, .eps => .eps
  | _, _, _, _, _, .tok => .tok
  | _, _, _, _, _, .bot => .bot
  | _, _, _, _, _, .map h => .map (annChecked_hasType h)
  | _, _, _, _, _, .seq h1 h2 hSep => .seq (annChecked_hasType h1) (annChecked_hasType h2) hSep
  | _, _, _, _, _, .alt h1 h2 hAp => .alt (annChecked_hasType h1) (annChecked_hasType h2) hAp
  | _, _, _, _, _, .var => .var
  | _, _, _, _, _, .letIn hg hb => .letIn (annChecked_hasType hg) (annChecked_hasType hb)
  | _, _, _, _, .label _ _ a, .label h => HasType.label (annChecked_hasType (a := a) h)
  | _, _, _, _, _, .foldL hb hSep => .foldL (annChecked_hasType hb) hSep
  | _, _, _, _, _, .foldL1 hs hb hSB hSS =>
      .foldL1 (annChecked_hasType hs) (annChecked_hasType hb) hSB hSS
  | _, _, _, _, _, .fixRec hRec hEq hG => .fixRec (annRecChecked_hasType hRec) hEq hG

theorem annRecChecked_hasType :
    {fullCtx : List Type} → {Γ : CtxTp Tok fullCtx} →
    {recs : List Type} → {binds : RecBinds arr Tok Payload fullCtx recs} →
    {annBinds : AnnRecBinds arr Tok Payload fullCtx recs} →
    {tps : CtxTp Tok recs} →
    AnnRecChecked Γ binds annBinds tps → RecHasType Γ binds tps
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons hG hRest => .cons (annChecked_hasType hG) (annRecChecked_hasType hRest)
end

/-- Result of intrinsically verified typechecking for a single grammar node. -/
structure CheckedNode {ctx : List Type} (Γ : CtxTp Tok ctx)
    {α : Type} (g : Grammar arr Tok Payload ctx α) : Type 1 where
  ann  : AnnGrammar arr Tok Payload ctx α
  hAnn : AnnChecked Γ g ann

def CheckedNode.tp {ctx : List Type} {Γ : CtxTp Tok ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} (r : CheckedNode Γ g) : Tp Tok :=
  r.ann.tp

theorem CheckedNode.hType {ctx : List Type} {Γ : CtxTp Tok ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} (r : CheckedNode Γ g) :
    HasType Γ g r.tp :=
  annChecked_hasType r.hAnn

/-- Result of intrinsically verified typechecking for `RecBinds`. -/
structure CheckedRec {fullCtx : List Type} (Γ : CtxTp Tok fullCtx)
    {recs : List Type} (binds : RecBinds arr Tok Payload fullCtx recs) : Type 1 where
  tps  : CtxTp Tok recs
  ann  : AnnRecBinds arr Tok Payload fullCtx recs
  hAnn : AnnRecChecked Γ binds ann tps

theorem CheckedRec.hType {fullCtx : List Type} {Γ : CtxTp Tok fullCtx}
    {recs : List Type} {binds : RecBinds arr Tok Payload fullCtx recs}
    (r : CheckedRec Γ binds) : RecHasType Γ binds r.tps :=
  annRecChecked_hasType r.hAnn

/-- Closed checked grammar carrying its annotated AST and formal `AnnChecked` proof
    (which entails `HasType .nil raw tp` and guarantees every subnode annotation is sound). -/
structure CheckedGrammar (arr : Type → Type → Type) (Tok : Type) [DecidableEq Tok]
    (Payload : Tok → Type) (α : Type) : Type 1 where
  raw  : Grammar arr Tok Payload [] α
  ann  : AnnGrammar arr Tok Payload [] α
  hAnn : AnnChecked .nil raw ann

def CheckedGrammar.tp {α : Type} (cg : CheckedGrammar arr Tok Payload α) : Tp Tok :=
  cg.ann.tp

theorem CheckedGrammar.hType {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    HasType .nil cg.raw cg.tp :=
  annChecked_hasType cg.hAnn

end TypingJudgment

namespace Typecheck

variable {Tok : Type} [DecidableEq Tok]
variable {arr : Type → Type → Type} {Payload : Tok → Type}

private def showTokens [TokenName Tok] (ts : TokSet Tok) : List String :=
  ts.map TokenName.tokenName

-- ---------------------------------------------------------------------------
-- Finite-Lattice Termination Infrastructure (Zero-Fuel Kleene Fixed Point)
-- ---------------------------------------------------------------------------

/-- Full 4-component lattice order on `Tp Tok` (used for Kleene fixed-point monotonicity). -/
structure TpLe4 (t1 t2 : Tp Tok) : Prop where
  null  : t1.nullable = true → t2.nullable = true
  first : ∀ x, x ∈ t1.first → x ∈ t2.first
  flast : ∀ x, x ∈ t1.flast → x ∈ t2.flast
  guard : t1.guarded = true → t2.guarded = true

/-- Pointwise lattice order on typing contexts `CtxTp`. -/
def CtxTpLe : {ctx : List Type} → CtxTp Tok ctx → CtxTp Tok ctx → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons t1 ts1, .cons t2 ts2 => TpLe4 t1 t2 ∧ CtxTpLe ts1 ts2

/-- Token-universe bound: all tokens in `t.first` and `t.flast` belong to `U`. -/
def TpBoundedBy (U : List Tok) (t : Tp Tok) : Prop :=
  (∀ x, x ∈ t.first → x ∈ U) ∧ (∀ x, x ∈ t.flast → x ∈ U)

/-- Pointwise token-universe bound on `CtxTp`. -/
def CtxBoundedBy (U : List Tok) : {ctx : List Type} → CtxTp Tok ctx → Prop
  | [], .nil => True
  | _ :: _, .cons t ts => TpBoundedBy U t ∧ CtxBoundedBy U ts

mutual
/-- Collect all tokens syntactically occurring in a `Grammar`. -/
def tokensOf : {ctx : List Type} → {α : Type} → Grammar arr Tok Payload ctx α → List Tok
  | _, _, .eps _ => []
  | _, _, .tok t => [t]
  | _, _, .bot => []
  | _, _, .map _ g => tokensOf g
  | _, _, .seq g1 g2 => tokensOf g1 ++ tokensOf g2
  | _, _, .alt g1 g2 => tokensOf g1 ++ tokensOf g2
  | _, _, .var _ => []
  | _, _, .letIn g body => tokensOf g ++ tokensOf body
  | _, _, .label _ g => tokensOf g
  | _, _, .foldL _ _ body => tokensOf body
  | _, _, .foldL1 _ seed body => tokensOf seed ++ tokensOf body
  | _, _, .fixRec binds _ => tokensOfRecBinds binds

def tokensOfRecBinds : {fullCtx recs : List Type} → RecBinds arr Tok Payload fullCtx recs → List Tok
  | _, [], .nil => []
  | _, _ :: _, .cons g rest => tokensOf g ++ tokensOfRecBinds rest
end

/-- Collect all tokens occurring in a typing context `CtxTp`. -/
def tokensOfCtx : {ctx : List Type} → CtxTp Tok ctx → List Tok
  | [], .nil => []
  | _ :: _, .cons t ts => t.first ++ t.flast ++ tokensOfCtx ts

-- TokSet membership helpers (local to `Typecheck` to keep import graph minimal)

private theorem mem_tokSet_insert_iff {a x : Tok} {s : TokSet Tok} :
    x ∈ TokSet.insert a s ↔ x = a ∨ x ∈ s := by
  unfold TokSet.insert
  split
  · rename_i hCont
    have hIn : a ∈ s := List.contains_iff_mem.mp hCont
    exact ⟨fun h => .inr h, fun | .inl rfl => hIn | .inr h => h⟩
  · simp [List.mem_cons]

private theorem mem_tokSet_union_iff {x : Tok} {s1 s2 : TokSet Tok} :
    x ∈ TokSet.union s1 s2 ↔ x ∈ s1 ∨ x ∈ s2 := by
  induction s1 with
  | nil => simp [TokSet.union]
  | cons a as ih =>
    change x ∈ TokSet.insert a (TokSet.union as s2) ↔ x ∈ a :: as ∨ x ∈ s2
    rw [mem_tokSet_insert_iff, ih, List.mem_cons, or_assoc]

-- Lattice order & bounding lemmas

omit [DecidableEq Tok] in
private theorem tpLe4_refl (t : Tp Tok) : TpLe4 t t :=
  ⟨id, fun _ h => h, fun _ h => h, id⟩

omit [DecidableEq Tok] in
private theorem tpLe4_trans {t1 t2 t3 : Tp Tok} (h12 : TpLe4 t1 t2) (h23 : TpLe4 t2 t3) :
    TpLe4 t1 t3 :=
  ⟨fun h => h23.null (h12.null h),
   fun x h => h23.first x (h12.first x h),
   fun x h => h23.flast x (h12.flast x h),
   fun h => h23.guard (h12.guard h)⟩

omit [DecidableEq Tok] in
private theorem tpLe4_tMin (t : Tp Tok) : TpLe4 Tp.tMin t :=
  ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩

omit [DecidableEq Tok] in
private theorem ctxTpLe_refl : {ctx : List Type} → (Γ : CtxTp Tok ctx) → CtxTpLe Γ Γ
  | [], .nil => trivial
  | _ :: _, .cons t ts => ⟨tpLe4_refl t, ctxTpLe_refl ts⟩

omit [DecidableEq Tok] in
private theorem ctxTpLe_trans :
    {ctx : List Type} → {Γ1 Γ2 Γ3 : CtxTp Tok ctx} →
    CtxTpLe Γ1 Γ2 → CtxTpLe Γ2 Γ3 → CtxTpLe Γ1 Γ3
  | [], .nil, .nil, .nil, _, _ => trivial
  | _ :: _, .cons _ _, .cons _ _, .cons _ _, h12, h23 => by
    rcases h12 with ⟨h1, r1⟩; rcases h23 with ⟨h2, r2⟩
    exact ⟨tpLe4_trans h1 h2, ctxTpLe_trans r1 r2⟩

omit [DecidableEq Tok] in
private theorem ctxTpLe_initMin :
    (recs : List Type) → (Γ : CtxTp Tok recs) → CtxTpLe (initMinCtx recs) Γ
  | [], .nil => trivial
  | _ :: rs, .cons t ts => ⟨tpLe4_tMin t, ctxTpLe_initMin rs ts⟩

omit [DecidableEq Tok] in
private theorem ctxTpLe_lookup :
    {ctx : List Type} → {Γ1 Γ2 : CtxTp Tok ctx} →
    CtxTpLe Γ1 Γ2 → {α : Type} → (i : Idx ctx α) →
    TpLe4 (CtxTp.lookup i Γ1) (CtxTp.lookup i Γ2)
  | _ :: _, .cons _ _, .cons _ _, h, _, .here => h.1
  | _ :: _, .cons _ _, .cons _ _, h, _, .there i' => ctxTpLe_lookup h.2 i'

omit [DecidableEq Tok] in
private theorem ctxTpLe_unmarkGuarded :
    {ctx : List Type} → {Γ1 Γ2 : CtxTp Tok ctx} →
    CtxTpLe Γ1 Γ2 → CtxTpLe (unmarkGuarded Γ1) (unmarkGuarded Γ2)
  | [], .nil, .nil, _ => trivial
  | _ :: _, .cons _ _, .cons _ _, h => by
    rcases h with ⟨h1, hr⟩
    exact ⟨⟨h1.null, h1.first, h1.flast, (fun hn => by cases hn)⟩, ctxTpLe_unmarkGuarded hr⟩

omit [DecidableEq Tok] in
private theorem ctxTpLe_append :
    {xs ys : List Type} → {a1 a2 : CtxTp Tok xs} → {b1 b2 : CtxTp Tok ys} →
    CtxTpLe a1 a2 → CtxTpLe b1 b2 → CtxTpLe (HList.append a1 b1) (HList.append a2 b2)
  | [], _, .nil, .nil, _, _, _, hb => hb
  | _ :: _, _, .cons _ _, .cons _ _, _, _, ha, hb => ⟨ha.1, ctxTpLe_append ha.2 hb⟩

private theorem tpLe4_of_tpEq {t1 t2 : Tp Tok} (h : Tp.tpEq t1 t2 = true) :
    TpLe4 t1 t2 ∧ TpLe4 t2 t1 := by
  unfold Tp.tpEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hNull, hFirst⟩, hFlast⟩, hGuard⟩
  unfold TokSet.setEq at hFirst hFlast
  simp only [Bool.and_eq_true, List.all_eq_true] at hFirst hFlast
  refine ⟨⟨fun hn => hNull ▸ hn,
           fun x hx => List.contains_iff_mem.mp (hFirst.1 x hx),
           fun x hx => List.contains_iff_mem.mp (hFlast.1 x hx),
           fun hg => hGuard ▸ hg⟩,
          ⟨fun hn => hNull.symm ▸ hn,
           fun x hx => List.contains_iff_mem.mp (hFirst.2 x hx),
           fun x hx => List.contains_iff_mem.mp (hFlast.2 x hx),
           fun hg => hGuard.symm ▸ hg⟩⟩

private theorem ctxTpLe_of_ctxTpEq :
    {ctx : List Type} → {Γ1 Γ2 : CtxTp Tok ctx} →
    ctxTpEq Γ1 Γ2 = true → CtxTpLe Γ1 Γ2 ∧ CtxTpLe Γ2 Γ1
  | [], .nil, .nil, _ => ⟨trivial, trivial⟩
  | _ :: _, .cons _ _, .cons _ _, h => by
    simp only [ctxTpEq, Bool.and_eq_true] at h
    have ⟨h1, h2⟩ := tpLe4_of_tpEq h.1
    have ⟨r1, r2⟩ := ctxTpLe_of_ctxTpEq h.2
    exact ⟨⟨h1, r1⟩, ⟨h2, r2⟩⟩

omit [DecidableEq Tok] in
private theorem isEmpty_of_tpLe4 {t1 t2 : Tp Tok} (hLe : TpLe4 t1 t2)
    (hE2 : Tp.isEmptyType t2 = true) : Tp.isEmptyType t1 = true := by
  unfold Tp.isEmptyType TokSet.isEmpty at hE2 ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hE2 ⊢
  rcases hE2 with ⟨⟨hN2, hF2⟩, hFl2⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases h : t1.nullable with
    | false => rfl
    | true => have := hLe.null h; rw [hN2] at this; cases this
  · cases hf : t1.first with
    | nil => rfl
    | cons x _ =>
      have hx := hLe.first x (by rw [hf]; exact List.Mem.head _)
      rw [hF2] at hx; cases hx
  · cases hf : t1.flast with
    | nil => rfl
    | cons x _ =>
      have hx := hLe.flast x (by rw [hf]; exact List.Mem.head _)
      rw [hFl2] at hx; cases hx

private theorem tpLe4_tConcat {a1 a2 b1 b2 : Tp Tok} (ha : TpLe4 a1 a2) (hb : TpLe4 b1 b2) :
    TpLe4 (Tp.tConcat a1 b1) (Tp.tConcat a2 b2) := by
  unfold Tp.tConcat
  cases hEa1 : Tp.isEmptyType a1 with
  | true =>
    simp only [Bool.true_or, ↓reduceIte]
    split
    · exact ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ha.guard⟩
    · exact ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ha.guard⟩
  | false =>
    cases hEb1 : Tp.isEmptyType b1 with
    | true =>
      simp only [Bool.or_true, ↓reduceIte]
      split
      · exact ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ha.guard⟩
      · exact ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ha.guard⟩
    | false =>
      have hEa2 : Tp.isEmptyType a2 = false := by
        cases h : Tp.isEmptyType a2 with
        | false => rfl
        | true => rw [isEmpty_of_tpLe4 ha h] at hEa1; cases hEa1
      have hEb2 : Tp.isEmptyType b2 = false := by
        cases h : Tp.isEmptyType b2 with
        | false => rfl
        | true => rw [isEmpty_of_tpLe4 hb h] at hEb1; cases hEb1
      simp only [hEa2, hEb2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ha.guard⟩
      · intro hn
        simp only [Bool.and_eq_true] at hn ⊢
        exact ⟨ha.null hn.1, hb.null hn.2⟩
      · intro x hx
        dsimp only at hx ⊢
        cases hNa1 : a1.nullable with
        | false =>
          rw [hNa1] at hx
          change x ∈ TokSet.union a1.first [] at hx
          rw [mem_tokSet_union_iff] at hx
          have hx1 : x ∈ a1.first := hx.elim id (fun h => by cases h)
          rw [mem_tokSet_union_iff]
          exact .inl (ha.first x hx1)
        | true =>
          have hNa2 := ha.null hNa1
          rw [hNa1] at hx; rw [hNa2]
          change x ∈ TokSet.union a1.first b1.first at hx
          change x ∈ TokSet.union a2.first b2.first
          rw [mem_tokSet_union_iff] at hx ⊢
          exact hx.imp (ha.first x) (hb.first x)
      · intro x hx
        dsimp only at hx ⊢
        cases hNb1 : b1.nullable with
        | false =>
          rw [hNb1] at hx
          change x ∈ TokSet.union b1.flast [] at hx
          rw [mem_tokSet_union_iff] at hx
          have hx1 : x ∈ b1.flast := hx.elim id (fun h => by cases h)
          rw [mem_tokSet_union_iff]
          exact .inl (hb.flast x hx1)
        | true =>
          have hNb2 := hb.null hNb1
          rw [hNb1] at hx; rw [hNb2]
          change x ∈ TokSet.union b1.flast (TokSet.union b1.first a1.flast) at hx
          change x ∈ TokSet.union b2.flast (TokSet.union b2.first a2.flast)
          rw [mem_tokSet_union_iff, mem_tokSet_union_iff] at hx ⊢
          rcases hx with h1 | h2 | h3
          · exact .inl (hb.flast x h1)
          · exact .inr (.inl (hb.first x h2))
          · exact .inr (.inr (ha.flast x h3))

private theorem tpLe4_tDisj {a1 a2 b1 b2 : Tp Tok} (ha : TpLe4 a1 a2) (hb : TpLe4 b1 b2) :
    TpLe4 (Tp.tDisj a1 b1) (Tp.tDisj a2 b2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hn; simp only [Tp.tDisj, Bool.or_eq_true] at hn ⊢; exact hn.imp ha.null hb.null
  · intro x hx; simp only [Tp.tDisj, mem_tokSet_union_iff] at hx ⊢; exact hx.imp (ha.first x) (hb.first x)
  · intro x hx; simp only [Tp.tDisj, mem_tokSet_union_iff] at hx ⊢; exact hx.imp (ha.flast x) (hb.flast x)
  · intro hg; simp only [Tp.tDisj, Bool.and_eq_true] at hg ⊢; exact ⟨ha.guard hg.1, hb.guard hg.2⟩

private theorem tpLe4_tStar {t1 t2 : Tp Tok} (h : TpLe4 t1 t2) :
    TpLe4 (Tp.tStar t1) (Tp.tStar t2) := by
  refine ⟨fun _ => rfl, h.first, ?_, h.guard⟩
  intro x hx
  simp only [Tp.tStar, mem_tokSet_union_iff] at hx ⊢
  exact hx.imp (h.flast x) (h.first x)

-- Token-universe bounding lemmas

omit [DecidableEq Tok] in
private theorem tpBoundedBy_mono {U1 U2 : List Tok} {t : Tp Tok}
    (hSub : ∀ x, x ∈ U1 → x ∈ U2) (hB : TpBoundedBy U1 t) : TpBoundedBy U2 t :=
  ⟨fun x hx => hSub x (hB.1 x hx), fun x hx => hSub x (hB.2 x hx)⟩

omit [DecidableEq Tok] in
private theorem ctxBoundedBy_mono {U1 U2 : List Tok}
    (hSub : ∀ x, x ∈ U1 → x ∈ U2) :
    {ctx : List Type} → {Γ : CtxTp Tok ctx} → CtxBoundedBy U1 Γ → CtxBoundedBy U2 Γ
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h => ⟨tpBoundedBy_mono hSub h.1, ctxBoundedBy_mono hSub h.2⟩

omit [DecidableEq Tok] in
private theorem ctxBoundedBy_initMin (U : List Tok) :
    (recs : List Type) → CtxBoundedBy U (initMinCtx recs)
  | [] => trivial
  | _ :: rs => ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, ctxBoundedBy_initMin U rs⟩

omit [DecidableEq Tok] in
private theorem ctxBoundedBy_lookup {U : List Tok} :
    {ctx : List Type} → {Γ : CtxTp Tok ctx} → CtxBoundedBy U Γ →
    {α : Type} → (i : Idx ctx α) → TpBoundedBy U (CtxTp.lookup i Γ)
  | _ :: _, .cons _ _, h, _, .here => h.1
  | _ :: _, .cons _ _, h, _, .there i' => ctxBoundedBy_lookup h.2 i'

omit [DecidableEq Tok] in
private theorem tokensOfCtx_mem_of_bounded {U : List Tok} :
    {ctx : List Type} → {Γ : CtxTp Tok ctx} → CtxBoundedBy U Γ →
    ∀ x, x ∈ tokensOfCtx Γ → x ∈ U
  | [], .nil, _, _, h => by cases h
  | _ :: _, .cons _ _, hB, x, h => by
    rcases hB with ⟨hT, hR⟩
    simp only [tokensOfCtx, List.mem_append] at h
    rcases h with (h1 | h2) | h3
    · exact hT.1 x h1
    · exact hT.2 x h2
    · exact tokensOfCtx_mem_of_bounded hR x h3

omit [DecidableEq Tok] in
private theorem tokensOfCtx_append :
    {xs ys : List Type} → (a : CtxTp Tok xs) → (b : CtxTp Tok ys) →
    tokensOfCtx (HList.append a b) = tokensOfCtx a ++ tokensOfCtx b
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons t ts, b => by
    simp [HList.append, tokensOfCtx, tokensOfCtx_append ts b, List.append_assoc]

omit [DecidableEq Tok] in
private theorem tokensOfCtx_unmarkGuarded :
    {ctx : List Type} → (Γ : CtxTp Tok ctx) →
    tokensOfCtx (unmarkGuarded Γ) = tokensOfCtx Γ
  | [], .nil => rfl
  | _ :: _, .cons _ ts => by simp [unmarkGuarded, tokensOfCtx, tokensOfCtx_unmarkGuarded ts]

omit [DecidableEq Tok] in
private theorem tpBoundedBy_lookup_ctx :
    {ctx : List Type} → (Γ : CtxTp Tok ctx) → {α : Type} → (i : Idx ctx α) →
    TpBoundedBy (tokensOfCtx Γ) (CtxTp.lookup i Γ)
  | _ :: _, .cons _ _, _, .here =>
    ⟨fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx),
     fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx)⟩
  | _ :: _, .cons _ ts, _, .there i' =>
    tpBoundedBy_mono (fun x hx => by simp [tokensOfCtx, hx]) (tpBoundedBy_lookup_ctx ts i')

private theorem tpBoundedBy_tConcat {U : List Tok} {t1 t2 : Tp Tok}
    (h1 : TpBoundedBy U t1) (h2 : TpBoundedBy U t2) :
    TpBoundedBy U (Tp.tConcat t1 t2) := by
  unfold Tp.tConcat
  split
  · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · refine ⟨?_, ?_⟩
    · intro x hx
      dsimp only at hx
      cases hN1 : t1.nullable with
      | false =>
        rw [hN1] at hx
        change x ∈ TokSet.union t1.first [] at hx
        rw [mem_tokSet_union_iff] at hx
        exact hx.elim (h1.1 x) (fun h => by cases h)
      | true =>
        rw [hN1] at hx
        change x ∈ TokSet.union t1.first t2.first at hx
        rw [mem_tokSet_union_iff] at hx
        exact hx.elim (h1.1 x) (h2.1 x)
    · intro x hx
      dsimp only at hx
      cases hN2 : t2.nullable with
      | false =>
        rw [hN2] at hx
        change x ∈ TokSet.union t2.flast [] at hx
        rw [mem_tokSet_union_iff] at hx
        exact hx.elim (h2.2 x) (fun h => by cases h)
      | true =>
        rw [hN2] at hx
        change x ∈ TokSet.union t2.flast (TokSet.union t2.first t1.flast) at hx
        rw [mem_tokSet_union_iff, mem_tokSet_union_iff] at hx
        rcases hx with ha | hb | hc
        · exact h2.2 x ha
        · exact h2.1 x hb
        · exact h1.2 x hc

private theorem tpBoundedBy_tDisj {U : List Tok} {t1 t2 : Tp Tok}
    (h1 : TpBoundedBy U t1) (h2 : TpBoundedBy U t2) :
    TpBoundedBy U (Tp.tDisj t1 t2) :=
  ⟨fun x hx => (mem_tokSet_union_iff.mp hx).elim (h1.1 x) (h2.1 x),
   fun x hx => (mem_tokSet_union_iff.mp hx).elim (h1.2 x) (h2.2 x)⟩

private theorem tpBoundedBy_tStar {U : List Tok} {t : Tp Tok} (h : TpBoundedBy U t) :
    TpBoundedBy U (Tp.tStar t) :=
  ⟨h.1, fun x hx => (mem_tokSet_union_iff.mp hx).elim (h.2 x) (h.1 x)⟩

-- Lattice rank termination measure

/-- Cardinality rank of `t` within token universe `U` (at most `2 + 2 * U.length`). -/
def tpRank (U : List Tok) (t : Tp Tok) : Nat :=
  (if t.nullable then 1 else 0) +
  (if t.guarded then 1 else 0) +
  (U.filter (fun x => TokSet.mem x t.first)).length +
  (U.filter (fun x => TokSet.mem x t.flast)).length

def maxTpRank (U : List Tok) : Nat := 2 + 2 * U.length

def ctxRank (U : List Tok) : {ctx : List Type} → CtxTp Tok ctx → Nat
  | [], .nil => 0
  | _ :: _, .cons t ts => tpRank U t + ctxRank U ts

def maxCtxRank (U : List Tok) (ctx : List Type) : Nat :=
  ctx.length * maxTpRank U

private theorem tpRank_le_max (U : List Tok) (t : Tp Tok) : tpRank U t ≤ maxTpRank U := by
  unfold tpRank maxTpRank
  have h1 : (U.filter (fun x => TokSet.mem x t.first)).length ≤ U.length := List.length_filter_le _ _
  have h2 : (U.filter (fun x => TokSet.mem x t.flast)).length ≤ U.length := List.length_filter_le _ _
  cases t.nullable <;> cases t.guarded <;> simp <;> omega

private theorem ctxRank_le_max (U : List Tok) :
    {ctx : List Type} → (Γ : CtxTp Tok ctx) → ctxRank U Γ ≤ maxCtxRank U ctx
  | [], .nil => Nat.zero_le _
  | _ :: rs, .cons t ts => by
    have h1 := tpRank_le_max U t
    have h2 := ctxRank_le_max U ts
    simp only [ctxRank, maxCtxRank, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

private theorem length_filter_le_of_imp {α : Type} (l : List α) (p1 p2 : α → Bool)
    (hImp : ∀ x ∈ l, p1 x = true → p2 x = true) :
    (l.filter p1).length ≤ (l.filter p2).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    have hRest := ih (fun x hx => hImp x (List.Mem.tail _ hx))
    cases h1 : p1 a with
    | false =>
      cases h2 : p2 a <;> simp [h1, h2] <;> omega
    | true =>
      have h2 := hImp a (List.Mem.head _) h1
      simp [h1, h2]
      omega

private theorem length_filter_lt_of_imp {α : Type} (l : List α) (p1 p2 : α → Bool)
    (hImp : ∀ x ∈ l, p1 x = true → p2 x = true)
    (hStrict : ∃ x ∈ l, p1 x = false ∧ p2 x = true) :
    (l.filter p1).length < (l.filter p2).length := by
  induction l with
  | nil => rcases hStrict with ⟨_, h, _⟩; cases h
  | cons a as ih =>
    rcases hStrict with ⟨x, hx, hp1, hp2⟩
    cases hx with
    | head =>
      have hRest := length_filter_le_of_imp as p1 p2 (fun y hy => hImp y (List.Mem.tail _ hy))
      simp [hp1, hp2]
      omega
    | tail _ hIn =>
      have hRest := ih (fun y hy => hImp y (List.Mem.tail _ hy)) ⟨x, hIn, hp1, hp2⟩
      cases h1 : p1 a with
      | false =>
        cases h2 : p2 a <;> simp [h1, h2] <;> omega
      | true =>
        have h2 := hImp a (List.Mem.head _) h1
        simp [h1, h2]
        omega

private theorem tpRank_le_of_le (U : List Tok) {t1 t2 : Tp Tok} (hLe : TpLe4 t1 t2) :
    tpRank U t1 ≤ tpRank U t2 := by
  unfold tpRank
  have hF := length_filter_le_of_imp U (fun x => TokSet.mem x t1.first) (fun x => TokSet.mem x t2.first)
    (fun x _ hx => List.contains_iff_mem.mpr (hLe.first x (List.contains_iff_mem.mp hx)))
  have hFl := length_filter_le_of_imp U (fun x => TokSet.mem x t1.flast) (fun x => TokSet.mem x t2.flast)
    (fun x _ hx => List.contains_iff_mem.mpr (hLe.flast x (List.contains_iff_mem.mp hx)))
  have hN : (if t1.nullable then 1 else 0) ≤ (if t2.nullable then 1 else 0) := by
    cases hn : t1.nullable with
    | false => simp
    | true => simp [hLe.null hn]
  have hG : (if t1.guarded then 1 else 0) ≤ (if t2.guarded then 1 else 0) := by
    cases hg : t1.guarded with
    | false => simp
    | true => simp [hLe.guard hg]
  omega

private theorem exists_witness_of_setEq_false {s1 s2 : TokSet Tok}
    (hSub : ∀ x, x ∈ s1 → x ∈ s2) (hNe : TokSet.setEq s1 s2 = false) :
    ∃ x ∈ s2, TokSet.mem x s1 = false := by
  unfold TokSet.setEq at hNe
  have hAll1 : s1.all (fun x => TokSet.mem x s2) = true :=
    List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr (hSub x hx))
  change (s1.all (fun x => TokSet.mem x s2) && s2.all (fun x => TokSet.mem x s1)) = false at hNe
  rw [hAll1, Bool.true_and] at hNe
  have hEx := List.all_eq_false.mp hNe
  rcases hEx with ⟨x, hx, hFalse⟩
  exact ⟨x, hx, by cases hm : TokSet.mem x s1 with | false => rfl | true => exact absurd hm hFalse⟩

private theorem tpRank_lt_of_le_ne (U : List Tok) {t1 t2 : Tp Tok}
    (hLe : TpLe4 t1 t2) (hBnd : TpBoundedBy U t2) (hNe : Tp.tpEq t1 t2 = false) :
    tpRank U t1 < tpRank U t2 := by
  unfold tpRank
  have hF := length_filter_le_of_imp U (fun x => TokSet.mem x t1.first) (fun x => TokSet.mem x t2.first)
    (fun x _ hx => List.contains_iff_mem.mpr (hLe.first x (List.contains_iff_mem.mp hx)))
  have hFl := length_filter_le_of_imp U (fun x => TokSet.mem x t1.flast) (fun x => TokSet.mem x t2.flast)
    (fun x _ hx => List.contains_iff_mem.mpr (hLe.flast x (List.contains_iff_mem.mp hx)))
  have hN : (if t1.nullable then 1 else 0) ≤ (if t2.nullable then 1 else 0) := by
    cases hn : t1.nullable with | false => simp | true => simp [hLe.null hn]
  have hG : (if t1.guarded then 1 else 0) ≤ (if t2.guarded then 1 else 0) := by
    cases hg : t1.guarded with | false => simp | true => simp [hLe.guard hg]
  unfold Tp.tpEq at hNe
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hNe
  rcases hNe with ((hNullNe | hFirstNe) | hFlastNe) | hGuardNe
  · cases hn1 : t1.nullable <;> cases hn2 : t2.nullable
    · exact absurd (hn1.trans hn2.symm) hNullNe
    · simp; omega
    · have := hLe.null hn1; rw [hn2] at this; cases this
    · exact absurd (hn1.trans hn2.symm) hNullNe
  · rcases exists_witness_of_setEq_false hLe.first hFirstNe with ⟨x, hx2, hx1⟩
    have hFLt := length_filter_lt_of_imp U (fun y => TokSet.mem y t1.first) (fun y => TokSet.mem y t2.first)
      (fun y _ hy => List.contains_iff_mem.mpr (hLe.first y (List.contains_iff_mem.mp hy)))
      ⟨x, hBnd.1 x hx2, hx1, List.contains_iff_mem.mpr hx2⟩
    omega
  · rcases exists_witness_of_setEq_false hLe.flast hFlastNe with ⟨x, hx2, hx1⟩
    have hFlLt := length_filter_lt_of_imp U (fun y => TokSet.mem y t1.flast) (fun y => TokSet.mem y t2.flast)
      (fun y _ hy => List.contains_iff_mem.mpr (hLe.flast y (List.contains_iff_mem.mp hy)))
      ⟨x, hBnd.2 x hx2, hx1, List.contains_iff_mem.mpr hx2⟩
    omega
  · cases hg1 : t1.guarded <;> cases hg2 : t2.guarded
    · exact absurd (hg1.trans hg2.symm) hGuardNe
    · simp; omega
    · have := hLe.guard hg1; rw [hg2] at this; cases this
    · exact absurd (hg1.trans hg2.symm) hGuardNe

private theorem ctxRank_le_of_le (U : List Tok) :
    {ctx : List Type} → {Γ1 Γ2 : CtxTp Tok ctx} → CtxTpLe Γ1 Γ2 →
    ctxRank U Γ1 ≤ ctxRank U Γ2
  | [], .nil, .nil, _ => Nat.le_refl 0
  | _ :: _, .cons _ _, .cons _ _, h =>
    Nat.add_le_add (tpRank_le_of_le U h.1) (ctxRank_le_of_le U h.2)

private theorem ctxRank_lt_of_le_ne (U : List Tok) :
    {ctx : List Type} → {Γ1 Γ2 : CtxTp Tok ctx} →
    CtxTpLe Γ1 Γ2 → CtxBoundedBy U Γ2 → ctxTpEq Γ1 Γ2 = false →
    ctxRank U Γ1 < ctxRank U Γ2
  | [], .nil, .nil, _, _, hNe => by cases hNe
  | _ :: _, .cons _ _, .cons _ _, hL, hB, hNe => by
    rcases hL with ⟨hLe, hRLe⟩
    rcases hB with ⟨hBnd, hRBnd⟩
    simp only [ctxTpEq, Bool.and_eq_false_iff] at hNe
    rcases hNe with hHead | hTail
    · have h1 := tpRank_lt_of_le_ne U hLe hBnd hHead
      have h2 := ctxRank_le_of_le U hRLe
      simp only [ctxRank]; omega
    · have h1 := tpRank_le_of_le U hLe
      have h2 := ctxRank_lt_of_le_ne U hRLe hRBnd hTail
      simp only [ctxRank]; omega

-- ---------------------------------------------------------------------------
-- Intrinsically Monotone & Bounded Checker Functions (`CheckedFn`/`CheckedRecFn`)
-- ---------------------------------------------------------------------------

/-- Grammar checker bundled with erased `Prop` proofs of token-universe boundedness
    and monotonicity in `Γ`, enabling zero-fuel well-founded Kleene iteration. -/
structure CheckedFn {ctx : List Type} {α : Type}
    (g : Grammar arr Tok Payload ctx α) : Type 1 where
  run     : (Γ : CtxTp Tok ctx) → Except TypeError (CheckedNode Γ g)
  bounded : ∀ Γ res, run Γ = .ok res →
            TpBoundedBy (tokensOfCtx Γ ++ tokensOf g) res.ann.tp
  mono    : ∀ Γ1 Γ2 r1 r2, CtxTpLe Γ1 Γ2 →
            run Γ1 = .ok r1 → run Γ2 = .ok r2 → TpLe4 r1.ann.tp r2.ann.tp

/-- Mutual-binding checker bundled with erased `Prop` proofs of boundedness & monotonicity. -/
structure CheckedRecFn {fullCtx recs : List Type}
    (binds : RecBinds arr Tok Payload fullCtx recs) : Type 1 where
  run     : (Γ : CtxTp Tok fullCtx) → Except TypeError (CheckedRec Γ binds)
  bounded : ∀ Γ res, run Γ = .ok res →
            CtxBoundedBy (tokensOfCtx Γ ++ tokensOfRecBinds binds) res.tps
  mono    : ∀ Γ1 Γ2 r1 r2, CtxTpLe Γ1 Γ2 →
            run Γ1 = .ok r1 → run Γ2 = .ok r2 → CtxTpLe r1.tps r2.tps

/-- Well-founded Kleene fixed-point driver for `fixRec` (zero fuel, terminating by
    strict decrease of `maxCtxRank U recs - ctxRank U cur`). -/
def runFixLoop
    {ctx recs : List Type} {α : Type}
    (idx : Idx recs α)
    {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
    (recFn : CheckedRecFn binds)
    (Γ : CtxTp Tok ctx)
    (cur : CtxTp Tok recs)
    (hBnd : CtxBoundedBy (tokensOfCtx Γ ++ tokensOfRecBinds binds) cur)
    (hStep : ∀ res, recFn.run (HList.append (unmarkGuarded cur) Γ) = .ok res → CtxTpLe cur res.tps) :
    Except TypeError (CheckedNode Γ (.fixRec binds idx)) :=
  match hRes : recFn.run (HList.append (unmarkGuarded cur) Γ) with
  | .error e => .error e
  | .ok res =>
    if hEq : ctxTpEq cur res.tps = true then
      if hGuard : allGuarded res.tps = true then
        let tp := CtxTp.lookup idx res.tps
        .ok ⟨.fixRec tp res.ann idx, .fixRec res.hAnn hEq hGuard⟩
      else
        let badIdx := (firstUnguarded 0 res.tps).getD 0
        .error (.unguardedFix badIdx)
    else
      have hAsc : CtxTpLe cur res.tps := hStep res hRes
      have hBndNext : CtxBoundedBy (tokensOfCtx Γ ++ tokensOfRecBinds binds) res.tps :=
        ctxBoundedBy_mono (fun x hx => by
          rw [tokensOfCtx_append, tokensOfCtx_unmarkGuarded, List.mem_append, List.mem_append] at hx
          rcases hx with (hC | hG) | hB
          · exact tokensOfCtx_mem_of_bounded hBnd x hC
          · exact List.mem_append_left _ hG
          · exact List.mem_append_right _ hB)
          (recFn.bounded _ res hRes)
      have hStepNext : ∀ res2, recFn.run (HList.append (unmarkGuarded res.tps) Γ) = .ok res2 →
          CtxTpLe res.tps res2.tps := fun res2 hRes2 =>
        recFn.mono _ _ res res2
          (ctxTpLe_append (ctxTpLe_unmarkGuarded hAsc) (ctxTpLe_refl Γ)) hRes hRes2
      runFixLoop idx recFn Γ res.tps hBndNext hStepNext
termination_by maxCtxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) recs -
               ctxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) cur
decreasing_by
  have hNe : ctxTpEq cur res.tps = false := by
    cases h : ctxTpEq cur res.tps with | false => rfl | true => exact absurd h hEq
  have hLt := ctxRank_lt_of_le_ne (tokensOfCtx Γ ++ tokensOfRecBinds binds) hAsc hBndNext hNe
  have hMax := ctxRank_le_max (tokensOfCtx Γ ++ tokensOfRecBinds binds) res.tps
  omega

private theorem runFixLoop_bounded
    {ctx recs : List Type} {α : Type}
    (idx : Idx recs α)
    {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
    (recFn : CheckedRecFn binds)
    (Γ : CtxTp Tok ctx)
    (cur : CtxTp Tok recs)
    (hBnd : CtxBoundedBy (tokensOfCtx Γ ++ tokensOfRecBinds binds) cur)
    (hStep : ∀ res, recFn.run (HList.append (unmarkGuarded cur) Γ) = .ok res → CtxTpLe cur res.tps)
    (out : CheckedNode Γ (.fixRec binds idx))
    (hOk : runFixLoop idx recFn Γ cur hBnd hStep = .ok out) :
    TpBoundedBy (tokensOfCtx Γ ++ tokensOfRecBinds binds) out.ann.tp := by
  unfold runFixLoop at hOk
  split at hOk
  · cases hOk
  · rename_i res hRes
    have hAsc : CtxTpLe cur res.tps := hStep res hRes
    have hBndNext : CtxBoundedBy (tokensOfCtx Γ ++ tokensOfRecBinds binds) res.tps :=
      ctxBoundedBy_mono (fun x hx => by
        rw [tokensOfCtx_append, tokensOfCtx_unmarkGuarded, List.mem_append, List.mem_append] at hx
        rcases hx with (hC | hG) | hB
        · exact tokensOfCtx_mem_of_bounded hBnd x hC
        · exact List.mem_append_left _ hG
        · exact List.mem_append_right _ hB)
        (recFn.bounded _ res hRes)
    split at hOk
    · split at hOk
      · injection hOk with hOut; subst hOut
        exact ctxBoundedBy_lookup hBndNext idx
      · cases hOk
    · rename_i hNotEq
      have hStepNext : ∀ res2, recFn.run (HList.append (unmarkGuarded res.tps) Γ) = .ok res2 →
          CtxTpLe res.tps res2.tps := fun res2 hRes2 =>
        recFn.mono _ _ res res2
          (ctxTpLe_append (ctxTpLe_unmarkGuarded hAsc) (ctxTpLe_refl Γ)) hRes hRes2
      have hNe : ctxTpEq cur res.tps = false := by
        cases h : ctxTpEq cur res.tps with | false => rfl | true => exact absurd h hNotEq
      have hLt := ctxRank_lt_of_le_ne (tokensOfCtx Γ ++ tokensOfRecBinds binds) hAsc hBndNext hNe
      have hMax := ctxRank_le_max (tokensOfCtx Γ ++ tokensOfRecBinds binds) res.tps
      have hDec : maxCtxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) recs -
                    ctxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) res.tps <
                  maxCtxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) recs -
                    ctxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) cur := by omega
      exact runFixLoop_bounded idx recFn Γ res.tps hBndNext hStepNext out hOk
termination_by maxCtxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) recs -
               ctxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) cur
decreasing_by exact hDec

private theorem runFixLoop_is_fixpoint
    {ctx recs : List Type} {α : Type}
    (idx : Idx recs α)
    {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
    (recFn : CheckedRecFn binds)
    (Γ : CtxTp Tok ctx)
    (cur : CtxTp Tok recs)
    (hBnd : CtxBoundedBy (tokensOfCtx Γ ++ tokensOfRecBinds binds) cur)
    (hStep : ∀ res, recFn.run (HList.append (unmarkGuarded cur) Γ) = .ok res → CtxTpLe cur res.tps)
    (out : CheckedNode Γ (.fixRec binds idx))
    (hOk : runFixLoop idx recFn Γ cur hBnd hStep = .ok out) :
    ∃ (fp : CtxTp Tok recs) (res : CheckedRec (HList.append (unmarkGuarded fp) Γ) binds),
      recFn.run (HList.append (unmarkGuarded fp) Γ) = .ok res ∧
      ctxTpEq fp res.tps = true ∧
      out.ann.tp = CtxTp.lookup idx res.tps := by
  unfold runFixLoop at hOk
  split at hOk
  · cases hOk
  · rename_i res hRes
    have hAsc : CtxTpLe cur res.tps := hStep res hRes
    have hBndNext : CtxBoundedBy (tokensOfCtx Γ ++ tokensOfRecBinds binds) res.tps :=
      ctxBoundedBy_mono (fun x hx => by
        rw [tokensOfCtx_append, tokensOfCtx_unmarkGuarded, List.mem_append, List.mem_append] at hx
        rcases hx with (hC | hG) | hB
        · exact tokensOfCtx_mem_of_bounded hBnd x hC
        · exact List.mem_append_left _ hG
        · exact List.mem_append_right _ hB)
        (recFn.bounded _ res hRes)
    split at hOk
    · rename_i hEq
      split at hOk
      · injection hOk with hOut; subst hOut
        exact ⟨cur, res, hRes, hEq, rfl⟩
      · cases hOk
    · rename_i hNotEq
      have hStepNext : ∀ res2, recFn.run (HList.append (unmarkGuarded res.tps) Γ) = .ok res2 →
          CtxTpLe res.tps res2.tps := fun res2 hRes2 =>
        recFn.mono _ _ res res2
          (ctxTpLe_append (ctxTpLe_unmarkGuarded hAsc) (ctxTpLe_refl Γ)) hRes hRes2
      have hNe : ctxTpEq cur res.tps = false := by
        cases h : ctxTpEq cur res.tps with | false => rfl | true => exact absurd h hNotEq
      have hLt := ctxRank_lt_of_le_ne (tokensOfCtx Γ ++ tokensOfRecBinds binds) hAsc hBndNext hNe
      have hMax := ctxRank_le_max (tokensOfCtx Γ ++ tokensOfRecBinds binds) res.tps
      have hDec : maxCtxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) recs -
                    ctxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) res.tps <
                  maxCtxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) recs -
                    ctxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) cur := by omega
      exact runFixLoop_is_fixpoint idx recFn Γ res.tps hBndNext hStepNext out hOk
termination_by maxCtxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) recs -
               ctxRank (tokensOfCtx Γ ++ tokensOfRecBinds binds) cur
decreasing_by exact hDec

/-- Knaster–Tarski least-fixed-point property: `runFixLoop` stays below any pre-fixed point
    under any larger environment `Γ2 ≥ Γ1`. -/
private theorem runFixLoop_le_prefixed
    {ctx recs : List Type} {α : Type}
    (idx : Idx recs α)
    {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
    (recFn : CheckedRecFn binds)
    (Γ1 Γ2 : CtxTp Tok ctx) (hΓ : CtxTpLe Γ1 Γ2)
    (other : CtxTp Tok recs) (res2 : CheckedRec (HList.append (unmarkGuarded other) Γ2) binds)
    (hRes2 : recFn.run (HList.append (unmarkGuarded other) Γ2) = .ok res2)
    (hPre : CtxTpLe res2.tps other)
    (cur : CtxTp Tok recs)
    (hBnd : CtxBoundedBy (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) cur)
    (hStep : ∀ res, recFn.run (HList.append (unmarkGuarded cur) Γ1) = .ok res → CtxTpLe cur res.tps)
    (hCurLe : CtxTpLe cur other)
    (out : CheckedNode Γ1 (.fixRec binds idx))
    (hOk : runFixLoop idx recFn Γ1 cur hBnd hStep = .ok out) :
    TpLe4 out.ann.tp (CtxTp.lookup idx other) := by
  unfold runFixLoop at hOk
  split at hOk
  · cases hOk
  · rename_i res hRes
    have hAsc : CtxTpLe cur res.tps := hStep res hRes
    have hResLeOther : CtxTpLe res.tps other :=
      ctxTpLe_trans
        (recFn.mono _ _ res res2 (ctxTpLe_append (ctxTpLe_unmarkGuarded hCurLe) hΓ) hRes hRes2)
        hPre
    have hBndNext : CtxBoundedBy (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) res.tps :=
      ctxBoundedBy_mono (fun x hx => by
        rw [tokensOfCtx_append, tokensOfCtx_unmarkGuarded, List.mem_append, List.mem_append] at hx
        rcases hx with (hC | hG) | hB
        · exact tokensOfCtx_mem_of_bounded hBnd x hC
        · exact List.mem_append_left _ hG
        · exact List.mem_append_right _ hB)
        (recFn.bounded _ res hRes)
    split at hOk
    · split at hOk
      · injection hOk with hOut; subst hOut
        exact ctxTpLe_lookup hResLeOther idx
      · cases hOk
    · rename_i hNotEq
      have hStepNext : ∀ resNext, recFn.run (HList.append (unmarkGuarded res.tps) Γ1) = .ok resNext →
          CtxTpLe res.tps resNext.tps := fun resNext hResNext =>
        recFn.mono _ _ res resNext
          (ctxTpLe_append (ctxTpLe_unmarkGuarded hAsc) (ctxTpLe_refl Γ1)) hRes hResNext
      have hNe : ctxTpEq cur res.tps = false := by
        cases h : ctxTpEq cur res.tps with | false => rfl | true => exact absurd h hNotEq
      have hLt := ctxRank_lt_of_le_ne (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) hAsc hBndNext hNe
      have hMax := ctxRank_le_max (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) res.tps
      have hDec : maxCtxRank (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) recs -
                    ctxRank (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) res.tps <
                  maxCtxRank (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) recs -
                    ctxRank (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) cur := by omega
      exact runFixLoop_le_prefixed idx recFn Γ1 Γ2 hΓ other res2 hRes2 hPre
        res.tps hBndNext hStepNext hResLeOther out hOk
termination_by maxCtxRank (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) recs -
               ctxRank (tokensOfCtx Γ1 ++ tokensOfRecBinds binds) cur
decreasing_by exact hDec

mutual
/--
Intrinsically verified, monotone, token-bounded typechecker builder for `Grammar`.
Structural recursion on `g` / `binds`; `fixRec` uses zero-fuel well-founded `runFixLoop`.
-/
def checkNodeAux [TokenName Tok] : {ctx : List Type} → {α : Type} →
    (g : Grammar arr Tok Payload ctx α) → CheckedFn g
  | _, _, .eps v =>
    { run := fun _ => .ok ⟨.eps Tp.tEps v, .eps⟩
      bounded := fun _ _ h => by
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      mono := fun _ _ _ _ _ h1 h2 => by
        simp only [Except.ok.injEq] at h1 h2; subst h1 h2; exact tpLe4_refl _ }
  | _, _, .tok t =>
    { run := fun _ => .ok ⟨.tok (Tp.tTok t) t, .tok⟩
      bounded := fun _ _ h => by
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨fun x hx => by simp [tokensOf, List.mem_singleton.mp hx],
               (fun _ h => by cases h)⟩
      mono := fun _ _ _ _ _ h1 h2 => by
        simp only [Except.ok.injEq] at h1 h2; subst h1 h2; exact tpLe4_refl _ }
  | _, _, .bot =>
    { run := fun _ => .ok ⟨.bot Tp.tBot, .bot⟩
      bounded := fun _ _ h => by
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      mono := fun _ _ _ _ _ h1 h2 => by
        simp only [Except.ok.injEq] at h1 h2; subst h1 h2; exact tpLe4_refl _ }
  | _, _, .map f g =>
    let fg := checkNodeAux g
    { run := fun Γ => do
        let r ← fg.run Γ
        .ok ⟨.map r.ann.tp f r.ann, .map r.hAnn⟩
      bounded := fun Γ res h => by
        cases hr : fg.run Γ with
        | error _ => simp [hr, bind, Except.bind] at h
        | ok r =>
          simp only [hr, bind, Except.bind, Except.ok.injEq] at h; subst h
          exact fg.bounded Γ r hr
      mono := fun Γ1 Γ2 r1 r2 hΓ h1 h2 => by
        cases hr1 : fg.run Γ1 with
        | error _ => simp [hr1, bind, Except.bind] at h1
        | ok a1 =>
          simp only [hr1, bind, Except.bind, Except.ok.injEq] at h1; subst h1
          cases hr2 : fg.run Γ2 with
          | error _ => simp [hr2, bind, Except.bind] at h2
          | ok a2 =>
            simp only [hr2, bind, Except.bind, Except.ok.injEq] at h2; subst h2
            exact fg.mono Γ1 Γ2 a1 a2 hΓ hr1 hr2 }
  | _, _, .seq g1 g2 =>
    let f1 := checkNodeAux g1
    let f2 := checkNodeAux g2
    { run := fun Γ => do
        let r1 ← f1.run Γ
        let r2 ← f2.run Γ
        if hSep : Tp.separable r1.ann.tp r2.ann.tp = true then
          let tp := Tp.tConcat r1.ann.tp r2.ann.tp
          .ok ⟨.seq tp r1.ann r2.ann, .seq r1.hAnn r2.hAnn hSep⟩
        else
          let overlap := showTokens (TokSet.inter r1.ann.tp.flast r2.ann.tp.first)
          .error (.notSeparable "sequence" overlap r1.ann.tp.nullable)
      bounded := fun Γ res h => by
        cases h1 : f1.run Γ with
        | error _ => simp [h1, bind, Except.bind] at h
        | ok r1 =>
          simp only [h1, bind, Except.bind] at h
          cases h2 : f2.run Γ with
          | error _ => simp [h2] at h
          | ok r2 =>
            simp only [h2] at h
            split at h
            · injection h with hRes; subst hRes
              have hb1 := tpBoundedBy_mono (U2 := tokensOfCtx Γ ++ tokensOf (.seq g1 g2)) (fun x hx => by
                simp only [tokensOf, List.mem_append] at hx ⊢
                rcases hx with hx | hx; exact .inl hx; exact .inr (.inl hx)) (f1.bounded Γ r1 h1)
              have hb2 := tpBoundedBy_mono (U2 := tokensOfCtx Γ ++ tokensOf (.seq g1 g2)) (fun x hx => by
                simp only [tokensOf, List.mem_append] at hx ⊢
                rcases hx with hx | hx; exact .inl hx; exact .inr (.inr hx)) (f2.bounded Γ r2 h2)
              exact tpBoundedBy_tConcat hb1 hb2
            · cases h
      mono := fun Γ1 Γ2 res1 res2 hΓ h1 h2 => by
        cases ha1 : f1.run Γ1 with
        | error _ => simp [ha1, bind, Except.bind] at h1
        | ok r1a =>
          simp only [ha1, bind, Except.bind] at h1
          cases hb1 : f2.run Γ1 with
          | error _ => simp [hb1] at h1
          | ok r1b =>
            simp only [hb1] at h1
            split at h1
            · injection h1 with hOut1; subst hOut1
              cases ha2 : f1.run Γ2 with
              | error _ => simp [ha2, bind, Except.bind] at h2
              | ok r2a =>
                simp only [ha2, bind, Except.bind] at h2
                cases hb2 : f2.run Γ2 with
                | error _ => simp [hb2] at h2
                | ok r2b =>
                  simp only [hb2] at h2
                  split at h2
                  · injection h2 with hOut2; subst hOut2
                    exact tpLe4_tConcat (f1.mono Γ1 Γ2 r1a r2a hΓ ha1 ha2)
                                        (f2.mono Γ1 Γ2 r1b r2b hΓ hb1 hb2)
                  · cases h2
            · cases h1 }
  | _, _, .alt g1 g2 =>
    let f1 := checkNodeAux g1
    let f2 := checkNodeAux g2
    { run := fun Γ => do
        let r1 ← f1.run Γ
        let r2 ← f2.run Γ
        if hApart : Tp.apart r1.ann.tp r2.ann.tp = true then
          let tp := Tp.tDisj r1.ann.tp r2.ann.tp
          .ok ⟨.alt tp r1.ann r2.ann, .alt r1.hAnn r2.hAnn hApart⟩
        else
          let overlap := showTokens (TokSet.inter r1.ann.tp.first r2.ann.tp.first)
          .error (.notApart "alternation" overlap (r1.ann.tp.nullable && r2.ann.tp.nullable))
      bounded := fun Γ res h => by
        cases h1 : f1.run Γ with
        | error _ => simp [h1, bind, Except.bind] at h
        | ok r1 =>
          simp only [h1, bind, Except.bind] at h
          cases h2 : f2.run Γ with
          | error _ => simp [h2] at h
          | ok r2 =>
            simp only [h2] at h
            split at h
            · injection h with hRes; subst hRes
              have hb1 := tpBoundedBy_mono (U2 := tokensOfCtx Γ ++ tokensOf (.alt g1 g2)) (fun x hx => by
                simp only [tokensOf, List.mem_append] at hx ⊢
                rcases hx with hx | hx; exact .inl hx; exact .inr (.inl hx)) (f1.bounded Γ r1 h1)
              have hb2 := tpBoundedBy_mono (U2 := tokensOfCtx Γ ++ tokensOf (.alt g1 g2)) (fun x hx => by
                simp only [tokensOf, List.mem_append] at hx ⊢
                rcases hx with hx | hx; exact .inl hx; exact .inr (.inr hx)) (f2.bounded Γ r2 h2)
              exact tpBoundedBy_tDisj hb1 hb2
            · cases h
      mono := fun Γ1 Γ2 res1 res2 hΓ h1 h2 => by
        cases ha1 : f1.run Γ1 with
        | error _ => simp [ha1, bind, Except.bind] at h1
        | ok r1a =>
          simp only [ha1, bind, Except.bind] at h1
          cases hb1 : f2.run Γ1 with
          | error _ => simp [hb1] at h1
          | ok r1b =>
            simp only [hb1] at h1
            split at h1
            · injection h1 with hOut1; subst hOut1
              cases ha2 : f1.run Γ2 with
              | error _ => simp [ha2, bind, Except.bind] at h2
              | ok r2a =>
                simp only [ha2, bind, Except.bind] at h2
                cases hb2 : f2.run Γ2 with
                | error _ => simp [hb2] at h2
                | ok r2b =>
                  simp only [hb2] at h2
                  split at h2
                  · injection h2 with hOut2; subst hOut2
                    exact tpLe4_tDisj (f1.mono Γ1 Γ2 r1a r2a hΓ ha1 ha2)
                                      (f2.mono Γ1 Γ2 r1b r2b hΓ hb1 hb2)
                  · cases h2
            · cases h1 }
  | _, _, .var i =>
    { run := fun Γ =>
        let tp := CtxTp.lookup i Γ
        .ok ⟨.var tp i, .var⟩
      bounded := fun Γ _ h => by
        simp only [Except.ok.injEq] at h; subst h
        exact tpBoundedBy_mono (fun x hx => List.mem_append_left _ hx) (tpBoundedBy_lookup_ctx Γ i)
      mono := fun Γ1 Γ2 _ _ hΓ h1 h2 => by
        simp only [Except.ok.injEq] at h1 h2; subst h1 h2
        exact ctxTpLe_lookup hΓ i }
  | _, _, .letIn g body =>
    let fg := checkNodeAux g
    let fb := checkNodeAux body
    { run := fun Γ => do
        let rg ← fg.run Γ
        let rb ← fb.run (.cons rg.ann.tp Γ)
        .ok ⟨.letIn rb.ann.tp rg.ann rb.ann, .letIn rg.hAnn rb.hAnn⟩
      bounded := fun Γ res h => by
        cases hg : fg.run Γ with
        | error _ => simp [hg, bind, Except.bind] at h
        | ok rg =>
          simp only [hg, bind, Except.bind] at h
          cases hb : fb.run (.cons rg.ann.tp Γ) with
          | error _ => simp [hb] at h
          | ok rb =>
            simp only [hb, Except.ok.injEq] at h; subst h
            have hBg := fg.bounded Γ rg hg
            have hBb := fb.bounded (.cons rg.ann.tp Γ) rb hb
            exact tpBoundedBy_mono (fun x hx => by
              simp only [tokensOfCtx, tokensOf, List.mem_append] at hx ⊢
              rcases hx with ((h1 | h2) | hG) | hBody
              · exact (List.mem_append.mp (hBg.1 x h1)).imp id Or.inl
              · exact (List.mem_append.mp (hBg.2 x h2)).imp id Or.inl
              · exact .inl hG
              · exact .inr (.inr hBody)) hBb
      mono := fun Γ1 Γ2 res1 res2 hΓ h1 h2 => by
        cases hg1 : fg.run Γ1 with
        | error _ => simp [hg1, bind, Except.bind] at h1
        | ok rg1 =>
          simp only [hg1, bind, Except.bind] at h1
          cases hb1 : fb.run (.cons rg1.ann.tp Γ1) with
          | error _ => simp [hb1] at h1
          | ok rb1 =>
            simp only [hb1, Except.ok.injEq] at h1; subst h1
            cases hg2 : fg.run Γ2 with
            | error _ => simp [hg2, bind, Except.bind] at h2
            | ok rg2 =>
              simp only [hg2, bind, Except.bind] at h2
              cases hb2 : fb.run (.cons rg2.ann.tp Γ2) with
              | error _ => simp [hb2] at h2
              | ok rb2 =>
                simp only [hb2, Except.ok.injEq] at h2; subst h2
                have hGL := fg.mono Γ1 Γ2 rg1 rg2 hΓ hg1 hg2
                exact fb.mono (.cons rg1.ann.tp Γ1) (.cons rg2.ann.tp Γ2) rb1 rb2 ⟨hGL, hΓ⟩ hb1 hb2 }
  | _, _, .label lbl g =>
    let fg := checkNodeAux g
    { run := fun Γ => do
        let r ← fg.run Γ
        .ok ⟨.label r.ann.tp lbl r.ann, .label r.hAnn⟩
      bounded := fun Γ res h => by
        cases hr : fg.run Γ with
        | error _ => simp [hr, bind, Except.bind] at h
        | ok r =>
          simp only [hr, bind, Except.bind, Except.ok.injEq] at h; subst h
          exact fg.bounded Γ r hr
      mono := fun Γ1 Γ2 r1 r2 hΓ h1 h2 => by
        cases hr1 : fg.run Γ1 with
        | error _ => simp [hr1, bind, Except.bind] at h1
        | ok a1 =>
          simp only [hr1, bind, Except.bind, Except.ok.injEq] at h1; subst h1
          cases hr2 : fg.run Γ2 with
          | error _ => simp [hr2, bind, Except.bind] at h2
          | ok a2 =>
            simp only [hr2, bind, Except.bind, Except.ok.injEq] at h2; subst h2
            exact fg.mono Γ1 Γ2 a1 a2 hΓ hr1 hr2 }
  | _, _, .foldL step init body =>
    let fb := checkNodeAux body
    { run := fun Γ => do
        let rb ← fb.run Γ
        let st := Tp.tStar rb.ann.tp
        if hSep : Tp.separable rb.ann.tp st = true then
          .ok ⟨.foldL st step init rb.ann, .foldL rb.hAnn hSep⟩
        else
          let overlap := showTokens (TokSet.inter rb.ann.tp.flast st.first)
          .error (.notSeparable "manyFoldL" overlap rb.ann.tp.nullable)
      bounded := fun Γ res h => by
        cases hb : fb.run Γ with
        | error _ => simp [hb, bind, Except.bind] at h
        | ok rb =>
          simp only [hb, bind, Except.bind] at h
          split at h
          · injection h with hRes; subst hRes
            exact tpBoundedBy_tStar (fb.bounded Γ rb hb)
          · cases h
      mono := fun Γ1 Γ2 res1 res2 hΓ h1 h2 => by
        cases hb1 : fb.run Γ1 with
        | error _ => simp [hb1, bind, Except.bind] at h1
        | ok rb1 =>
          simp only [hb1, bind, Except.bind] at h1
          split at h1
          · injection h1 with hOut1; subst hOut1
            cases hb2 : fb.run Γ2 with
            | error _ => simp [hb2, bind, Except.bind] at h2
            | ok rb2 =>
              simp only [hb2, bind, Except.bind] at h2
              split at h2
              · injection h2 with hOut2; subst hOut2
                exact tpLe4_tStar (fb.mono Γ1 Γ2 rb1 rb2 hΓ hb1 hb2)
              · cases h2
          · cases h1 }
  | _, _, .foldL1 step seed body =>
    let fs := checkNodeAux seed
    let fb := checkNodeAux body
    { run := fun Γ => do
        let rs ← fs.run Γ
        let rb ← fb.run Γ
        let st := Tp.tStar rb.ann.tp
        if hSepB : Tp.separable rb.ann.tp st = true then
          if hSepS : Tp.separable rs.ann.tp st = true then
            let tp := Tp.tConcat rs.ann.tp st
            .ok ⟨.foldL1 tp step rs.ann rb.ann, .foldL1 rs.hAnn rb.hAnn hSepB hSepS⟩
          else
            let overlap := showTokens (TokSet.inter rs.ann.tp.flast st.first)
            .error (.notSeparable "foldL1 (seed · body*)" overlap rs.ann.tp.nullable)
        else
          let overlap := showTokens (TokSet.inter rb.ann.tp.flast st.first)
          .error (.notSeparable "foldL1 (body*)" overlap rb.ann.tp.nullable)
      bounded := fun Γ res h => by
        cases hs : fs.run Γ with
        | error _ => simp [hs, bind, Except.bind] at h
        | ok rs =>
          simp only [hs, bind, Except.bind] at h
          cases hb : fb.run Γ with
          | error _ => simp [hb] at h
          | ok rb =>
            simp only [hb] at h
            split at h
            · split at h
              · injection h with hRes; subst hRes
                have hBs := tpBoundedBy_mono (U2 := tokensOfCtx Γ ++ tokensOf (.foldL1 step seed body)) (fun x hx => by
                  simp only [tokensOf, List.mem_append] at hx ⊢
                  rcases hx with hx | hx; exact .inl hx; exact .inr (.inl hx)) (fs.bounded Γ rs hs)
                have hBb := tpBoundedBy_mono (U2 := tokensOfCtx Γ ++ tokensOf (.foldL1 step seed body)) (fun x hx => by
                  simp only [tokensOf, List.mem_append] at hx ⊢
                  rcases hx with hx | hx; exact .inl hx; exact .inr (.inr hx)) (fb.bounded Γ rb hb)
                exact tpBoundedBy_tConcat hBs (tpBoundedBy_tStar hBb)
              · cases h
            · cases h
      mono := fun Γ1 Γ2 res1 res2 hΓ h1 h2 => by
        cases hs1 : fs.run Γ1 with
        | error _ => simp [hs1, bind, Except.bind] at h1
        | ok rs1 =>
          simp only [hs1, bind, Except.bind] at h1
          cases hb1 : fb.run Γ1 with
          | error _ => simp [hb1] at h1
          | ok rb1 =>
            simp only [hb1] at h1
            split at h1
            · split at h1
              · injection h1 with hOut1; subst hOut1
                cases hs2 : fs.run Γ2 with
                | error _ => simp [hs2, bind, Except.bind] at h2
                | ok rs2 =>
                  simp only [hs2, bind, Except.bind] at h2
                  cases hb2 : fb.run Γ2 with
                  | error _ => simp [hb2] at h2
                  | ok rb2 =>
                    simp only [hb2] at h2
                    split at h2
                    · split at h2
                      · injection h2 with hOut2; subst hOut2
                        exact tpLe4_tConcat (fs.mono Γ1 Γ2 rs1 rs2 hΓ hs1 hs2)
                                            (tpLe4_tStar (fb.mono Γ1 Γ2 rb1 rb2 hΓ hb1 hb2))
                      · cases h2
                    · cases h2
              · cases h1
            · cases h1 }
  | _, _, .fixRec (recs := recs) binds idx =>
    let recFn := checkRecAux binds
    { run := fun Γ =>
        runFixLoop idx recFn Γ (initMinCtx recs)
          (ctxBoundedBy_initMin _ recs)
          (fun res _ => ctxTpLe_initMin recs res.tps)
      bounded := fun Γ res h =>
        runFixLoop_bounded idx recFn Γ (initMinCtx recs)
          (ctxBoundedBy_initMin _ recs)
          (fun res _ => ctxTpLe_initMin recs res.tps) res h
      mono := fun Γ1 Γ2 r1 r2 hΓ h1 h2 => by
        rcases runFixLoop_is_fixpoint idx recFn Γ2 (initMinCtx recs)
          (ctxBoundedBy_initMin _ recs)
          (fun res _ => ctxTpLe_initMin recs res.tps) r2 h2 with
          ⟨fp2, res2, hRes2, hEq2, hTp2⟩
        have ⟨hFpLeRes2, hRes2LeFp⟩ := ctxTpLe_of_ctxTpEq hEq2
        have hLeFp := runFixLoop_le_prefixed idx recFn Γ1 Γ2 hΓ fp2 res2 hRes2 hRes2LeFp
          (initMinCtx recs) (ctxBoundedBy_initMin _ recs)
          (fun res _ => ctxTpLe_initMin recs res.tps) (ctxTpLe_initMin recs fp2) r1 h1
        rw [hTp2]
        exact tpLe4_trans hLeFp (ctxTpLe_lookup hFpLeRes2 idx) }

def checkRecAux [TokenName Tok] : {fullCtx recs : List Type} →
    (binds : RecBinds arr Tok Payload fullCtx recs) → CheckedRecFn binds
  | _, [], .nil =>
    { run := fun _ => .ok ⟨.nil, .nil, .nil⟩
      bounded := fun _ _ h => by simp only [Except.ok.injEq] at h; subst h; trivial
      mono := fun _ _ _ _ _ h1 h2 => by simp only [Except.ok.injEq] at h1 h2; subst h1 h2; trivial }
  | _, _ :: _, .cons g rest =>
    let fg := checkNodeAux g
    let fr := checkRecAux rest
    { run := fun Γ => do
        let rg ← fg.run Γ
        let rr ← fr.run Γ
        .ok ⟨.cons rg.ann.tp rr.tps, .cons rg.ann rr.ann, .cons rg.hAnn rr.hAnn⟩
      bounded := fun Γ res h => by
        cases hg : fg.run Γ with
        | error _ => simp [hg, bind, Except.bind] at h
        | ok rg =>
          simp only [hg, bind, Except.bind] at h
          cases hr : fr.run Γ with
          | error _ => simp [hr] at h
          | ok rr =>
            simp only [hr, Except.ok.injEq] at h; subst h
            refine ⟨tpBoundedBy_mono (fun x hx => by
                      simp only [tokensOfRecBinds, List.mem_append] at hx ⊢
                      rcases hx with hx | hx; exact .inl hx; exact .inr (.inl hx))
                      (fg.bounded Γ rg hg),
                    ctxBoundedBy_mono (fun x hx => by
                      simp only [tokensOfRecBinds, List.mem_append] at hx ⊢
                      rcases hx with hx | hx; exact .inl hx; exact .inr (.inr hx))
                      (fr.bounded Γ rr hr)⟩
      mono := fun Γ1 Γ2 res1 res2 hΓ h1 h2 => by
        cases hg1 : fg.run Γ1 with
        | error _ => simp [hg1, bind, Except.bind] at h1
        | ok rg1 =>
          simp only [hg1, bind, Except.bind] at h1
          cases hr1 : fr.run Γ1 with
          | error _ => simp [hr1] at h1
          | ok rr1 =>
            simp only [hr1, Except.ok.injEq] at h1; subst h1
            cases hg2 : fg.run Γ2 with
            | error _ => simp [hg2, bind, Except.bind] at h2
            | ok rg2 =>
              simp only [hg2, bind, Except.bind] at h2
              cases hr2 : fr.run Γ2 with
              | error _ => simp [hr2] at h2
              | ok rr2 =>
                simp only [hr2, Except.ok.injEq] at h2; subst h2
                exact ⟨fg.mono Γ1 Γ2 rg1 rg2 hΓ hg1 hg2,
                       fr.mono Γ1 Γ2 rr1 rr2 hΓ hr1 hr2⟩ }
end

/--
Intrinsically verified, zero-fuel typechecker for `Grammar`:
- Computes the exact least fixed-point algebraic type `(nullable, first, flast, guarded)`
- Terminates by well-founded induction on the finite token-universe lattice rank
- Enforces `apart`, `separable`, and guardedness of every `fixRec`
- Produces BOTH the `AnnGrammar` AND a kernel-checked `AnnChecked Γ g ann` proof!
-/
def checkNode [TokenName Tok] {ctx : List Type} (Γ : CtxTp Tok ctx) {α : Type}
    (g : Grammar arr Tok Payload ctx α) : Except TypeError (CheckedNode Γ g) :=
  (checkNodeAux g).run Γ

def checkRec [TokenName Tok] {fullCtx : List Type} (Γ : CtxTp Tok fullCtx) {recs : List Type}
    (binds : RecBinds arr Tok Payload fullCtx recs) : Except TypeError (CheckedRec Γ binds) :=
  (checkRecAux binds).run Γ

/-- Typecheck a closed `Grammar []` into a verified `CheckedGrammar`. -/
def typecheck [TokenName Tok] {α : Type} (g : Grammar arr Tok Payload [] α) :
    Except TypeError (CheckedGrammar arr Tok Payload α) := do
  let res ← checkNode .nil g
  .ok ⟨g, res.ann, res.hAnn⟩

end Typecheck
end Lasp
