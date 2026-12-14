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
  | fixpointDiverged (maxIterations : Nat)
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
    | .fixpointDiverged n =>
      s!"typecheck fixed-point iteration exceeded fuel limit ({n})"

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

variable {Tok : Type} [DecidableEq Tok] [TokenName Tok]
variable {arr : Type → Type → Type} {Payload : Tok → Type}

private def showTokens (ts : TokSet Tok) : List String :=
  ts.map TokenName.tokenName

/-- Fixed-point loop fuel (generous bound: each iteration grows at least one bit of `nullable`/token set). -/
def defaultFixFuel : Nat := 256

/-- Terminating Kleene fixed-point driver for `fixRec` (structural recursion on `fuel`). -/
def runFixLoop
    {ctx recs : List Type} {α : Type}
    {Γ : CtxTp Tok ctx}
    {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
    (idx : Idx recs α)
    (step : (cur : CtxTp Tok recs) →
            Except TypeError (CheckedRec (HList.append (unmarkGuarded cur) Γ) binds)) :
    (fuel : Nat) → (cur : CtxTp Tok recs) →
    Except TypeError (CheckedNode Γ (.fixRec binds idx))
  | 0, _ => .error (.fixpointDiverged defaultFixFuel)
  | n + 1, cur => do
    let res ← step cur
    if hEq : ctxTpEq cur res.tps = true then
      if hGuard : allGuarded res.tps = true then
        let tp := CtxTp.lookup idx res.tps
        .ok ⟨.fixRec tp res.ann idx, .fixRec res.hAnn hEq hGuard⟩
      else
        let badIdx := (firstUnguarded 0 res.tps).getD 0
        .error (.unguardedFix badIdx)
    else
      runFixLoop idx step n res.tps

mutual
/--
Intrinsically verified typechecker for `Grammar`:
- Computes the exact algebraic type `(nullable, first, flast, guarded)`
- Enforces `apart`, `separable`, and guardedness of every `fixRec`
- Produces BOTH the `AnnGrammar` AND a kernel-checked `AnnChecked Γ g ann` proof!
-/
def checkNode {ctx : List Type} (Γ : CtxTp Tok ctx) :
    {α : Type} → (g : Grammar arr Tok Payload ctx α) →
    Except TypeError (CheckedNode Γ g)
  | _, .eps v =>
    .ok ⟨.eps Tp.tEps v, .eps⟩
  | _, .tok t =>
    .ok ⟨.tok (Tp.tTok t) t, .tok⟩
  | _, .bot =>
    .ok ⟨.bot Tp.tBot, .bot⟩
  | _, .map f g => do
    let r ← checkNode Γ g
    .ok ⟨.map r.ann.tp f r.ann, .map r.hAnn⟩
  | _, .seq g1 g2 => do
    let r1 ← checkNode Γ g1
    let r2 ← checkNode Γ g2
    if hSep : Tp.separable r1.ann.tp r2.ann.tp = true then
      let tp := Tp.tConcat r1.ann.tp r2.ann.tp
      .ok ⟨.seq tp r1.ann r2.ann, .seq r1.hAnn r2.hAnn hSep⟩
    else
      let overlap := showTokens (TokSet.inter r1.ann.tp.flast r2.ann.tp.first)
      .error (.notSeparable "sequence" overlap r1.ann.tp.nullable)
  | _, .alt g1 g2 => do
    let r1 ← checkNode Γ g1
    let r2 ← checkNode Γ g2
    if hApart : Tp.apart r1.ann.tp r2.ann.tp = true then
      let tp := Tp.tDisj r1.ann.tp r2.ann.tp
      .ok ⟨.alt tp r1.ann r2.ann, .alt r1.hAnn r2.hAnn hApart⟩
    else
      let overlap := showTokens (TokSet.inter r1.ann.tp.first r2.ann.tp.first)
      .error (.notApart "alternation" overlap (r1.ann.tp.nullable && r2.ann.tp.nullable))
  | _, .var i =>
    let tp := CtxTp.lookup i Γ
    .ok ⟨.var tp i, .var⟩
  | _, .letIn g body => do
    let rg ← checkNode Γ g
    let rb ← checkNode (.cons rg.ann.tp Γ) body
    .ok ⟨.letIn rb.ann.tp rg.ann rb.ann, .letIn rg.hAnn rb.hAnn⟩
  | _, .label lbl g => do
    let r ← checkNode Γ g
    .ok ⟨.label r.ann.tp lbl r.ann, .label r.hAnn⟩
  | _, .foldL step init body => do
    let rb ← checkNode Γ body
    let st := Tp.tStar rb.ann.tp
    if hSep : Tp.separable rb.ann.tp st = true then
      .ok ⟨.foldL st step init rb.ann, .foldL rb.hAnn hSep⟩
    else
      let overlap := showTokens (TokSet.inter rb.ann.tp.flast st.first)
      .error (.notSeparable "manyFoldL" overlap rb.ann.tp.nullable)
  | _, .foldL1 step seed body => do
    let rs ← checkNode Γ seed
    let rb ← checkNode Γ body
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
  | _, .fixRec (recs := recs) binds idx =>
    runFixLoop idx (fun cur => checkRec (HList.append (unmarkGuarded cur) Γ) binds)
      defaultFixFuel (initMinCtx recs)

def checkRec {fullCtx : List Type} (Γ : CtxTp Tok fullCtx) :
    {recs : List Type} → (binds : RecBinds arr Tok Payload fullCtx recs) →
    Except TypeError (CheckedRec Γ binds)
  | [], .nil =>
    .ok ⟨.nil, .nil, .nil⟩
  | _ :: _, .cons g rest => do
    let rg ← checkNode Γ g
    let rr ← checkRec Γ rest
    .ok ⟨.cons rg.ann.tp rr.tps, .cons rg.ann rr.ann, .cons rg.hAnn rr.hAnn⟩
end

/-- Typecheck a closed `Grammar []` into a verified `CheckedGrammar`. -/
def typecheck {α : Type} (g : Grammar arr Tok Payload [] α) :
    Except TypeError (CheckedGrammar arr Tok Payload α) := do
  let res ← checkNode .nil g
  .ok ⟨g, res.ann, res.hAnn⟩

end Typecheck
end Lasp
