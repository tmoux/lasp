import Lean

/-!
# Lasp.Action

Dual-mode semantic action algebra supporting:
1. Plain total Lean functions (`α → β`) for formal proofs and unstaged execution.
2. Staged actions (`SAct α β`) that simultaneously carry:
   - the kernel-typechecked Lean function `fn : α → β` (for differential testing
     and unstaged interpretation), and
   - an algebraic `ActExpr` AST whose leaves are fully-resolved Lean syntax terms
     (for compile-time dead-payload elimination, beta-reduction, and inlining).
-/

namespace Lasp

/-- Algebraic representation of staged semantic actions for optimization & codegen. -/
inductive ActExpr where
  | id
  | unit
  | const (src : String) (codTy : String := "")
  | comp (f g : ActExpr)
  | pair (f g : ActExpr)
  | fst
  | snd
  | app
  | inl
  | inr
  | casePair (f g : ActExpr)
  | raw (src : String) (usesArg : Bool := true) (domTy : String := "") (codTy : String := "")
  deriving Repr, BEq, Inhabited

namespace ActExpr

/-- True iff the semantic action may inspect its input argument.
    When `false`, the fused DFA skips slicing/parsing the token payload! -/
def usesArg : ActExpr → Bool
  | .id => true
  | .unit => false
  | .const _ _ => false
  | .comp f g => f.usesArg && g.usesArg
  | .pair f g => f.usesArg || g.usesArg
  | .fst => true
  | .snd => true
  | .app => true
  | .inl => true
  | .inr => true
  | .casePair _ _ => true
  | .raw _ u _ _ => u

/-- Smart composition that fuses identities, constants, and dead projections. -/
def mkComp (f g : ActExpr) : ActExpr :=
  match f, g with
  | .id, g => g
  | f, .id => f
  | .unit, _ => .unit
  | .const s ty, _ => .const s ty
  | .fst, .pair a _ => a
  | .snd, .pair _ b => b
  | f, g => .comp f g

/-- Render applying an `ActExpr` to a Lean source-level argument expression. -/
partial def applySrc (e : ActExpr) (arg : String) : String :=
  match e with
  | .id => arg
  | .unit => "()"
  | .const s ty =>
    if ty.isEmpty then s!"({s})" else s!"(({s}) : {ty})"
  | .comp f g =>
    applySrc f (applySrc g arg)
  | .pair f g => s!"({applySrc f arg}, {applySrc g arg})"
  | .fst => s!"({arg}).1"
  | .snd => s!"({arg}).2"
  | .app => s!"(({arg}).1 ({arg}).2)"
  | .inl => s!"Sum.inl ({arg})"
  | .inr => s!"Sum.inr ({arg})"
  | .casePair f g =>
    s!"(match ({arg}) with | (_lp_a, Sum.inl _lp_x) => {applySrc f "(_lp_a, _lp_x)"} | (_lp_a, Sum.inr _lp_y) => {applySrc g "(_lp_a, _lp_y)"})"
  | .raw s _ domTy codTy =>
    let fnSrc :=
      if !domTy.isEmpty && !codTy.isEmpty then s!"(({s}) : ({domTy}) → ({codTy}))"
      else s!"({s})"
    s!"({fnSrc} ({arg}))"

end ActExpr

/-- Typeclass abstracting over unstaged (`α → β`) and staged (`SAct α β`) actions. -/
class Action (arr : Type → Type → Type) where
  actId    : arr α α
  actUnit  : arr α Unit
  actConst : arr Unit β → arr α β
  actComp  : arr β γ → arr α β → arr α γ
  actPair  : arr α β → arr α γ → arr α (β × γ)
  actFst   : arr (α × β) α
  actSnd   : arr (α × β) β
  actInl   : arr α (α ⊕ β)
  actInr   : arr β (α ⊕ β)
  actCasePair : arr (α × β) δ → arr (α × γ) δ → arr (α × (β ⊕ γ)) δ
  actUsesArg : arr α β → Bool := fun _ => true

/-- Plain Lean functions form the canonical `Action` instance (used for formal proofs). -/
instance : Action (fun α β => α → β) where
  actId := id
  actUnit _ := ()
  actConst c _ := c ()
  actComp f g := f ∘ g
  actPair f g x := (f x, g x)
  actFst := Prod.fst
  actSnd := Prod.snd
  actInl := Sum.inl
  actInr := Sum.inr
  actCasePair f g := fun
    | (a, .inl x) => f (a, x)
    | (a, .inr y) => g (a, y)
  actUsesArg _ := true

/-- Staged semantic action carrying BOTH a kernel-typechecked function and a
    compile-time `ActExpr` for staged code generation. -/
structure SAct (α β : Type) where
  fn   : α → β
  expr : ActExpr

namespace SAct

def mkRaw (f : α → β) (src : String) (usesArg : Bool := true)
    (domTy : String := "") (codTy : String := "") : SAct α β :=
  ⟨f, .raw src usesArg domTy codTy⟩

def mkConst (v : β) (src : String) (codTy : String := "") : SAct Unit β :=
  ⟨fun _ => v, .const src codTy⟩

def mkConstAny (v : β) (src : String) (codTy : String := "") : SAct α β :=
  ⟨fun _ => v, .const src codTy⟩

end SAct

instance : Action SAct where
  actId := ⟨id, .id⟩
  actUnit := ⟨fun _ => (), .unit⟩
  actConst c := ⟨fun _ => c.fn (), ActExpr.mkComp c.expr .unit⟩
  actComp f g := ⟨f.fn ∘ g.fn, ActExpr.mkComp f.expr g.expr⟩
  actPair f g := ⟨fun x => (f.fn x, g.fn x), .pair f.expr g.expr⟩
  actFst := ⟨Prod.fst, .fst⟩
  actSnd := ⟨Prod.snd, .snd⟩
  actInl := ⟨Sum.inl, .inl⟩
  actInr := ⟨Sum.inr, .inr⟩
  actCasePair f g :=
    ⟨fun | (a, .inl x) => f.fn (a, x) | (a, .inr y) => g.fn (a, y),
     .casePair f.expr g.expr⟩
  actUsesArg a := a.expr.usesArg

-- ---------------------------------------------------------------------------
-- Ergonomic Staged Action Elaborators (`act%` and `const%`)
-- ---------------------------------------------------------------------------

section ActionElab
open Lean Elab Term Meta PrettyPrinter

/--
Pretty-print an elaborated `Lean.Expr` with fully-qualified global names
so it can be safely spliced into any downstream module importing the grammar.
-/
private def exprToFullyQualifiedSrc (e : Expr) : MetaM String := do
  withOptions (fun opts =>
    opts
      |>.setBool `pp.fullNames true
      |>.setBool `pp.funBinderTypes true
      |>.setBool `pp.explicit false
      |>.setBool `pp.universes false
      |>.setBool `pp.notation true) do
    let fmt ← PrettyPrinter.ppExpr e
    return fmt.pretty

/--
`act% e` builds a staged `SAct α β` from any Lean function `e : α → β`.
Lean typechecks `e` at the grammar definition site AND captures its
fully-qualified source representation for zero-overhead staged codegen.
-/
elab "act%" t:term:max : term <= expectedType => do
  -- Extract expected function type α → β if available
  let ty ← whnf expectedType
  let fnExpected? :=
    if ty.isAppOfArity ``SAct 2 then
      let α := ty.appFn!.appArg!
      let β := ty.appArg!
      some (mkForall `_ .default α β)
    else
      none
  let fnExpr ← elabTerm t fnExpected?
  synthesizeSyntheticMVarsNoPostponing
  let fnExpr ← instantiateMVars fnExpr
  let fnTy ← inferType fnExpr
  let fnTy ← whnf fnTy
  match fnTy with
  | .forallE _ α β _ =>
    if β.hasLooseBVars then
      throwError "act%: semantic action must have non-dependent function type α → β, got {fnTy}"
    let src ← exprToFullyQualifiedSrc fnExpr
    let domTy ← exprToFullyQualifiedSrc α
    let codTy ← exprToFullyQualifiedSrc β
    let usesArg := match fnExpr with
      | .lam _ _ body _ => body.hasLooseBVar 0
      | _ => true
    mkAppOptM ``SAct.mkRaw #[some α, some β, some fnExpr, some (toExpr src),
      some (toExpr usesArg), some (toExpr domTy), some (toExpr codTy)]
  | _ =>
    throwError "act%: expected a function of type α → β, got {fnTy}"

/--
`const% e` builds a constant staged `SAct Unit β` from any Lean value `e : β`.
Automatically marks `usesArg := false` so fused lexers elide payload slicing!
-/
elab "const%" t:term:max : term <= expectedType => do
  let ty ← whnf expectedType
  let valExpected? :=
    if ty.isAppOfArity ``SAct 2 then
      some ty.appArg!
    else
      none
  let valExpr ← elabTerm t valExpected?
  synthesizeSyntheticMVarsNoPostponing
  let valExpr ← instantiateMVars valExpr
  let β ← inferType valExpr
  let src ← exprToFullyQualifiedSrc valExpr
  let codTy ← exprToFullyQualifiedSrc β
  mkAppOptM ``SAct.mkConst #[some β, some valExpr, some (toExpr src), some (toExpr codTy)]

end ActionElab

end Lasp
