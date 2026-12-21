import Lasp.Action
import Lasp.Ctx
import Lasp.Grammar
import Lasp.Token

/-!
# Lasp.Hoas

Kripke Higher-Order Abstract Syntax (HOAS) parser combinators for `lasp`.
Wrapped in an opaque `structure Hoas` so `let`-bindings inside `fix` remain
universally polymorphic over context renamings (`Ren`) and `<|>` integrates
natively via Lean's `OrElse` typeclass with zero ambiguity.
-/

namespace Lasp

/-- Context-indexed HOAS grammar combinator (opaque structure preserves `let`-polymorphism). -/
structure Hoas (ctx : List Type) (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (α : Type) : Type 1 where
  run : ∀ {ctx' : List Type}, Ren ctx ctx' → Grammar arr Tok Payload ctx' α

/-- Closed HOAS grammar usable at any nesting depth. -/
abbrev ClosedGrammar (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (α : Type) :=
  ∀ {ctx : List Type}, Hoas ctx arr Tok Payload α

/-- Staged grammar using `SAct` actions (works with both compiled & unstaged paths). -/
abbrev StagedGrammar (Tok : Type) (Payload : Tok → Type) (α : Type) :=
  ClosedGrammar SAct Tok Payload α

/-- Plain enum-token staged grammar (every token carries `Unit` payload). -/
abbrev EnumGrammar (Tok : Type) (α : Type) :=
  ClosedGrammar SAct Tok (UnitPayload Tok) α

namespace Hoas

/-- Lower a closed HOAS grammar into a closed de Bruijn `Grammar []`. -/
def toGrammar (g : Hoas [] arr Tok Payload α) : Grammar arr Tok Payload [] α :=
  g.run Ren.id

/-- Lift a closed grammar into any context `ctx`. -/
def liftClosed (g : Hoas [] arr Tok Payload α) : Hoas ctx arr Tok Payload α :=
  ⟨fun _ => g.run (fun i => nomatch i)⟩

/-- Weaken a HOAS grammar from context `ctx` into `β :: ctx`. -/
def weaken {β : Type} (g : Hoas ctx arr Tok Payload α) : Hoas (β :: ctx) arr Tok Payload α :=
  ⟨fun r => g.run (Ren.comp r Ren.weaken)⟩

-- ---------------------------------------------------------------------------
-- Core Algebraic Primitives
-- ---------------------------------------------------------------------------

def eps (v : arr Unit α) : Hoas ctx arr Tok Payload α :=
  ⟨fun _ => .eps v⟩

def tok (t : Tok) : Hoas ctx arr Tok Payload (Payload t) :=
  ⟨fun _ => .tok t⟩

def enumTok (t : Tok) : Hoas ctx arr Tok (UnitPayload Tok) Unit :=
  ⟨fun _ => .tok t⟩

def bot : Hoas ctx arr Tok Payload α :=
  ⟨fun _ => .bot⟩

def map (f : arr α β) (g : Hoas ctx arr Tok Payload α) : Hoas ctx arr Tok Payload β :=
  ⟨fun r => .map f (g.run r)⟩

def seq (g1 : Hoas ctx arr Tok Payload α) (g2 : Hoas ctx arr Tok Payload β) :
    Hoas ctx arr Tok Payload (α × β) :=
  ⟨fun r => .seq (g1.run r) (g2.run r)⟩

def alt (g1 g2 : Hoas ctx arr Tok Payload α) : Hoas ctx arr Tok Payload α :=
  ⟨fun r => .alt (g1.run r) (g2.run r)⟩

instance : OrElse (Hoas ctx arr Tok Payload α) where
  orElse g1 g2 := alt g1 (g2 ())

def label (lbl : String) (g : Hoas ctx arr Tok Payload α) : Hoas ctx arr Tok Payload α :=
  ⟨fun r => .label lbl (g.run r)⟩

def share (g : Hoas ctx arr Tok Payload α)
    (body : Hoas (α :: ctx) arr Tok Payload α → Hoas (α :: ctx) arr Tok Payload β) :
    Hoas ctx arr Tok Payload β :=
  ⟨fun r =>
    let v : Hoas (α :: ctx) arr Tok Payload α := ⟨fun r' => .var (r' .here)⟩
    .letIn (g.run r) ((body v).run (Ren.lift r))⟩

/-- Single recursive nonterminal `fix fun p => ...`. -/
def fix (f : Hoas (α :: ctx) arr Tok Payload α → Hoas (α :: ctx) arr Tok Payload α) :
    Hoas ctx arr Tok Payload α :=
  ⟨fun r =>
    let v : Hoas (α :: ctx) arr Tok Payload α := ⟨fun r' => .var (r' .here)⟩
    let body := (f v).run (Ren.lift r)
    .fixRec (recs := [α]) (.cons body .nil) .here⟩

/-- Mutually recursive pair of nonterminals `fix2 fun p q => (bodyP, bodyQ)`. -/
def fix2
    (f : Hoas (α :: β :: ctx) arr Tok Payload α →
         Hoas (α :: β :: ctx) arr Tok Payload β →
         Hoas (α :: β :: ctx) arr Tok Payload α × Hoas (α :: β :: ctx) arr Tok Payload β) :
    Hoas ctx arr Tok Payload α × Hoas ctx arr Tok Payload β :=
  let mk {γ : Type} (idx : Idx [α, β] γ) : Hoas ctx arr Tok Payload γ := ⟨fun r =>
    let vA : Hoas (α :: β :: ctx) arr Tok Payload α := ⟨fun r' => .var (r' .here)⟩
    let vB : Hoas (α :: β :: ctx) arr Tok Payload β := ⟨fun r' => .var (r' (.there .here))⟩
    let (bA, bB) := f vA vB
    let r2 : Ren (α :: β :: ctx) (α :: β :: _) := Ren.lift (Ren.lift r)
    .fixRec (recs := [α, β]) (.cons (bA.run r2) (.cons (bB.run r2) .nil)) idx⟩
  (mk .here, mk (.there .here))

/-- First-class O(1)-stack left-folding repetition (`body*`). -/
def manyFoldL (step : arr (acc × α) acc) (init : arr Unit acc)
    (body : Hoas ctx arr Tok Payload α) : Hoas ctx arr Tok Payload acc :=
  ⟨fun r => .foldL step init (body.run r)⟩

/-- First-class O(1)-stack left-folding repetition seeded by `seed` (`seed · body*`). -/
def foldL1 (step : arr (acc × α) acc)
    (seed : Hoas ctx arr Tok Payload acc)
    (body : Hoas ctx arr Tok Payload α) : Hoas ctx arr Tok Payload acc :=
  ⟨fun r => .foldL1 step (seed.run r) (body.run r)⟩

-- ---------------------------------------------------------------------------
-- Derived Combinators (Polymorphic over `Action arr`)
-- ---------------------------------------------------------------------------

section Derived
variable [Action arr]

def epsUnit : Hoas ctx arr Tok Payload Unit :=
  eps Action.actId

def seqL (g1 : Hoas ctx arr Tok Payload α) (g2 : Hoas ctx arr Tok Payload β) :
    Hoas ctx arr Tok Payload α :=
  map Action.actFst (seq g1 g2)

def seqR (g1 : Hoas ctx arr Tok Payload α) (g2 : Hoas ctx arr Tok Payload β) :
    Hoas ctx arr Tok Payload β :=
  map Action.actSnd (seq g1 g2)

def replace (g : Hoas ctx arr Tok Payload α) (v : arr Unit β) :
    Hoas ctx arr Tok Payload β :=
  map (Action.actConst v) g

def between (openG : Hoas ctx arr Tok Payload o) (closeG : Hoas ctx arr Tok Payload c)
    (inner : Hoas ctx arr Tok Payload α) : Hoas ctx arr Tok Payload α :=
  seqL (seqR openG inner) closeG

def option (g : Hoas ctx arr Tok Payload α) : Hoas ctx arr Tok Payload Unit :=
  alt (map Action.actUnit g) epsUnit

def choice : List (Hoas ctx arr Tok Payload α) → Hoas ctx arr Tok Payload α
  | [] => bot
  | [g] => g
  | g :: gs => alt g (choice gs)

def skipMany (g : Hoas ctx arr Tok Payload α) : Hoas ctx arr Tok Payload Unit :=
  manyFoldL Action.actUnit Action.actId g

def skipSome (g : Hoas ctx arr Tok Payload α) : Hoas ctx arr Tok Payload Unit :=
  foldL1 Action.actUnit (map Action.actUnit g) g

/-- O(1)-stack separated left fold (`(elem (sep elem)*)?`). -/
def sepByFoldL (step : arr (acc × α) acc) (init : arr Unit acc)
    (elem : Hoas ctx arr Tok Payload α) (sep : Hoas ctx arr Tok Payload s) :
    Hoas ctx arr Tok Payload acc :=
  let firstStep : arr α acc :=
    Action.actComp step (Action.actPair (Action.actConst init) Action.actId)
  let nonEmpty : Hoas ctx arr Tok Payload acc :=
    foldL1 step (map firstStep elem) (seqR sep elem)
  alt nonEmpty (eps init)

end Derived

-- ---------------------------------------------------------------------------
-- Staged (`SAct`) Convenience Combinators
-- ---------------------------------------------------------------------------

section StagedHelpers

def ap (gf : Hoas ctx SAct Tok Payload (α → β))
    (ga : Hoas ctx SAct Tok Payload α) : Hoas ctx SAct Tok Payload β :=
  map ⟨fun (f, a) => f a, .app⟩ (seq gf ga)

def countMany (g : Hoas ctx SAct Tok Payload α) : Hoas ctx SAct Tok Payload Int :=
  manyFoldL
    ⟨fun (n, _) => n + 1, .raw "(fun p => p.1 + (1 : Int))" true "" "Int"⟩
    ⟨fun _ => (0 : Int), .const "0" "Int"⟩
    g

/-- Left-associative infix operator chain (`term (op term)*`) in O(1) stack. -/
def chainl1 (term : Hoas ctx SAct Tok Payload α)
    (op : Hoas ctx SAct Tok Payload (α → α → α)) : Hoas ctx SAct Tok Payload α :=
  foldL1
    ⟨fun (acc, (f, rhs)) => f acc rhs, .raw "(fun p => p.2.1 p.1 p.2.2)" true "" ""⟩
    term
    (seq op term)

-- ---------------------------------------------------------------------------
-- First-Class Single-Loop Precedence-Climbing / Pratt Combinator
-- ---------------------------------------------------------------------------

/-- Operator associativity for single-loop precedence climbing (`Hoas.exprPrec`). -/
inductive Assoc where
  | left
  | right
  | nonAssoc
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Infix operator descriptor with binding precedence (higher binds tighter),
    associativity, and binary combiner. -/
structure InfixOp (α : Type) where
  prec    : Nat
  assoc   : Assoc := .left
  combine : α → α → α

/-- Shunting-yard / precedence-climbing stack state used inside `Hoas.exprPrec`'s
    single `foldL1` loop. -/
structure PrecState (α : Type) where
  cur   : α
  stack : List (α × InfixOp α)

namespace PrecState

@[inline] def init (x : α) : PrecState α := ⟨x, []⟩

/-- Reduce pending operators on the stack that bind tighter than (or, for left-associative
    operators, equally tightly as) incoming operator `op`. -/
def reduce (op : InfixOp α) (cur : α) : List (α × InfixOp α) → α × List (α × InfixOp α)
  | [] => (cur, [])
  | (lhs, topOp) :: rest =>
    if topOp.prec > op.prec || (topOp.prec == op.prec && topOp.assoc == .left) then
      reduce op (topOp.combine lhs cur) rest
    else
      (cur, (lhs, topOp) :: rest)

/-- Advance the shunting-yard state by one `(op, rhs)` pair. -/
@[inline] def step (st : PrecState α) (pair : InfixOp α × α) : PrecState α :=
  let (op, rhs) := pair
  let (cur', stack') := reduce op st.cur st.stack
  ⟨rhs, (cur', op) :: stack'⟩

/-- Drain all remaining pending operators into the final expression value. -/
@[inline] def finish (st : PrecState α) : α :=
  st.stack.foldl (fun cur (lhs, op) => op.combine lhs cur) st.cur

end PrecState

/-- Phantom-typed source-name carrier populated automatically at call sites via
    `by lasp_type_src` so `Hoas.exprPrec` / `Hoas.precedenceTable` work seamlessly
    with `compile_parser` without requiring manual type-name strings. -/
structure TypeSrc (α : Type) where
  src : String

section PrecElab
open Lean Elab Tactic Meta PrettyPrinter

/-- Auto-param tactic inspecting the target `TypeSrc α` at the call site to capture
    the fully-qualified Lean source name of `α` for staged codegen (`compile_parser`),
    falling back to `""` for abstract type variables. -/
elab "lasp_type_src" : tactic => do
  let goalTy ← getMainTarget
  let goalTy ← whnf goalTy
  if goalTy.isAppOfArity ``TypeSrc 1 then
    let α ← instantiateMVars goalTy.appArg!
    let src ←
      if α.hasFVar || α.hasMVar then
        pure ""
      else
        try
          withOptions (fun opts =>
            opts
              |>.setBool `pp.fullNames true
              |>.setBool `pp.funBinderTypes true
              |>.setBool `pp.explicit false
              |>.setBool `pp.universes false
              |>.setBool `pp.notation true) do
            let fmt ← PrettyPrinter.ppExpr α
            pure fmt.pretty
        catch _ =>
          pure ""
    let val ← mkAppOptM ``TypeSrc.mk #[some α, some (toExpr src)]
    closeMainGoal `lasp_type_src val
  else
    throwError "lasp_type_src: expected target of the form `Lasp.Hoas.TypeSrc α`, got {goalTy}"

end PrecElab

/-- Postfix operator loop (`atom postfixOp*`) in O(1) stack. -/
def withPostfix {ctx : List Type} {Tok : Type} {Payload : Tok → Type} {α : Type}
    (atom : Hoas ctx SAct Tok Payload α)
    (postfixOp : Hoas ctx SAct Tok Payload (α → α)) :
    Hoas ctx SAct Tok Payload α :=
  foldL1
    ⟨fun (acc, f) => f acc, .raw "(fun p => p.2 p.1)" true "" ""⟩
    atom
    postfixOp

/-- Prefix operator wrapper (`prefixOp* atom`) in a single recursive NT. -/
def withPrefix {ctx : List Type} {Tok : Type} {Payload : Tok → Type} {α : Type}
    (prefixOp : Hoas ctx SAct Tok Payload (α → α))
    (atom : Hoas ctx SAct Tok Payload α) :
    Hoas ctx SAct Tok Payload α :=
  fix fun u => ap (weaken prefixOp) u <|> weaken atom

/--
First-class single-loop precedence-climbing / shunting-yard combinator
(`atom (infixOp atom)*`).

Instead of chaining `N` nested `chainl1` layers (which duplicates `FIRST(atom)` `N` times
across `N` nonterminals and `N` DFAs), `exprPrec` shares `atom` once via `Hoas.share` and
parses ALL precedence levels inside a **single** O(1)-stack `foldL1` loop using `PrecState`.
Works out-of-the-box with both `compile_parser` and `Fusion.interpFused`.
-/
def exprPrec {ctx : List Type} {Tok : Type} {Payload : Tok → Type} {α : Type}
    (atom : Hoas ctx SAct Tok Payload α)
    (infixOp : Hoas ctx SAct Tok Payload (InfixOp α))
    (tySrc : TypeSrc α := by lasp_type_src) :
    Hoas ctx SAct Tok Payload α :=
  let s := tySrc.src
  let stateTy := if s.isEmpty then "" else s!"Lasp.Hoas.PrecState ({s})"
  let initAct : SAct α (PrecState α) :=
    ⟨PrecState.init, .raw "Lasp.Hoas.PrecState.init" true s stateTy⟩
  let stepAct : SAct (PrecState α × (InfixOp α × α)) (PrecState α) :=
    ⟨fun p => PrecState.step p.1 p.2,
     .raw "(fun p => Lasp.Hoas.PrecState.step p.1 p.2)" true "" stateTy⟩
  let finishAct : SAct (PrecState α) α :=
    ⟨PrecState.finish, .raw "Lasp.Hoas.PrecState.finish" true stateTy s⟩
  share atom fun a =>
    map finishAct (foldL1 stepAct (map initAct a) (seq (weaken infixOp) a))

/-- Full precedence-climbing expression combinator supporting optional prefix operators,
    optional postfix operators, and arbitrary multi-level infix operators in one loop. -/
def exprPrecFull {ctx : List Type} {Tok : Type} {Payload : Tok → Type} {α : Type}
    (atom : Hoas ctx SAct Tok Payload α)
    (infixOp : Hoas ctx SAct Tok Payload (InfixOp α))
    (prefixOp : Option (Hoas ctx SAct Tok Payload (α → α)) := none)
    (postfixOp : Option (Hoas ctx SAct Tok Payload (α → α)) := none)
    (tySrc : TypeSrc α := by lasp_type_src) :
    Hoas ctx SAct Tok Payload α :=
  let postAtom := match postfixOp with
    | some po => withPostfix atom po
    | none => atom
  let operand := match prefixOp with
    | some pre => withPrefix pre postAtom
    | none => postAtom
  exprPrec operand infixOp tySrc

/-- A single precedence level in `Hoas.precedenceTable` (associativity + operator parsers). -/
structure PrecLevel (ctx : List Type) (Tok : Type) (Payload : Tok → Type) (α : Type) : Type 1 where
  assoc : Assoc := .left
  ops   : List (Hoas ctx SAct Tok Payload (α → α → α))

/--
Declarative multi-level operator-precedence table (`levels` ordered from lowest to highest
binding precedence) with optional prefix and postfix operators.
Compiles ALL levels into a **single** `Hoas.exprPrec` loop with zero `FIRST(atom)` duplication.
-/
def precedenceTable {ctx : List Type} {Tok : Type} {Payload : Tok → Type} {α : Type}
    (atom : Hoas ctx SAct Tok Payload α)
    (levels : List (PrecLevel ctx Tok Payload α))
    (prefixOp : Option (Hoas ctx SAct Tok Payload (α → α)) := none)
    (postfixOp : Option (Hoas ctx SAct Tok Payload (α → α)) := none)
    (tySrc : TypeSrc α := by lasp_type_src) :
    Hoas ctx SAct Tok Payload α :=
  let assocSrc : Assoc → String
    | .left => "Lasp.Hoas.Assoc.left"
    | .right => "Lasp.Hoas.Assoc.right"
    | .nonAssoc => "Lasp.Hoas.Assoc.nonAssoc"
  let opTy := if tySrc.src.isEmpty then "" else s!"Lasp.Hoas.InfixOp ({tySrc.src})"
  let rec buildOps (prec : Nat) : List (PrecLevel ctx Tok Payload α) →
      List (Hoas ctx SAct Tok Payload (InfixOp α))
    | [] => []
    | lvl :: rest =>
      let tagAct : SAct (α → α → α) (InfixOp α) :=
        ⟨fun f => ⟨prec, lvl.assoc, f⟩,
         .raw s!"(fun f => Lasp.Hoas.InfixOp.mk {prec} {assocSrc lvl.assoc} f)" true "" opTy⟩
      lvl.ops.map (map tagAct) ++ buildOps (prec + 1) rest
  exprPrecFull atom (choice (buildOps 0 levels)) prefixOp postfixOp tySrc

end StagedHelpers

-- ---------------------------------------------------------------------------
-- Operators (matching `hasp` ergonomics; `<|>` comes from `OrElse`)
-- ---------------------------------------------------------------------------

infixl:60 " <$$> " => Hoas.map
infixl:60 " <@@> " => Hoas.ap
infixl:60 " *>> "  => Hoas.seqR
infixl:60 " <<* "  => Hoas.seqL
infixl:60 " $>> "  => Hoas.replace
infixl:50 " <?> "  => Hoas.label

end Hoas
end Lasp
