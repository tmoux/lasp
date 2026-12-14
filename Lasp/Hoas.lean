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
