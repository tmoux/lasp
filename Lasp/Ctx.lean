import Lasp.Types

/-!
# Lasp.Ctx

Intrinsically typed de Bruijn indices (`Idx`), heterogeneous lists (`HList`),
and context renamings (`Ren`) for Kripke HOAS-to-de-Bruijn lowering without
any `unsafeCoerce`.
-/

namespace Lasp

/-- Intrinsically typed de Bruijn index into a type context `ctx : List Type`. -/
inductive Idx : List Type → Type → Type 1 where
  | here  : Idx (α :: ctx) α
  | there : Idx ctx α → Idx (β :: ctx) α

namespace Idx

def toNat : Idx ctx α → Nat
  | .here => 0
  | .there i => i.toNat + 1

/-- Lift an index across a prepended prefix `pre`. -/
def weakenPrefix : (pre : List Type) → Idx ctx α → Idx (pre ++ ctx) α
  | [], i => i
  | _ :: pre, i => .there (weakenPrefix pre i)

/-- Embed an index into `pre ++ ctx` when it already points into `pre`. -/
def extendSuffix : Idx pre α → Idx (pre ++ ctx) α
  | .here => .here
  | .there i => .there (extendSuffix i)

end Idx

/-- Context renaming (variable-preserving map from `ctx` to `ctx'`). -/
abbrev Ren (ctx ctx' : List Type) := ∀ {α : Type}, Idx ctx α → Idx ctx' α

namespace Ren

def id : Ren ctx ctx := fun i => i

def comp (r2 : Ren ctx2 ctx3) (r1 : Ren ctx1 ctx2) : Ren ctx1 ctx3 :=
  fun i => r2 (r1 i)

def weaken : Ren ctx (α :: ctx) := fun i => .there i

def lift (r : Ren ctx ctx') : Ren (α :: ctx) (α :: ctx')
  | _, .here => .here
  | _, .there i => .there (r i)

def liftPrefix : (pre : List Type) → Ren ctx ctx' → Ren (pre ++ ctx) (pre ++ ctx')
  | [], r => r
  | _ :: pre, r => lift (liftPrefix pre r)

end Ren

/-- Universe-polymorphic heterogeneous list indexed by a list of types `ctx : List Type`. -/
inductive HList.{u} (f : Type → Type u) : List Type → Type (max 1 u) where
  | nil  : HList f []
  | cons : f α → HList f ctx → HList f (α :: ctx)

namespace HList

def lookup {f : Type → Type u} : Idx ctx α → HList f ctx → f α
  | .here, .cons x _ => x
  | .there i, .cons _ xs => lookup i xs

def append {f : Type → Type u} : HList f xs → HList f ys → HList f (xs ++ ys)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (append xs ys)

def map {f : Type → Type u} {h : Type → Type v} (g : ∀ {α}, f α → h α) :
    HList f ctx → HList h ctx
  | .nil => .nil
  | .cons x xs => .cons (g x) (map g xs)

def toListConst {β : Type u} : HList (fun _ => β) ctx → List β
  | .nil => []
  | .cons x xs => x :: toListConst xs

end HList

/-- Context of grammar types `Tp Tok`, one per bound variable in `ctx`. -/
abbrev CtxTp (Tok : Type) (ctx : List Type) := HList (fun _ => Tp Tok) ctx

namespace CtxTp

def lookup {Tok : Type} {ctx : List Type} {α : Type}
    (i : Idx ctx α) (Γ : CtxTp Tok ctx) : Tp Tok :=
  HList.lookup (f := fun _ => Tp Tok) i Γ

end CtxTp

end Lasp
