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

-- ---------------------------------------------------------------------------
-- Core `Idx` / `HList` Lemmas
-- ---------------------------------------------------------------------------

@[simp] theorem lookup_here {f : Type → Type u} {α : Type} {sig : List Type}
    (x : f α) (xs : HList f sig) :
    HList.lookup .here (HList.cons x xs) = x := rfl

@[simp] theorem lookup_there {f : Type → Type u} {α β : Type} {sig : List Type}
    (i : Idx sig β) (x : f α) (xs : HList f sig) :
    HList.lookup (.there i) (HList.cons x xs) = HList.lookup i xs := rfl

theorem lookup_hlist_map {f : Type → Type u} {h : Type → Type v}
    (g : {α : Type} → f α → h α) :
    {sig : List Type} → {α : Type} → (i : Idx sig α) → (xs : HList f sig) →
    HList.lookup i (HList.map g xs) = g (HList.lookup i xs)
  | _ :: _, _, .here, .cons _ _ => rfl
  | _ :: _, _, .there i, .cons _ xs => lookup_hlist_map g i xs

theorem lookup_hlist_append_left {f : Type → Type u} {xs ys : List Type} {α : Type}
    (i : Idx xs α) (a : HList f xs) (b : HList f ys) :
    HList.lookup (Idx.extendSuffix (ctx := ys) i) (HList.append a b) = HList.lookup i a := by
  induction i with
  | here => cases a with | cons x _ => rfl
  | there i' ih => cases a with | cons _ as => exact ih as

theorem lookup_hlist_append_right {f : Type → Type u} {xs ys : List Type} {α : Type}
    (i : Idx ys α) (a : HList f xs) (b : HList f ys) :
    HList.lookup (Idx.weakenPrefix xs i) (HList.append a b) = HList.lookup i b := by
  induction a with
  | nil => rfl
  | cons _ as ih => exact ih

theorem idx_toNat_eq :
    {sig : List Type} → {α β : Type} → (i : Idx sig α) → (j : Idx sig β) →
    i.toNat = j.toNat → ∃ h : α = β, h ▸ i = j
  | _ :: _, _, _, .here, .here, _ => ⟨rfl, rfl⟩
  | _ :: _, _, _, .here, .there _, h => by simp [Idx.toNat] at h
  | _ :: _, _, _, .there _, .here, h => by simp [Idx.toNat] at h
  | _ :: _, _, _, .there i, .there j, h => by
    simp only [Idx.toNat, Nat.add_right_cancel_iff] at h
    rcases idx_toNat_eq i j h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem idx_toNat_inj {sig : List Type} {α : Type} {i j : Idx sig α}
    (h : i.toNat = j.toNat) : i = j := by
  rcases idx_toNat_eq i j h with ⟨_, hEq⟩
  exact hEq

def idxSplit : {xs ys : List Type} → {α : Type} → Idx (xs ++ ys) α → Idx xs α ⊕ Idx ys α
  | [], _, _, i => .inr i
  | _ :: _, _, _, .here => .inl .here
  | _ :: _, _, _, .there i =>
    match idxSplit i with
    | .inl j => .inl (.there j)
    | .inr j => .inr j

theorem lookup_append_inl {g : Type → Type u} :
    {xs ys : List Type} → {α : Type} → (x : Idx (xs ++ ys) α) → {i : Idx xs α} →
    idxSplit x = .inl i → (hs1 : HList g xs) → (hs2 : HList g ys) →
    HList.lookup x (HList.append hs1 hs2) = HList.lookup i hs1
  | [], _, _, _, _, h, _, _ => by cases h
  | _ :: _, _, _, .here, _, h, .cons _ _, _ => by cases h; rfl
  | _ :: _, _, _, .there x, _, h, .cons _ hs1, hs2 => by
    simp only [idxSplit] at h
    cases hS : idxSplit x with
    | inl j =>
      rw [hS] at h; cases h
      exact lookup_append_inl x hS hs1 hs2
    | inr _ => rw [hS] at h; cases h

theorem lookup_append_inr {g : Type → Type u} :
    {xs ys : List Type} → {α : Type} → (x : Idx (xs ++ ys) α) → {j : Idx ys α} →
    idxSplit x = .inr j → (hs1 : HList g xs) → (hs2 : HList g ys) →
    HList.lookup x (HList.append hs1 hs2) = HList.lookup j hs2
  | [], _, _, _, _, h, .nil, _ => by cases h; rfl
  | _ :: _, _, _, .here, _, h, .cons _ _, _ => by cases h
  | _ :: _, _, _, .there x, _, h, .cons _ hs1, hs2 => by
    simp only [idxSplit] at h
    cases hS : idxSplit x with
    | inl _ => rw [hS] at h; cases h
    | inr k =>
      rw [hS] at h; cases h
      exact lookup_append_inr x hS hs1 hs2

-- ---------------------------------------------------------------------------
-- Generic Signature-Indexed Map (`SigMap`)
-- ---------------------------------------------------------------------------

/-- Uniform map assigning a value of type `V` to every index in signature `sig`.
    Unifies `Oracle`, `NTPred`, `NTTypeMap`, and `LoopTypeMap` with one shared API. -/
structure SigMap (sig : List Type) (V : Type u) where
  get : ∀ {r : Type}, Idx sig r → V

namespace SigMap

@[ext]
theorem ext {sig : List Type} {V : Type u} {m1 m2 : SigMap sig V}
    (h : ∀ {r : Type} (i : Idx sig r), m1.get i = m2.get i) : m1 = m2 := by
  cases m1; cases m2; congr; funext r i; exact h i

def const {sig : List Type} {V : Type u} (v : V) : SigMap sig V :=
  ⟨fun _ => v⟩

def empty {V : Type u} : SigMap [] V :=
  ⟨fun i => nomatch i⟩

def cons {α : Type} {sig : List Type} {V : Type u} (v : V) (m : SigMap sig V) :
    SigMap (α :: sig) V :=
  ⟨fun | .here => v | .there i => m.get i⟩

def pullback {sig1 sig2 : List Type} {V : Type u}
    (ren : Ren sig1 sig2) (m : SigMap sig2 V) : SigMap sig1 V :=
  ⟨fun i => m.get (ren i)⟩

@[simp] theorem const_get {sig : List Type} {V : Type u} (v : V) {r : Type} (i : Idx sig r) :
    (SigMap.const (sig := sig) v).get i = v := rfl

@[simp] theorem cons_here {α : Type} {sig : List Type} {V : Type u}
    (v : V) (m : SigMap sig V) :
    (m.cons (α := α) v).get .here = v := rfl

@[simp] theorem cons_there {α r : Type} {sig : List Type} {V : Type u}
    (v : V) (m : SigMap sig V) (i : Idx sig r) :
    (m.cons (α := α) v).get (.there i) = m.get i := rfl

@[simp] theorem pullback_get {sig1 sig2 : List Type} {V : Type u}
    (ren : Ren sig1 sig2) (m : SigMap sig2 V) {r : Type} (i : Idx sig1 r) :
    (m.pullback ren).get i = m.get (ren i) := rfl

theorem eq_cons {α : Type} {sig : List Type} {V : Type u}
    (m : SigMap (α :: sig) V) {v : V} (hHere : m.get .here = v) :
    m = (m.pullback Ren.weaken).cons v := by
  apply SigMap.ext
  intro r i
  cases i with
  | here => exact hHere
  | there _ => rfl

end SigMap

/-- Context of grammar types `Tp Tok`, one per bound variable in `ctx`. -/
abbrev CtxTp (Tok : Type) (ctx : List Type) := HList (fun _ => Tp Tok) ctx

namespace CtxTp

def lookup {Tok : Type} {ctx : List Type} {α : Type}
    (i : Idx ctx α) (Γ : CtxTp Tok ctx) : Tp Tok :=
  HList.lookup (f := fun _ => Tp Tok) i Γ

end CtxTp

end Lasp
