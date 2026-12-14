import Lasp.Proofs.DGNF.RecFix
import Lasp.Proofs.DGNF.Elim
import Lasp.Proofs.DGNF.NormPost

/-!
# Lasp.Proofs.DGNF.Validate

Machine-checked formalization of `flap` **Theorem 3.7** (PLDI 2023):
normalizing any closed, well-typed `CheckedGrammar` produces a valid Deterministic
Greibach Normal Form (DGNF) grammar satisfying:
1. **Determinism (`normalize_dgnf_nodup`)**: every nonterminal and loop has pairwise
   distinct leading terminal tokens (`(d.terms.map (·.tok)).Nodup`).
2. **Guarded ε-productions (`normalize_dgnf_guarded_eps`)**: in every production
   sequence, whenever a nullable nonterminal or loop appears, its `FIRST` set is
   disjoint from the `FIRST` set of the continuation sequence.
3. **Validator soundness (`normalize_validate_nil`)**:
   `DGNF.validate (DGNFNorm.normalize cg) = []`.
-/

namespace Lasp

section ValidateSection
variable {arr : Type → Type → Type} {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

-- ---------------------------------------------------------------------------
-- 1. Algebraic Type Ordering (`TpLe` / `TpEquiv`)
-- ---------------------------------------------------------------------------

/-- Set-based subtyping on algebraic grammar types (ignoring `guarded`). -/
structure TpLe (t1 t2 : Tp Tok) : Prop where
  null  : t1.nullable = true → t2.nullable = true
  first : ∀ t, TokSet.mem t t1.first = true → TokSet.mem t t2.first = true
  flast : ∀ t, TokSet.mem t t1.flast = true → TokSet.mem t t2.flast = true

/-- Set-based equivalence on `(nullable, first, flast)`. -/
def TpEquiv (t1 t2 : Tp Tok) : Prop :=
  TpLe t1 t2 ∧ TpLe t2 t1

theorem tpLe_refl (t : Tp Tok) : TpLe t t :=
  ⟨id, fun _ h => h, fun _ h => h⟩

theorem tpLe_trans {t1 t2 t3 : Tp Tok} (h12 : TpLe t1 t2) (h23 : TpLe t2 t3) : TpLe t1 t3 :=
  ⟨fun h => h23.null (h12.null h),
   fun t h => h23.first t (h12.first t h),
   fun t h => h23.flast t (h12.flast t h)⟩

theorem tpEquiv_refl (t : Tp Tok) : TpEquiv t t :=
  ⟨tpLe_refl t, tpLe_refl t⟩

theorem tpEquiv_symm {t1 t2 : Tp Tok} (h : TpEquiv t1 t2) : TpEquiv t2 t1 :=
  ⟨h.2, h.1⟩

theorem tpEquiv_trans {t1 t2 t3 : Tp Tok} (h12 : TpEquiv t1 t2) (h23 : TpEquiv t2 t3) :
    TpEquiv t1 t3 :=
  ⟨tpLe_trans h12.1 h23.1, tpLe_trans h23.2 h12.2⟩

theorem tpLe_bot (g : Bool) (t : Tp Tok) : TpLe { Tp.tBot with guarded := g } t :=
  ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem tpEquiv_of_tpEq {t1 t2 : Tp Tok} (h : Tp.tpEq t1 t2 = true) : TpEquiv t1 t2 := by
  unfold Tp.tpEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hNull, hFirst⟩, hFlast⟩, _⟩
  refine ⟨⟨fun hn => hNull ▸ hn,
           fun t ht => (TokSet.setEq_mem _ _ hFirst t) ▸ ht,
           fun t ht => (TokSet.setEq_mem _ _ hFlast t) ▸ ht⟩,
          ⟨fun hn => hNull.symm ▸ hn,
           fun t ht => (TokSet.setEq_mem _ _ hFirst t).symm ▸ ht,
           fun t ht => (TokSet.setEq_mem _ _ hFlast t).symm ▸ ht⟩⟩

theorem tpEquiv_unmarkGuarded_lookup :
    {recs : List Type} → {tps tps' : CtxTp Tok recs} →
    ctxTpEq tps tps' = true →
    {α : Type} → (i : Idx recs α) →
    TpEquiv (CtxTp.lookup i tps') (CtxTp.lookup i (unmarkGuarded tps))
  | _ :: _, .cons t1 _, .cons t2 _, hEq, _, .here => by
    simp only [ctxTpEq, Bool.and_eq_true] at hEq
    have hE := tpEquiv_symm (tpEquiv_of_tpEq hEq.1)
    exact ⟨⟨hE.1.null, hE.1.first, hE.1.flast⟩, ⟨hE.2.null, hE.2.first, hE.2.flast⟩⟩
  | _ :: _, .cons _ _, .cons _ _, hEq, _, .there i' => by
    simp only [ctxTpEq, Bool.and_eq_true] at hEq
    exact tpEquiv_unmarkGuarded_lookup hEq.2 i'

private theorem list_isEmpty_eq_true_of_no_mem {s : TokSet Tok}
    (h : ∀ t, TokSet.mem t s = true → False) : s.isEmpty = true := by
  cases s with
  | nil => rfl
  | cons a _ =>
    exfalso
    exact h a (by simp [TokSet.mem])

theorem tpLe_isEmpty_of_right {t1 t2 : Tp Tok} (hLe : TpLe t1 t2)
    (hEmp : Tp.isEmptyType t2 = true) : Tp.isEmptyType t1 = true := by
  have hS := Tp.isEmptyType_sound hEmp
  unfold Tp.isEmptyType
  have hN1 : t1.nullable = false := by
    cases hn : t1.nullable with
    | false => rfl
    | true => have := hLe.null hn; rw [hS.1] at this; cases this
  have hF1 : t1.first.isEmpty = true :=
    list_isEmpty_eq_true_of_no_mem fun t ht => by
      have := hLe.first t ht; rw [hS.2 t] at this; cases this
  have hFl2 : t2.flast.isEmpty = true := by
    unfold Tp.isEmptyType at hEmp
    simp only [Bool.and_eq_true] at hEmp
    exact hEmp.2
  have hFl1 : t1.flast.isEmpty = true :=
    list_isEmpty_eq_true_of_no_mem fun t ht => by
      have h2 := hLe.flast t ht
      have hNil : t2.flast = [] := List.isEmpty_iff.mp hFl2
      rw [hNil] at h2; cases h2
  simp [hN1, hF1, hFl1]

theorem tpLe_not_isEmpty_of_left {t1 t2 : Tp Tok} (hLe : TpLe t1 t2)
    (hNe : Tp.isEmptyType t1 = false) : Tp.isEmptyType t2 = false := by
  cases h : Tp.isEmptyType t2 with
  | false => rfl
  | true => rw [tpLe_isEmpty_of_right hLe h] at hNe; cases hNe

theorem tpLe_separable_left {p1 p2 q : Tp Tok} (hLe : TpLe p1 p2)
    (hSep : Tp.separable p2 q = true) : Tp.separable p1 q = true := by
  unfold Tp.separable
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨(TokSet.disjoint_iff p1.flast q.first).mpr ?_, ?_⟩
  · intro t ⟨h1, h2⟩
    exact Tp.separable_disjoint_flast_first hSep t ⟨hLe.flast t h1, h2⟩
  · cases hn : p1.nullable with
    | false => rfl
    | true =>
      have h2 := hLe.null hn
      rw [Tp.separable_not_left_nullable hSep] at h2
      cases h2

theorem tpLe_separable_right {p q1 q2 : Tp Tok} (hLe : TpLe q1 q2)
    (hSep : Tp.separable p q2 = true) : Tp.separable p q1 = true := by
  unfold Tp.separable
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨(TokSet.disjoint_iff p.flast q1.first).mpr ?_, Tp.separable_not_left_nullable hSep⟩
  intro t ⟨h1, h2⟩
  exact Tp.separable_disjoint_flast_first hSep t ⟨h1, hLe.first t h2⟩

theorem tpLe_tConcat_left {p1 p2 q : Tp Tok} (hLe : TpLe p1 p2)
    (hSep : Tp.separable p2 q = true) :
    TpLe (Tp.tConcat p1 q) (Tp.tConcat p2 q) := by
  have hN2 : p2.nullable = false := Tp.separable_not_left_nullable hSep
  have hN1 : p1.nullable = false := Tp.separable_not_left_nullable (tpLe_separable_left hLe hSep)
  unfold Tp.tConcat
  cases hE1 : Tp.isEmptyType p1 with
  | true =>
    simp only [Bool.true_or, ↓reduceIte]
    exact tpLe_bot p1.guarded _
  | false =>
    cases hEq : Tp.isEmptyType q with
    | true =>
      simp only [Bool.or_true, ↓reduceIte]
      exact tpLe_bot p1.guarded _
    | false =>
      have hE2 : Tp.isEmptyType p2 = false := tpLe_not_isEmpty_of_left hLe hE1
      simp only [hE2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hN1, hN2, Bool.false_and]
      refine ⟨(fun h => by cases h), ?_, ?_⟩
      · intro t ht
        change TokSet.mem t (TokSet.union p1.first []) = true at ht
        change TokSet.mem t (TokSet.union p2.first []) = true
        rw [TokSet.mem_union] at ht ⊢
        simp only [TokSet.mem_empty, Bool.or_false] at ht ⊢
        exact hLe.first t ht
      · intro t ht
        dsimp only at ht ⊢
        cases hNq : q.nullable with
        | false =>
          rw [hNq] at ht
          change TokSet.mem t (TokSet.union q.flast []) = true at ht
          change TokSet.mem t (TokSet.union q.flast []) = true
          exact ht
        | true =>
          rw [hNq] at ht
          change TokSet.mem t (TokSet.union q.flast (TokSet.union q.first p1.flast)) = true at ht
          change TokSet.mem t (TokSet.union q.flast (TokSet.union q.first p2.flast)) = true
          simp only [TokSet.mem_union, Bool.or_eq_true] at ht ⊢
          rcases ht with h1 | h2 | h3
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr (hLe.flast t h3))

theorem tpLe_tConcat_both {p1 p2 q1 q2 : Tp Tok} (hp : TpLe p1 p2) (hq : TpLe q1 q2)
    (hSep : Tp.separable p2 q2 = true) :
    TpLe (Tp.tConcat p1 q1) (Tp.tConcat p2 q2) := by
  have hN2 : p2.nullable = false := Tp.separable_not_left_nullable hSep
  have hN1 : p1.nullable = false :=
    Tp.separable_not_left_nullable (tpLe_separable_left hp (tpLe_separable_right hq hSep))
  unfold Tp.tConcat
  cases hEp1 : Tp.isEmptyType p1 with
  | true => simp only [Bool.true_or, ↓reduceIte]; exact tpLe_bot p1.guarded _
  | false =>
    cases hEq1 : Tp.isEmptyType q1 with
    | true => simp only [Bool.or_true, ↓reduceIte]; exact tpLe_bot p1.guarded _
    | false =>
      have hEp2 : Tp.isEmptyType p2 = false := tpLe_not_isEmpty_of_left hp hEp1
      have hEq2 : Tp.isEmptyType q2 = false := tpLe_not_isEmpty_of_left hq hEq1
      simp only [hEp2, hEq2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hN1, hN2, Bool.false_and]
      refine ⟨(fun h => by cases h), ?_, ?_⟩
      · intro t ht
        change TokSet.mem t (TokSet.union p1.first []) = true at ht
        change TokSet.mem t (TokSet.union p2.first []) = true
        rw [TokSet.mem_union] at ht ⊢
        simp only [TokSet.mem_empty, Bool.or_false] at ht ⊢
        exact hp.first t ht
      · intro t ht
        cases hNq1 : q1.nullable with
        | false =>
          rw [hNq1] at ht
          have h1 : TokSet.mem t q1.flast = true := by
            change TokSet.mem t (TokSet.union q1.flast []) = true at ht
            rw [TokSet.mem_union] at ht
            simpa [TokSet.mem_empty] using ht
          have h2 : TokSet.mem t q2.flast = true := hq.flast t h1
          cases hNq2 : q2.nullable <;> simp [TokSet.mem_union, h2]
        | true =>
          have hNq2 : q2.nullable = true := hq.null hNq1
          rw [hNq1] at ht
          rw [hNq2]
          change TokSet.mem t (TokSet.union q1.flast (TokSet.union q1.first p1.flast)) = true at ht
          change TokSet.mem t (TokSet.union q2.flast (TokSet.union q2.first p2.flast)) = true
          simp only [TokSet.mem_union, Bool.or_eq_true] at ht ⊢
          rcases ht with h1 | h2 | h3
          · exact .inl (hq.flast t h1)
          · exact .inr (.inl (hq.first t h2))
          · exact .inr (.inr (hp.flast t h3))

theorem tpLe_tStar_mono {t1 t2 : Tp Tok} (h : TpLe t1 t2) : TpLe (Tp.tStar t1) (Tp.tStar t2) := by
  refine ⟨fun _ => rfl, h.first, fun t ht => ?_⟩
  simp only [Tp.tStar, TokSet.mem_union, Bool.or_eq_true] at ht ⊢
  rcases ht with h1 | h2
  · exact .inl (h.flast t h1)
  · exact .inr (h.first t h2)

theorem tpEquiv_tStar_congr {t1 t2 : Tp Tok} (h : TpEquiv t1 t2) :
    TpEquiv (Tp.tStar t1) (Tp.tStar t2) :=
  ⟨tpLe_tStar_mono h.1, tpLe_tStar_mono h.2⟩

theorem tpLe_tConcat_tStar {p tpB : Tp Tok} (hLe : TpLe p tpB)
    (hSep : Tp.separable tpB (Tp.tStar tpB) = true) :
    TpLe (Tp.tConcat p (Tp.tStar tpB)) (Tp.tStar tpB) := by
  have hNp : p.nullable = false := Tp.separable_not_left_nullable (tpLe_separable_left hLe hSep)
  unfold Tp.tConcat
  cases hEp : Tp.isEmptyType p with
  | true => simp only [Bool.true_or, ↓reduceIte]; exact tpLe_bot p.guarded _
  | false =>
    have hEs : Tp.isEmptyType (Tp.tStar tpB) = false := by simp [Tp.isEmptyType, Tp.tStar]
    simp only [hEs, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hNp, Bool.false_and]
    refine ⟨(fun h => by cases h), ?_, ?_⟩
    · intro t ht
      change TokSet.mem t (TokSet.union p.first []) = true at ht
      rw [TokSet.mem_union] at ht
      simp only [TokSet.mem_empty, Bool.or_false] at ht
      exact hLe.first t ht
    · intro t ht
      change TokSet.mem t (TokSet.union (Tp.tStar tpB).flast
        (TokSet.union (Tp.tStar tpB).first p.flast)) = true at ht
      simp only [Tp.tStar, TokSet.mem_union, Bool.or_eq_true] at ht ⊢
      rcases ht with (h1 | h2) | (h3 | h4)
      · exact .inl h1
      · exact .inr h2
      · exact .inr h3
      · exact .inl (hLe.flast t h4)

theorem tpLe_tDisj_left (t1 t2 : Tp Tok) : TpLe t1 (Tp.tDisj t1 t2) :=
  ⟨fun h => by simp [Tp.tDisj, h],
   fun t h => by simp [Tp.tDisj, TokSet.mem_union, h],
   fun t h => by simp [Tp.tDisj, TokSet.mem_union, h]⟩

theorem tpLe_tDisj_right (t1 t2 : Tp Tok) : TpLe t2 (Tp.tDisj t1 t2) :=
  ⟨fun h => by simp [Tp.tDisj, h],
   fun t h => by simp [Tp.tDisj, TokSet.mem_union, h],
   fun t h => by simp [Tp.tDisj, TokSet.mem_union, h]⟩

theorem tpEquiv_tConcat_emptyStar {tpS tpB : Tp Tok}
    (hEmpS : Tp.isEmptyType tpS = false)
    (hEmpB : Tp.isEmptyType tpB = true)
    (hSepS : Tp.separable tpS (Tp.tStar tpB) = true) :
    TpEquiv tpS (Tp.tConcat tpS (Tp.tStar tpB)) := by
  have hNS : tpS.nullable = false := Tp.separable_not_left_nullable hSepS
  have hEs : Tp.isEmptyType (Tp.tStar tpB) = false := by simp [Tp.isEmptyType, Tp.tStar]
  have hBFirst : tpB.first = [] := by
    unfold Tp.isEmptyType at hEmpB
    simp only [Bool.and_eq_true] at hEmpB
    exact List.isEmpty_iff.mp hEmpB.1.2
  have hBFlast : tpB.flast = [] := by
    unfold Tp.isEmptyType at hEmpB
    simp only [Bool.and_eq_true] at hEmpB
    exact List.isEmpty_iff.mp hEmpB.2
  have hStarFirst : (Tp.tStar tpB).first = [] := by simp [Tp.tStar, hBFirst]
  have hStarFlast : (Tp.tStar tpB).flast = [] := by simp [Tp.tStar, hBFirst, hBFlast, TokSet.union]
  have hConc : Tp.tConcat tpS (Tp.tStar tpB) =
      { nullable := false
        first := TokSet.union tpS.first []
        flast := TokSet.union [] (TokSet.union [] tpS.flast)
        guarded := tpS.guarded } := by
    unfold Tp.tConcat
    simp only [hEmpS, hEs, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hNS, Bool.false_and]
    change ({ nullable := false
              first := TokSet.union tpS.first []
              flast := TokSet.union (Tp.tStar tpB).flast (TokSet.union (Tp.tStar tpB).first tpS.flast)
              guarded := tpS.guarded } : Tp Tok) = _
    rw [hStarFirst, hStarFlast]
  rw [hConc]
  refine ⟨⟨(fun h => by rw [hNS] at h; cases h),
           (fun t h => by simp [TokSet.mem_union, h]),
           (fun t h => by simp [TokSet.mem_union, h])⟩,
          ⟨(fun h => by cases h),
           (fun t h => by simpa [TokSet.mem_union, TokSet.mem_empty] using h),
           (fun t h => by simpa [TokSet.mem_union, TokSet.mem_empty] using h)⟩⟩

theorem isEmpty_false_of_mem_first {p : Tp Tok} {c : Tok}
    (hc : TokSet.mem c p.first = true) : Tp.isEmptyType p = false := by
  unfold Tp.isEmptyType TokSet.isEmpty
  cases hf : p.first with
  | nil => rw [hf] at hc; cases hc
  | cons _ _ => simp

theorem mem_first_tConcat {p q : Tp Tok} {c : Tok}
    (hc : TokSet.mem c p.first = true) (hq : Tp.isEmptyType q = false) :
    TokSet.mem c (Tp.tConcat p q).first = true := by
  have hp := isEmpty_false_of_mem_first hc
  unfold Tp.tConcat
  simp only [hp, hq, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [TokSet.mem_union]
  simp [hc]

theorem mem_flast_tConcat_of_right_first {p q : Tp Tok}
    (hp : Tp.isEmptyType p = false) (hq : Tp.isEmptyType q = false)
    (hNq : q.nullable = true) {t : Tok} (ht : TokSet.mem t q.first = true) :
    TokSet.mem t (Tp.tConcat p q).flast = true := by
  unfold Tp.tConcat
  simp only [hp, hq, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hNq]
  change TokSet.mem t (TokSet.union q.flast (TokSet.union q.first p.flast)) = true
  simp [TokSet.mem_union, ht]

theorem mem_flast_tConcat_of_left_flast {p q : Tp Tok}
    (hp : Tp.isEmptyType p = false) (hq : Tp.isEmptyType q = false)
    (hNq : q.nullable = true) {t : Tok} (ht : TokSet.mem t p.flast = true) :
    TokSet.mem t (Tp.tConcat p q).flast = true := by
  unfold Tp.tConcat
  simp only [hp, hq, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hNq]
  change TokSet.mem t (TokSet.union q.flast (TokSet.union q.first p.flast)) = true
  simp [TokSet.mem_union, ht]

-- ---------------------------------------------------------------------------
-- 2. Type Maps, `seqValid`, `seqEndTp`, `ProdsWellTyped`, `StateTyped`
-- ---------------------------------------------------------------------------

structure NTTypeMap (Tok : Type) (ntSig : List Type) where
  get : ∀ {r : Type}, Idx ntSig r → Tp Tok

structure LoopTypeMap (Tok : Type) (loopSig : List Type) where
  get : ∀ {acc : Type}, Idx loopSig acc → Tp Tok

def NTTypeMap.empty : NTTypeMap Tok [] := ⟨fun i => nomatch i⟩
def LoopTypeMap.empty : LoopTypeMap Tok [] := ⟨fun l => nomatch l⟩

def NTTypeMap.weakenGet {ntSig : List Type} {α : Type}
    (m : NTTypeMap Tok ntSig) (t : Tp Tok) : {r : Type} → Idx (α :: ntSig) r → Tp Tok
  | _, .here => t
  | _, .there i' => m.get i'

def NTTypeMap.weaken {ntSig : List Type} {α : Type}
    (m : NTTypeMap Tok ntSig) (t : Tp Tok) : NTTypeMap Tok (α :: ntSig) :=
  ⟨m.weakenGet t⟩

def LoopTypeMap.weakenGet {loopSig : List Type} {acc : Type}
    (m : LoopTypeMap Tok loopSig) (t : Tp Tok) : {acc' : Type} → Idx (acc :: loopSig) acc' → Tp Tok
  | _, .here => t
  | _, .there l' => m.get l'

def LoopTypeMap.weaken {loopSig : List Type} {acc : Type}
    (m : LoopTypeMap Tok loopSig) (t : Tp Tok) : LoopTypeMap Tok (acc :: loopSig) :=
  ⟨m.weakenGet t⟩

/-- Every step in an `NTSeq` is non-empty and separable from the accumulated prefix type. -/
def seqValid {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    Tp Tok → {x y : Type} → NTSeq ntSig loopSig arr x y → Prop
  | _, _, _, .nil => True
  | p, _, _, .map _ rest => seqValid ntT lpT p rest
  | p, _, _, .cons nid rest =>
      Tp.isEmptyType (ntT.get nid) = false ∧
      Tp.separable p (ntT.get nid) = true ∧
      seqValid ntT lpT (Tp.tConcat p (ntT.get nid)) rest
  | p, _, _, .loop lid rest =>
      Tp.separable p (Tp.tStar (lpT.get lid)) = true ∧
      seqValid ntT lpT (Tp.tConcat p (Tp.tStar (lpT.get lid))) rest

/-- Resulting algebraic type after concatenating `NTSeq` onto `p`. -/
def seqEndTp {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    Tp Tok → {x y : Type} → NTSeq ntSig loopSig arr x y → Tp Tok
  | p, _, _, .nil => p
  | p, _, _, .map _ rest => seqEndTp ntT lpT p rest
  | p, _, _, .cons nid rest => seqEndTp ntT lpT (Tp.tConcat p (ntT.get nid)) rest
  | p, _, _, .loop lid rest => seqEndTp ntT lpT (Tp.tConcat p (Tp.tStar (lpT.get lid))) rest

theorem seqValid_of_le {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    {x y : Type} → (s : NTSeq ntSig loopSig arr x y) →
    ∀ {p1 p2 : Tp Tok}, TpLe p1 p2 → seqValid ntT lpT p2 s →
    seqValid ntT lpT p1 s ∧ TpLe (seqEndTp ntT lpT p1 s) (seqEndTp ntT lpT p2 s)
  | _, _, .nil, _, _, hLe, _ => ⟨trivial, hLe⟩
  | _, _, .map _ rest, _, _, hLe, hV => seqValid_of_le ntT lpT rest hLe hV
  | _, _, .cons nid rest, _, _, hLe, hV => by
    rcases hV with ⟨hNe, hSep, hRest⟩
    have hSep1 := tpLe_separable_left hLe hSep
    have hSub := tpLe_tConcat_left hLe hSep
    have ⟨hV1, hEnd⟩ := seqValid_of_le ntT lpT rest hSub hRest
    exact ⟨⟨hNe, hSep1, hV1⟩, hEnd⟩
  | _, _, .loop lid rest, _, _, hLe, hV => by
    rcases hV with ⟨hSep, hRest⟩
    have hSep1 := tpLe_separable_left hLe hSep
    have hSub := tpLe_tConcat_left hLe hSep
    have ⟨hV1, hEnd⟩ := seqValid_of_le ntT lpT rest hSub hRest
    exact ⟨⟨hSep1, hV1⟩, hEnd⟩

theorem seqValid_append [Action arr] {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    {x y z : Type} → (s1 : NTSeq ntSig loopSig arr x y) → (s2 : NTSeq ntSig loopSig arr y z) →
    ∀ {p : Tp Tok}, seqValid ntT lpT p s1 → seqValid ntT lpT (seqEndTp ntT lpT p s1) s2 →
    seqValid ntT lpT p (NTSeq.append s1 s2) ∧
    seqEndTp ntT lpT p (NTSeq.append s1 s2) = seqEndTp ntT lpT (seqEndTp ntT lpT p s1) s2
  | _, _, _, .nil, _, _, _, h2 => ⟨h2, rfl⟩
  | _, _, _, .map _ .nil, .map _ _, _, _, h2 => ⟨h2, rfl⟩
  | _, _, _, .map _ .nil, .nil, _, _, _ => ⟨trivial, rfl⟩
  | _, _, _, .map _ .nil, .cons _ _, _, _, h2 => ⟨h2, rfl⟩
  | _, _, _, .map _ .nil, .loop _ _, _, _, h2 => ⟨h2, rfl⟩
  | _, _, _, .map _ (.cons nid rest), s2, _, h1, h2 =>
    seqValid_append ntT lpT (.cons nid rest) s2 h1 h2
  | _, _, _, .map _ (.map f rest), s2, _, h1, h2 =>
    seqValid_append ntT lpT (.map f rest) s2 h1 h2
  | _, _, _, .map _ (.loop lid rest), s2, _, h1, h2 =>
    seqValid_append ntT lpT (.loop lid rest) s2 h1 h2
  | _, _, _, .cons _ rest, s2, _, h1, h2 => by
    rcases h1 with ⟨hNe, hSep, hR⟩
    have ⟨hV, hE⟩ := seqValid_append ntT lpT rest s2 hR h2
    exact ⟨⟨hNe, hSep, hV⟩, hE⟩
  | _, _, _, .loop _ rest, s2, _, h1, h2 => by
    rcases h1 with ⟨hSep, hR⟩
    have ⟨hV, hE⟩ := seqValid_append ntT lpT rest s2 hR h2
    exact ⟨⟨hSep, hV⟩, hE⟩

theorem seqValid_rename {s1 s2 l1 l2 : List Type}
    (rN : Ren s1 s2) (rL : Ren l1 l2)
    (ntT1 : NTTypeMap Tok s1) (lpT1 : LoopTypeMap Tok l1)
    (ntT2 : NTTypeMap Tok s2) (lpT2 : LoopTypeMap Tok l2)
    (hN : ∀ {r} (nid : Idx s1 r), TpEquiv (ntT2.get (rN nid)) (ntT1.get nid))
    (hL : ∀ {acc} (lid : Idx l1 acc), TpEquiv (lpT2.get (rL lid)) (lpT1.get lid)) :
    {x y : Type} → (s : NTSeq s1 l1 arr x y) →
    ∀ {p1 p2 : Tp Tok}, TpEquiv p2 p1 → seqValid ntT1 lpT1 p1 s →
    seqValid ntT2 lpT2 p2 (s.rename rN rL) ∧
    TpEquiv (seqEndTp ntT2 lpT2 p2 (s.rename rN rL)) (seqEndTp ntT1 lpT1 p1 s)
  | _, _, .nil, _, _, hP, _ => ⟨trivial, hP⟩
  | _, _, .map _ rest, _, _, hP, hV => seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL rest hP hV
  | _, _, .cons nid rest, _, _, hP, hV => by
    rcases hV with ⟨hNe, hSep, hR⟩
    have hNe2 : Tp.isEmptyType (ntT2.get (rN nid)) = false :=
      tpLe_not_isEmpty_of_left (hN nid).2 hNe
    have hSep2 : Tp.separable _ (ntT2.get (rN nid)) = true :=
      tpLe_separable_left hP.1 (tpLe_separable_right (hN nid).1 hSep)
    have hP' : TpEquiv (Tp.tConcat _ (ntT2.get (rN nid))) (Tp.tConcat _ (ntT1.get nid)) :=
      ⟨tpLe_tConcat_both hP.1 (hN nid).1 hSep,
       tpLe_tConcat_both hP.2 (hN nid).2 hSep2⟩
    have ⟨hV2, hE2⟩ := seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL rest hP' hR
    exact ⟨⟨hNe2, hSep2, hV2⟩, hE2⟩
  | _, _, .loop lid rest, _, _, hP, hV => by
    rcases hV with ⟨hSep, hR⟩
    have hStar := tpEquiv_tStar_congr (hL lid)
    have hSep2 : Tp.separable _ (Tp.tStar (lpT2.get (rL lid))) = true :=
      tpLe_separable_left hP.1 (tpLe_separable_right hStar.1 hSep)
    have hP' : TpEquiv (Tp.tConcat _ (Tp.tStar (lpT2.get (rL lid))))
                       (Tp.tConcat _ (Tp.tStar (lpT1.get lid))) :=
      ⟨tpLe_tConcat_both hP.1 hStar.1 hSep,
       tpLe_tConcat_both hP.2 hStar.2 hSep2⟩
    have ⟨hV2, hE2⟩ := seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL rest hP' hR
    exact ⟨⟨hSep2, hV2⟩, hE2⟩

theorem seqEndTp_first_sub {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    {x y : Type} → (s : NTSeq ntSig loopSig arr x y) →
    ∀ {p : Tp Tok} {t : Tok}, seqValid ntT lpT p s →
    TokSet.mem t p.first = true → TokSet.mem t (seqEndTp ntT lpT p s).first = true
  | _, _, .nil, _, _, _, ht => ht
  | _, _, .map _ rest, _, _, hV, ht => seqEndTp_first_sub ntT lpT rest hV ht
  | _, _, .cons nid rest, _, _, hV, ht => by
    rcases hV with ⟨hNe, _, hR⟩
    exact seqEndTp_first_sub ntT lpT rest hR (mem_first_tConcat ht hNe)
  | _, _, .loop lid rest, _, _, hV, ht => by
    rcases hV with ⟨_, hR⟩
    have hEs : Tp.isEmptyType (Tp.tStar (lpT.get lid)) = false := by simp [Tp.isEmptyType, Tp.tStar]
    exact seqEndTp_first_sub ntT lpT rest hR (mem_first_tConcat ht hEs)

/-- Well-typedness & pairwise head-token disjointness of a production list `(terms, vars)`. -/
structure ProdsWellTyped {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    {r : Type} (terms : List (TermProd ntSig loopSig arr Tok Payload r))
    (vars : List (VarProd ntSig loopSig arr r))
    (bound : Tp Tok) : Prop where
  termsNodup : (terms.map (·.tok)).Nodup
  termsValid : ∀ tp ∈ terms,
    seqValid ntT lpT (Tp.tTok tp.tok) tp.seq ∧
    TpLe (seqEndTp ntT lpT (Tp.tTok tp.tok) tp.seq) bound
  varsValid : ∀ vp ∈ vars,
    seqValid ntT lpT (ntT.get vp.varId) vp.seq ∧
    TpLe (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq) bound
  termsVarsDisj : ∀ tp ∈ terms, ∀ vp ∈ vars, TokSet.mem tp.tok (ntT.get vp.varId).first = false
  varsPairwiseDisj : List.Pairwise
    (fun vp1 vp2 => ∀ t, TokSet.mem t (ntT.get vp1.varId).first = true →
                         TokSet.mem t (ntT.get vp2.varId).first = true → False) vars

theorem prodsWellTyped_term_mem_first {ntSig loopSig : List Type}
    {ntT : NTTypeMap Tok ntSig} {lpT : LoopTypeMap Tok loopSig}
    {r : Type} {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {vars : List (VarProd ntSig loopSig arr r)} {bound : Tp Tok}
    (hP : ProdsWellTyped ntT lpT terms vars bound)
    {tp : TermProd ntSig loopSig arr Tok Payload r} (hM : tp ∈ terms) :
    TokSet.mem tp.tok bound.first = true := by
  have ⟨hV, hLe⟩ := hP.termsValid tp hM
  exact hLe.first tp.tok (seqEndTp_first_sub ntT lpT tp.seq hV (by simp [Tp.tTok, TokSet.mem]))

theorem prodsWellTyped_var_first_sub {ntSig loopSig : List Type}
    {ntT : NTTypeMap Tok ntSig} {lpT : LoopTypeMap Tok loopSig}
    {r : Type} {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {vars : List (VarProd ntSig loopSig arr r)} {bound : Tp Tok}
    (hP : ProdsWellTyped ntT lpT terms vars bound)
    {vp : VarProd ntSig loopSig arr r} (hM : vp ∈ vars)
    {t : Tok} (ht : TokSet.mem t (ntT.get vp.varId).first = true) :
    TokSet.mem t bound.first = true := by
  have ⟨hV, hLe⟩ := hP.varsValid vp hM
  exact hLe.first t (seqEndTp_first_sub ntT lpT vp.seq hV ht)

theorem prodsWellTyped_mono_bound {ntSig loopSig : List Type}
    {ntT : NTTypeMap Tok ntSig} {lpT : LoopTypeMap Tok loopSig}
    {r : Type} {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {vars : List (VarProd ntSig loopSig arr r)} {b1 b2 : Tp Tok}
    (hLe : TpLe b1 b2) (hP : ProdsWellTyped ntT lpT terms vars b1) :
    ProdsWellTyped ntT lpT terms vars b2 :=
  { termsNodup := hP.termsNodup
    termsValid := fun tp hM => ⟨(hP.termsValid tp hM).1, tpLe_trans (hP.termsValid tp hM).2 hLe⟩
    varsValid := fun vp hM => ⟨(hP.varsValid vp hM).1, tpLe_trans (hP.varsValid vp hM).2 hLe⟩
    termsVarsDisj := hP.termsVarsDisj
    varsPairwiseDisj := hP.varsPairwiseDisj }

theorem prodsWellTyped_empty {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    {r : Type} (bound : Tp Tok) :
    ProdsWellTyped (arr := arr) (Payload := Payload) (r := r) ntT lpT [] [] bound :=
  { termsNodup := List.nodup_nil
    termsValid := fun _ h => by cases h
    varsValid := fun _ h => by cases h
    termsVarsDisj := fun _ h => by cases h
    varsPairwiseDisj := List.Pairwise.nil }

theorem prodsWellTyped_rename {s1 s2 l1 l2 : List Type}
    (rN : Ren s1 s2) (rL : Ren l1 l2)
    (ntT1 : NTTypeMap Tok s1) (lpT1 : LoopTypeMap Tok l1)
    (ntT2 : NTTypeMap Tok s2) (lpT2 : LoopTypeMap Tok l2)
    (hN : ∀ {r} (nid : Idx s1 r), TpEquiv (ntT2.get (rN nid)) (ntT1.get nid))
    (hL : ∀ {acc} (lid : Idx l1 acc), TpEquiv (lpT2.get (rL lid)) (lpT1.get lid))
    {r : Type} {terms : List (TermProd s1 l1 arr Tok Payload r)}
    {vars : List (VarProd s1 l1 arr r)} {b1 b2 : Tp Tok}
    (hB : TpLe b1 b2) (hP : ProdsWellTyped ntT1 lpT1 terms vars b1) :
    ProdsWellTyped ntT2 lpT2
      (terms.map (TermProd.rename rN rL)) (vars.map (VarProd.rename rN rL)) b2 := by
  refine { termsNodup := ?_, termsValid := ?_, varsValid := ?_, termsVarsDisj := ?_, varsPairwiseDisj := ?_ }
  · have hEq : (terms.map (TermProd.rename rN rL)).map (·.tok) = terms.map (·.tok) := by
      rw [List.map_map]; rfl
    rw [hEq]; exact hP.termsNodup
  · intro tp hM
    rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
    have ⟨hV0, hLe0⟩ := hP.termsValid tp0 hM0
    have ⟨hV1, hE1⟩ := seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL tp0.seq (tpEquiv_refl _) hV0
    exact ⟨hV1, tpLe_trans hE1.1 (tpLe_trans hLe0 hB)⟩
  · intro vp hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    have ⟨hV0, hLe0⟩ := hP.varsValid vp0 hM0
    have ⟨hV1, hE1⟩ := seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL vp0.seq (hN vp0.varId) hV0
    exact ⟨hV1, tpLe_trans hE1.1 (tpLe_trans hLe0 hB)⟩
  · intro tp hMt vp hMv
    rcases List.mem_map.mp hMt with ⟨tp0, hMt0, rfl⟩
    rcases List.mem_map.mp hMv with ⟨vp0, hMv0, rfl⟩
    dsimp only [TermProd.rename, VarProd.rename]
    cases h : TokSet.mem tp0.tok (ntT2.get (rN vp0.varId)).first with
    | false => rfl
    | true =>
      have h1 := (hN vp0.varId).1.first tp0.tok h
      rw [hP.termsVarsDisj tp0 hMt0 vp0 hMv0] at h1; cases h1
  · exact List.pairwise_map.mpr (hP.varsPairwiseDisj.imp fun hDisj t h1 h2 =>
      hDisj t ((hN _).1.first t h1) ((hN _).1.first t h2))

/-- Well-typedness of every NT and every loop in an `OpenState`. -/
structure StateTyped (st : OpenState arr Tok Payload)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig) : Prop where
  ntsTyped : ∀ {r} (nid : Idx st.ntSig r),
    ((HList.lookup nid st.nts).eps.isSome = true → (ntT.get nid).nullable = true) ∧
    ProdsWellTyped ntT lpT (HList.lookup nid st.nts).terms (HList.lookup nid st.nts).vars (ntT.get nid)
  loopsTyped : ∀ {acc} (lid : Idx st.loopSig acc),
    ProdsWellTyped ntT lpT (HList.lookup lid st.loops).terms (HList.lookup lid st.loops).vars (lpT.get lid)

theorem freshNT_stateTyped
    (st : OpenState arr Tok Payload) (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    (hSt : StateTyped st ntT lpT)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α) (tpNew : Tp Tok)
    (hEps : defNT.eps.isSome = true → tpNew.nullable = true)
    (hProds : ProdsWellTyped ntT lpT defNT.terms defNT.vars tpNew) :
    StateTyped (DGNFNorm.freshNT st defNT).st (ntT.weaken tpNew) lpT := by
  have hN : ∀ {r} (nid : Idx st.ntSig r), TpEquiv ((ntT.weaken (α := α) tpNew).get (.there nid)) (ntT.get nid) :=
    fun {_} nid => tpEquiv_refl (ntT.get nid)
  have hL : ∀ {acc} (lid : Idx st.loopSig acc), TpEquiv (lpT.get lid) (lpT.get lid) :=
    fun {_} lid => tpEquiv_refl (lpT.get lid)
  refine { ntsTyped := ?_, loopsTyped := ?_ }
  · intro r nid
    cases nid with
    | here =>
      simp only [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, NTTypeMap.weaken]
      exact ⟨hEps, prodsWellTyped_rename Ren.weaken Ren.id ntT lpT (ntT.weaken tpNew) lpT hN hL (tpLe_refl _) hProds⟩
    | there nid' =>
      simp only [DGNFNorm.freshNT, lookup_there, lookup_hlist_map, OpenNTDef.rename, NTTypeMap.weaken]
      exact ⟨(hSt.ntsTyped nid').1,
             prodsWellTyped_rename Ren.weaken Ren.id ntT lpT (ntT.weaken tpNew) lpT hN hL (tpLe_refl _) (hSt.ntsTyped nid').2⟩
  · intro acc lid
    have hGo : ∀ (d : OpenLoopDef (α :: st.ntSig) st.loopSig arr Tok Payload acc)
        (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
        d = d0.rename Ren.weaken Ren.id →
        ProdsWellTyped ntT lpT d0.terms d0.vars (lpT.get lid) →
        ProdsWellTyped (ntT.weaken tpNew) lpT d.terms d.vars (lpT.get lid) := by
      intro d d0 hd h0
      subst hd
      exact prodsWellTyped_rename Ren.weaken Ren.id ntT lpT (ntT.weaken tpNew) lpT hN hL (tpLe_refl _) h0
    exact hGo _ (HList.lookup lid st.loops) (lookup_hlist_map _ lid st.loops) (hSt.loopsTyped lid)

theorem freshLoop_stateTyped
    (st : OpenState arr Tok Payload) (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    (hSt : StateTyped st ntT lpT)
    {acc : Type} (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc) (tpB : Tp Tok)
    (hProds : ProdsWellTyped ntT lpT defLoop.terms defLoop.vars tpB) :
    StateTyped (freshLoopState st defLoop) ntT (lpT.weaken tpB) := by
  have hN : ∀ {r} (nid : Idx st.ntSig r), TpEquiv (ntT.get nid) (ntT.get nid) :=
    fun {_} nid => tpEquiv_refl (ntT.get nid)
  have hL : ∀ {acc'} (lid : Idx st.loopSig acc'), TpEquiv ((lpT.weaken (acc := acc) tpB).get (.there lid)) (lpT.get lid) :=
    fun {_} lid => tpEquiv_refl (lpT.get lid)
  refine { ntsTyped := ?_, loopsTyped := ?_ }
  · intro r nid
    simp only [freshLoopState, lookup_hlist_map, OpenNTDef.rename]
    exact ⟨(hSt.ntsTyped nid).1,
           prodsWellTyped_rename Ren.id Ren.weaken ntT lpT ntT (lpT.weaken tpB) hN hL (tpLe_refl _) (hSt.ntsTyped nid).2⟩
  · intro acc' lid
    cases lid with
    | here =>
      simp only [freshLoopState, lookup_here, OpenLoopDef.rename, LoopTypeMap.weaken]
      exact prodsWellTyped_rename Ren.id Ren.weaken ntT lpT ntT (lpT.weaken tpB) hN hL (tpLe_refl _) hProds
    | there lid' =>
      have hGo : ∀ (d : OpenLoopDef st.ntSig (acc :: st.loopSig) arr Tok Payload acc')
          (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc'),
          d = d0.rename Ren.id Ren.weaken →
          ProdsWellTyped ntT lpT d0.terms d0.vars (lpT.get lid') →
          ProdsWellTyped ntT (lpT.weaken tpB) d.terms d.vars (lpT.get lid') := by
        intro d d0 hd h0
        subst hd
        exact prodsWellTyped_rename Ren.id Ren.weaken ntT lpT ntT (lpT.weaken tpB) hN hL (tpLe_refl _) h0
      exact hGo _ (HList.lookup lid' st.loops) (lookup_hlist_map _ lid' st.loops) (hSt.loopsTyped lid')

-- ---------------------------------------------------------------------------
-- 3. Preservation across `expandVars` and `eliminatePlaceholders`
-- ---------------------------------------------------------------------------

theorem list_nodup_append_of_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hDisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun a ha _ hb hEq => hDisj a ha (hEq ▸ hb)⟩

/-- Helper characterizing `expandVars` on `ProdsWellTyped` when every bound NT has `vars = []`. -/
private theorem expandVars_wellTyped [Action arr]
    {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    (boundIds : List Nat)
    (hBoundTyped : ∀ {r} (nid : Idx ntSig r), boundIds.contains nid.toNat = true →
      (HList.lookup nid nts).vars = [] ∧
      ((HList.lookup nid nts).eps.isSome = true → (ntT.get nid).nullable = true) ∧
      ProdsWellTyped ntT lpT (HList.lookup nid nts).terms [] (ntT.get nid)) :
    {r : Type} → (vars : List (VarProd ntSig loopSig arr r)) → {bound : Tp Tok} →
    (∀ vp ∈ vars, seqValid ntT lpT (ntT.get vp.varId) vp.seq ∧
                  TpLe (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq) bound) →
    List.Pairwise
      (fun vp1 vp2 => ∀ t, TokSet.mem t (ntT.get vp1.varId).first = true →
                           TokSet.mem t (ntT.get vp2.varId).first = true → False) vars →
    let res := DGNFNorm.expandVars nts boundIds vars
    (res.1.map (·.tok)).Nodup ∧
    (∀ tp ∈ res.1,
      seqValid ntT lpT (Tp.tTok tp.tok) tp.seq ∧
      TpLe (seqEndTp ntT lpT (Tp.tTok tp.tok) tp.seq) bound ∧
      ∃ vp ∈ vars, boundIds.contains vp.varId.toNat = true ∧
        TokSet.mem tp.tok (ntT.get vp.varId).first = true) ∧
    (∀ vp' ∈ res.2.1, vp' ∈ vars ∧ boundIds.contains vp'.varId.toNat = false) ∧
    (∀ tp ∈ res.1, ∀ vp' ∈ res.2.1, TokSet.mem tp.tok (ntT.get vp'.varId).first = false) ∧
    List.Pairwise
      (fun vp1 vp2 => ∀ t, TokSet.mem t (ntT.get vp1.varId).first = true →
                           TokSet.mem t (ntT.get vp2.varId).first = true → False) res.2.1 ∧
    (res.2.2.isSome = true → bound.nullable = true)
  | _, [], _, _, _ => by
    simp only [DGNFNorm.expandVars]
    exact ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
           (fun _ h => by cases h), List.Pairwise.nil, (fun h => by cases h)⟩
  | _, vp :: rest, bound, hVarsValid, hPairwise => by
    have ⟨hVpRest, hRestPw⟩ := List.pairwise_cons.mp hPairwise
    have hRestValid : ∀ vp' ∈ rest, seqValid ntT lpT (ntT.get vp'.varId) vp'.seq ∧
        TpLe (seqEndTp ntT lpT (ntT.get vp'.varId) vp'.seq) bound :=
      fun vp' hm => hVarsValid vp' (List.Mem.tail _ hm)
    have ⟨hAccNodup, hAccT, hAccV, hAccTV, hAccVPw, hAccEps⟩ :=
      expandVars_wellTyped nts ntT lpT boundIds hBoundTyped rest hRestValid hRestPw
    have ⟨hVpValid, hVpLe⟩ := hVarsValid vp (List.Mem.head _)
    unfold DGNFNorm.expandVars; dsimp only
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      refine ⟨hAccNodup, ?_, ?_, ?_, ?_, hAccEps⟩
      · intro tp hM
        rcases hAccT tp hM with ⟨hV, hL, vp0, hM0, hC0, hF0⟩
        exact ⟨hV, hL, vp0, List.Mem.tail _ hM0, hC0, hF0⟩
      · intro vp' hM
        cases hM with
        | head => exact ⟨List.Mem.head _, hB⟩
        | tail _ hIn =>
          have ⟨h1, h2⟩ := hAccV vp' hIn
          exact ⟨List.Mem.tail _ h1, h2⟩
      · intro tp hMt vp' hMv
        cases hMv with
        | head =>
          rcases hAccT tp hMt with ⟨_, _, vp0, hM0, _, hF0⟩
          cases hMem : TokSet.mem tp.tok (ntT.get vp.varId).first with
          | false => rfl
          | true => exact False.elim (hVpRest vp0 hM0 tp.tok hMem hF0)
        | tail _ hIn => exact hAccTV tp hMt vp' hIn
      · exact List.pairwise_cons.mpr ⟨fun vp' hMv => hVpRest vp' (hAccV vp' hMv).1, hAccVPw⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ⟨hAlphaVarsNil, hAlphaEps, hAlphaProds⟩ := hBoundTyped vp.varId hB
      have hNewVarsNil : ((HList.lookup vp.varId nts).vars.map fun av =>
          (⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩ : VarProd _ _ _ _)) = [] := by
        rw [hAlphaVarsNil]; rfl
      rw [hNewVarsNil, List.nil_append]
      let newTerms := (HList.lookup vp.varId nts).terms.map fun tp0 =>
        (⟨tp0.tok, NTSeq.append tp0.seq vp.seq⟩ : TermProd _ _ _ _ _ _)
      have hNewNodup : (newTerms.map (·.tok)).Nodup := by
        have hEq : newTerms.map (·.tok) = (HList.lookup vp.varId nts).terms.map (·.tok) := by
          dsimp only [newTerms]; rw [List.map_map]; rfl
        rw [hEq]; exact hAlphaProds.termsNodup
      have hNewInFirst : ∀ tp ∈ newTerms, TokSet.mem tp.tok (ntT.get vp.varId).first = true := by
        intro tp hM
        rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
        exact prodsWellTyped_term_mem_first hAlphaProds hM0
      refine ⟨?_, ?_, ?_, ?_, hAccVPw, ?_⟩
      · rw [List.map_append]
        apply list_nodup_append_of_disj hNewNodup hAccNodup
        intro tok hInNew hInAcc
        rcases List.mem_map.mp hInNew with ⟨tpN, hMtN, rfl⟩
        rcases List.mem_map.mp hInAcc with ⟨tpA, hMtA, hEqTok⟩
        rcases hAccT tpA hMtA with ⟨_, _, vp0, hM0, _, hF0⟩
        rw [hEqTok] at hF0
        exact hVpRest vp0 hM0 tpN.tok (hNewInFirst tpN hMtN) hF0
      · intro tp hM
        rcases List.mem_append.mp hM with hInNew | hInAcc
        · rcases List.mem_map.mp hInNew with ⟨tp0, hM0, rfl⟩
          have ⟨hV0, hLe0⟩ := hAlphaProds.termsValid tp0 hM0
          have ⟨hVSeq, hLeSeq⟩ := seqValid_of_le ntT lpT vp.seq hLe0 hVpValid
          have ⟨hVApp, hEqApp⟩ := seqValid_append ntT lpT tp0.seq vp.seq hV0 hVSeq
          refine ⟨hVApp, ?_, vp, List.Mem.head _, hB, prodsWellTyped_term_mem_first hAlphaProds hM0⟩
          rw [hEqApp]
          exact tpLe_trans hLeSeq hVpLe
        · rcases hAccT tp hInAcc with ⟨hV, hL, vp0, hM0, hC0, hF0⟩
          exact ⟨hV, hL, vp0, List.Mem.tail _ hM0, hC0, hF0⟩
      · intro vp' hM
        have ⟨h1, h2⟩ := hAccV vp' hM
        exact ⟨List.Mem.tail _ h1, h2⟩
      · intro tp hMt vp' hMv
        rcases List.mem_append.mp hMt with hInNew | hInAcc
        · cases hMem : TokSet.mem tp.tok (ntT.get vp'.varId).first with
          | false => rfl
          | true =>
            exact False.elim (hVpRest vp' (hAccV vp' hMv).1 tp.tok (hNewInFirst tp hInNew) hMem)
        · exact hAccTV tp hInAcc vp' hMv
      · intro hEps
        rw [option_orElse_isSome] at hEps
        rcases hEps with hNewE | hOldE
        · cases hAE : (HList.lookup vp.varId nts).eps with
          | none => simp [hAE] at hNewE
          | some _ =>
            have hAN : (ntT.get vp.varId).nullable = true := hAlphaEps (by simp [hAE])
            cases hPM : vp.seq.extractPureMap with
            | none => simp [hAE, hPM] at hNewE
            | some _ =>
              have hSeqNull : ∀ {x y : Type} (s : NTSeq ntSig loopSig arr x y) (p : Tp Tok),
                  s.extractPureMap.isSome = true → seqEndTp ntT lpT p s = p := by
                intro x y s p hP
                induction s with
                | nil => rfl
                | map _ rest ih =>
                  have hR : rest.extractPureMap.isSome = true := by
                    unfold NTSeq.extractPureMap at hP
                    cases hr : rest.extractPureMap with
                    | none => simp [hr] at hP
                    | some _ => rfl
                  exact ih hR
                | cons _ _ => simp [NTSeq.extractPureMap] at hP
                | loop _ _ => simp [NTSeq.extractPureMap] at hP
              have hEndEq := hSeqNull vp.seq (ntT.get vp.varId) (by simp [hPM])
              rw [hEndEq] at hVpLe
              exact hVpLe.null hAN
        · exact hAccEps hOldE

private theorem substNTDef_wellTyped [Action arr]
    {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    (boundIds : List Nat)
    (hBoundTyped : ∀ {r} (nid : Idx ntSig r), boundIds.contains nid.toNat = true →
      (HList.lookup nid nts).vars = [] ∧
      ((HList.lookup nid nts).eps.isSome = true → (ntT.get nid).nullable = true) ∧
      ProdsWellTyped ntT lpT (HList.lookup nid nts).terms [] (ntT.get nid))
    {r : Type} (d : OpenNTDef ntSig loopSig arr Tok Payload r) (bound : Tp Tok)
    (hEps : d.eps.isSome = true → bound.nullable = true)
    (hP : ProdsWellTyped ntT lpT d.terms d.vars bound) :
    let d' := DGNFNorm.substNTDef nts boundIds d
    (d'.eps.isSome = true → bound.nullable = true) ∧
    ProdsWellTyped ntT lpT d'.terms d'.vars bound := by
  have ⟨hExNodup, hExT, hExV, hExTV, hExVPw, hExEps⟩ :=
    expandVars_wellTyped nts ntT lpT boundIds hBoundTyped d.vars hP.varsValid hP.varsPairwiseDisj
  dsimp only [DGNFNorm.substNTDef]
  refine ⟨fun hE => ?_, ?_⟩
  · rcases (option_orElse_isSome _ _).mp hE with h1 | h2
    · exact hEps h1
    · exact hExEps h2
  · refine { termsNodup := ?_, termsValid := ?_, varsValid := ?_, termsVarsDisj := ?_, varsPairwiseDisj := hExVPw }
    · rw [List.map_append]
      apply list_nodup_append_of_disj hP.termsNodup hExNodup
      intro tok hIn1 hIn2
      rcases List.mem_map.mp hIn1 with ⟨tp1, hMt1, rfl⟩
      rcases List.mem_map.mp hIn2 with ⟨tp2, hMt2, hEq⟩
      rcases hExT tp2 hMt2 with ⟨_, _, vp0, hMv0, _, hF0⟩
      rw [hEq] at hF0
      rw [hP.termsVarsDisj tp1 hMt1 vp0 hMv0] at hF0; cases hF0
    · intro tp hM
      rcases List.mem_append.mp hM with h1 | h2
      · exact hP.termsValid tp h1
      · have ⟨hV, hL, _⟩ := hExT tp h2; exact ⟨hV, hL⟩
    · intro vp hM
      exact hP.varsValid vp (hExV vp hM).1
    · intro tp hMt vp hMv
      rcases List.mem_append.mp hMt with h1 | h2
      · exact hP.termsVarsDisj tp h1 vp (hExV vp hMv).1
      · exact hExTV tp h2 vp hMv

private theorem substLoopDef_wellTyped [Action arr]
    {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    (boundIds : List Nat)
    (hBoundTyped : ∀ {r} (nid : Idx ntSig r), boundIds.contains nid.toNat = true →
      (HList.lookup nid nts).vars = [] ∧
      ((HList.lookup nid nts).eps.isSome = true → (ntT.get nid).nullable = true) ∧
      ProdsWellTyped ntT lpT (HList.lookup nid nts).terms [] (ntT.get nid))
    {acc : Type} (d : OpenLoopDef ntSig loopSig arr Tok Payload acc) (bound : Tp Tok)
    (hP : ProdsWellTyped ntT lpT d.terms d.vars bound) :
    let d' := DGNFNorm.substLoopDef nts boundIds d
    ProdsWellTyped ntT lpT d'.terms d'.vars bound := by
  have ⟨hExNodup, hExT, hExV, hExTV, hExVPw, _⟩ :=
    expandVars_wellTyped nts ntT lpT boundIds hBoundTyped d.vars hP.varsValid hP.varsPairwiseDisj
  dsimp only [DGNFNorm.substLoopDef]
  refine { termsNodup := ?_, termsValid := ?_, varsValid := ?_, termsVarsDisj := ?_, varsPairwiseDisj := hExVPw }
  · rw [List.map_append]
    apply list_nodup_append_of_disj hP.termsNodup hExNodup
    intro tok hIn1 hIn2
    rcases List.mem_map.mp hIn1 with ⟨tp1, hMt1, rfl⟩
    rcases List.mem_map.mp hIn2 with ⟨tp2, hMt2, hEq⟩
    rcases hExT tp2 hMt2 with ⟨_, _, vp0, hMv0, _, hF0⟩
    rw [hEq] at hF0
    rw [hP.termsVarsDisj tp1 hMt1 vp0 hMv0] at hF0; cases hF0
  · intro tp hM
    rcases List.mem_append.mp hM with h1 | h2
    · exact hP.termsValid tp h1
    · have ⟨hV, hL, _⟩ := hExT tp h2; exact ⟨hV, hL⟩
  · intro vp hM
    exact hP.varsValid vp (hExV vp hM).1
  · intro tp hMt vp hMv
    rcases List.mem_append.mp hMt with h1 | h2
    · exact hP.termsVarsDisj tp h1 vp (hExV vp hMv).1
    · exact hExTV tp h2 vp hMv

-- ---------------------------------------------------------------------------
-- 4. Typed Normalization Invariant (`norm_typed`)
-- ---------------------------------------------------------------------------

def EnvTyped (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx) : Prop :=
  ∀ {α : Type} (i : Idx ctx α),
    match HList.lookup i env with
    | .envFix alpha =>
        ph.get alpha = true ∧
        TpEquiv (ntT.get alpha) (CtxTp.lookup i Γ) ∧
        (CtxTp.lookup i Γ).guarded = false
    | .envLet nid =>
        ph.get nid = false ∧
        TpEquiv (ntT.get nid) (CtxTp.lookup i Γ) ∧
        ((CtxTp.lookup i Γ).guarded = true → (HList.lookup nid st.nts).vars = [])

structure NormTypedPostData
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    {α : Type} (tp : Tp Tok)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    (k : Nat) (ph' : NTPred res.st.ntSig)
    (ntT' : NTTypeMap Tok res.st.ntSig) (lpT' : LoopTypeMap Tok res.st.loopSig) : Prop where
  hShift          : ShiftRen k res.ren
  hTyped          : StateTyped res.st ntT' lpT'
  phPres          : ∀ {r} (nid : Idx st.ntSig r), ph'.get (res.ren nid) = ph.get nid
  ntTpPres        : ∀ {r} (nid : Idx st.ntSig r), TpEquiv (ntT'.get (res.ren nid)) (ntT.get nid)
  ntVarsEmptyPres : ∀ {r} (nid : Idx st.ntSig r),
    (HList.lookup nid st.nts).vars = [] → (HList.lookup (res.ren nid) res.st.nts).vars = []
  valNotPh        : ph'.get res.val = false
  valTpEquiv      : TpEquiv (ntT'.get res.val) tp
  valGuarded      : tp.guarded = true → (HList.lookup res.val res.st.nts).vars = []

def NormTypedPost
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    {α : Type} (tp : Tp Tok)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)) : Prop :=
  ∃ (k : Nat) (ph' : NTPred res.st.ntSig)
    (ntT' : NTTypeMap Tok res.st.ntSig) (lpT' : LoopTypeMap Tok res.st.loopSig),
    NormTypedPostData st ph ntT lpT tp res k ph' ntT' lpT'

structure NormRecTypedPostData
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    {recs : List Type} (tps : CtxTp Tok recs)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs))
    (k : Nat) (ph' : NTPred res.st.ntSig)
    (ntT' : NTTypeMap Tok res.st.ntSig) (lpT' : LoopTypeMap Tok res.st.loopSig) : Prop where
  hShift          : ShiftRen k res.ren
  hTyped          : StateTyped res.st ntT' lpT'
  phPres          : ∀ {r} (nid : Idx st.ntSig r), ph'.get (res.ren nid) = ph.get nid
  ntTpPres        : ∀ {r} (nid : Idx st.ntSig r), TpEquiv (ntT'.get (res.ren nid)) (ntT.get nid)
  ntVarsEmptyPres : ∀ {r} (nid : Idx st.ntSig r),
    (HList.lookup nid st.nts).vars = [] → (HList.lookup (res.ren nid) res.st.nts).vars = []
  valNotPh        : ∀ {α} (i : Idx recs α), ph'.get (HList.lookup i res.val) = false
  valTpEquiv      : ∀ {α} (i : Idx recs α), TpEquiv (ntT'.get (HList.lookup i res.val)) (CtxTp.lookup i tps)
  valGuarded      : ∀ {α} (i : Idx recs α), (CtxTp.lookup i tps).guarded = true →
    (HList.lookup (HList.lookup i res.val) res.st.nts).vars = []

def NormRecTypedPost
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    {recs : List Type} (tps : CtxTp Tok recs)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs)) : Prop :=
  ∃ (k : Nat) (ph' : NTPred res.st.ntSig)
    (ntT' : NTTypeMap Tok res.st.ntSig) (lpT' : LoopTypeMap Tok res.st.loopSig),
    NormRecTypedPostData st ph ntT lpT tps res k ph' ntT' lpT'

private theorem envTyped_lift
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {tp : Tp Tok}
    {res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)}
    {k : Nat} {ph' : NTPred res.st.ntSig}
    {ntT' : NTTypeMap Tok res.st.ntSig} {lpT' : LoopTypeMap Tok res.st.loopSig}
    (hEnv : EnvTyped st ph ntT Γ env)
    (hPost : NormTypedPostData st ph ntT lpT tp res k ph' ntT' lpT') :
    EnvTyped res.st ph' ntT' Γ (HList.map (EnvBind.rename res.ren) env) := by
  intro β idx
  rw [lookup_hlist_map]
  have hI := hEnv idx
  cases hLk : HList.lookup idx env with
  | envFix alpha =>
    rw [hLk] at hI
    exact ⟨(hPost.phPres alpha).trans hI.1, tpEquiv_trans (hPost.ntTpPres alpha) hI.2.1, hI.2.2⟩
  | envLet nid =>
    rw [hLk] at hI
    exact ⟨(hPost.phPres nid).trans hI.1, tpEquiv_trans (hPost.ntTpPres nid) hI.2.1,
           fun hG => hPost.ntVarsEmptyPres nid (hI.2.2 hG)⟩

-- `allocNTTypeMap` for `allocPlaceholders`

private def allocNTTypeMap (st : OpenState arr Tok Payload) (ntT : NTTypeMap Tok st.ntSig) :
    {recs : List Type} → CtxTp Tok recs → NTTypeMap Tok (DGNFNorm.allocPlaceholders st recs).st.ntSig
  | [], .nil => ntT
  | α :: _, .cons tp tps =>
    allocNTTypeMap (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st (ntT.weaken tp) tps

omit [DecidableEq Tok] in
private theorem allocNTTypeMap_ren (st : OpenState arr Tok Payload) (ntT : NTTypeMap Tok st.ntSig) :
    {recs : List Type} → (tps : CtxTp Tok recs) → {r : Type} → (nid : Idx st.ntSig r) →
    (allocNTTypeMap st ntT tps).get ((DGNFNorm.allocPlaceholders st recs).ren nid) = ntT.get nid
  | [], .nil, _, _ => rfl
  | α :: _, .cons tp tps, _, nid => by
    simp only [allocNTTypeMap, DGNFNorm.allocPlaceholders, Ren.comp]
    exact allocNTTypeMap_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (ntT.weaken tp) tps (.there nid)

omit [DecidableEq Tok] in
private theorem allocNTTypeMap_val (st : OpenState arr Tok Payload) (ntT : NTTypeMap Tok st.ntSig) :
    {recs : List Type} → (tps : CtxTp Tok recs) → {α : Type} → (i : Idx recs α) →
    (allocNTTypeMap st ntT tps).get (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val) =
    CtxTp.lookup i tps
  | α :: _, .cons tp tps, _, .here => by
    simp only [allocNTTypeMap, DGNFNorm.allocPlaceholders, lookup_here, CtxTp.lookup]
    exact allocNTTypeMap_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (ntT.weaken tp) tps .here
  | α :: _, .cons tp tps, _, .there i' => by
    simp only [allocNTTypeMap, DGNFNorm.allocPlaceholders, lookup_there, CtxTp.lookup]
    exact allocNTTypeMap_val (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (ntT.weaken tp) tps i'

private def allocLoopTypeMap (st : OpenState arr Tok Payload) (lpT : LoopTypeMap Tok st.loopSig) :
    (recs : List Type) → LoopTypeMap Tok (DGNFNorm.allocPlaceholders st recs).st.loopSig
  | [] => lpT
  | α :: rest =>
    allocLoopTypeMap (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st lpT rest

private theorem allocPlaceholders_stateTyped
    {st : OpenState arr Tok Payload} {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ntT lpT) :
    {recs : List Type} → (tps : CtxTp Tok recs) →
    StateTyped (DGNFNorm.allocPlaceholders st recs).st (allocNTTypeMap st ntT tps) (allocLoopTypeMap st lpT recs)
  | [], .nil => hSt
  | α :: _, .cons tp tps => by
    simp only [DGNFNorm.allocPlaceholders, allocNTTypeMap, allocLoopTypeMap]
    have hStep := freshNT_stateTyped st ntT lpT hSt (OpenNTDef.empty (r := α)) tp
      (fun h => by simp [OpenNTDef.empty] at h) (prodsWellTyped_empty ntT lpT tp)
    exact allocPlaceholders_stateTyped hStep tps

/-- Helper: appending a suffix `sfx` to every `TermProd` and `VarProd` of a well-typed NT. -/
private theorem prodsWellTyped_append_suffix [Action arr]
    {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    {r r' : Type} {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {vars : List (VarProd ntSig loopSig arr r)} {b1 b2 : Tp Tok}
    (hP : ProdsWellTyped ntT lpT terms vars b1)
    (sfx : NTSeq ntSig loopSig arr r r')
    (hSfxV : seqValid ntT lpT b1 sfx)
    (hSfxLe : TpLe (seqEndTp ntT lpT b1 sfx) b2) :
    ProdsWellTyped ntT lpT
      (terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq sfx⟩)
      (vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq sfx⟩)
      b2 := by
  refine { termsNodup := ?_, termsValid := ?_, varsValid := ?_, termsVarsDisj := ?_, varsPairwiseDisj := ?_ }
  · have hEq : (terms.map fun tp => (⟨tp.tok, NTSeq.append tp.seq sfx⟩ : TermProd _ _ _ _ _ _)).map (·.tok) =
        terms.map (·.tok) := by rw [List.map_map]; rfl
    rw [hEq]; exact hP.termsNodup
  · intro tp hM
    rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
    have ⟨hV0, hLe0⟩ := hP.termsValid tp0 hM0
    have ⟨hVS, hLeS⟩ := seqValid_of_le ntT lpT sfx hLe0 hSfxV
    have ⟨hVA, hEqA⟩ := seqValid_append ntT lpT tp0.seq sfx hV0 hVS
    exact ⟨hVA, by rw [hEqA]; exact tpLe_trans hLeS hSfxLe⟩
  · intro vp hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    have ⟨hV0, hLe0⟩ := hP.varsValid vp0 hM0
    have ⟨hVS, hLeS⟩ := seqValid_of_le ntT lpT sfx hLe0 hSfxV
    have ⟨hVA, hEqA⟩ := seqValid_append ntT lpT vp0.seq sfx hV0 hVS
    exact ⟨hVA, by rw [hEqA]; exact tpLe_trans hLeS hSfxLe⟩
  · intro tp hMt vp hMv
    rcases List.mem_map.mp hMt with ⟨tp0, hMt0, rfl⟩
    rcases List.mem_map.mp hMv with ⟨vp0, hMv0, rfl⟩
    exact hP.termsVarsDisj tp0 hMt0 vp0 hMv0
  · exact List.pairwise_map.mpr (hP.varsPairwiseDisj.imp fun hDisj => hDisj)

mutual
/-- Typed normalization preservation (`flap` Lemma C / Appendix C):
    normalizing any `AnnChecked` grammar preserves `StateTyped` (pairwise distinct head tokens
    and valid separable `NTSeq`s on every NT and loop). -/
theorem norm_typed [Action arr] :
    {ctx : List Type} → {Γ : CtxTp Tok ctx} →
    {α : Type} → {g : Grammar arr Tok Payload ctx α} →
    {a : AnnGrammar arr Tok Payload ctx α} →
    AnnChecked Γ g a →
    (st : OpenState arr Tok Payload) → (ph : NTPred st.ntSig) →
    (ntT : NTTypeMap Tok st.ntSig) → (lpT : LoopTypeMap Tok st.loopSig) →
    (env : NormEnv st.ntSig ctx) →
    StateTyped st ntT lpT → EnvTyped st ph ntT Γ env →
    NormTypedPost st ph ntT lpT a.tp (DGNFNorm.norm st env a)
  | _, _, _, _, _, .eps (v := v), st, ph, ntT, lpT, _, hSt, _ => by
    let defE : OpenNTDef st.ntSig st.loopSig arr Tok Payload _ := ⟨none, [], [], some v⟩
    exact ⟨1, ph.weaken false, ntT.weaken Tp.tEps, lpT,
      { hShift := shiftRen_weaken
        hTyped := freshNT_stateTyped st ntT lpT hSt defE Tp.tEps (fun _ => rfl) (prodsWellTyped_empty ntT lpT _)
        phPres := fun _ => rfl
        ntTpPres := fun _ => tpEquiv_refl _
        ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defE nid hE
        valNotPh := rfl
        valTpEquiv := tpEquiv_refl _
        valGuarded := fun _ => rfl }⟩
  | _, _, _, _, _, .tok (t := t), st, ph, ntT, lpT, _, hSt, _ => by
    let defT : OpenNTDef st.ntSig st.loopSig arr Tok Payload (Payload t) := ⟨none, [⟨t, .nil⟩], [], none⟩
    have hProds : ProdsWellTyped ntT lpT defT.terms defT.vars (Tp.tTok t) :=
      { termsNodup := by simp [defT]
        termsValid := fun tp hM => by
          simp only [defT, List.mem_singleton] at hM; subst hM
          exact ⟨trivial, tpLe_refl _⟩
        varsValid := fun _ h => by cases h
        termsVarsDisj := fun _ _ _ h => by cases h
        varsPairwiseDisj := List.Pairwise.nil }
    exact ⟨1, ph.weaken false, ntT.weaken (Tp.tTok t), lpT,
      { hShift := shiftRen_weaken
        hTyped := freshNT_stateTyped st ntT lpT hSt defT (Tp.tTok t) (fun h => by cases h) hProds
        phPres := fun _ => rfl
        ntTpPres := fun _ => tpEquiv_refl _
        ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defT nid hE
        valNotPh := rfl
        valTpEquiv := tpEquiv_refl _
        valGuarded := fun _ => rfl }⟩
  | _, _, α, _, _, .bot, st, ph, ntT, lpT, _, hSt, _ => by
    let defB : OpenNTDef st.ntSig st.loopSig arr Tok Payload α := OpenNTDef.empty
    exact ⟨1, ph.weaken false, ntT.weaken Tp.tBot, lpT,
      { hShift := shiftRen_weaken
        hTyped := freshNT_stateTyped st ntT lpT hSt defB Tp.tBot
          (fun h => by simp [defB, OpenNTDef.empty] at h) (prodsWellTyped_empty ntT lpT _)
        phPres := fun _ => rfl
        ntTpPres := fun _ => tpEquiv_refl _
        ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defB nid hE
        valNotPh := rfl
        valTpEquiv := tpEquiv_refl _
        valGuarded := fun _ => rfl }⟩
  | _, Γ, _, _, _, .map (f := f) (a := a) hG, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let s1 := DGNFNorm.norm st env a
    rcases norm_typed hG st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    let d1 := HList.lookup s1.val s1.st.nts
    let def2 : OpenNTDef s1.st.ntSig s1.st.loopSig arr Tok Payload _ :=
      ⟨d1.label,
       d1.terms.map fun p => ⟨p.tok, NTSeq.append p.seq (.map f .nil)⟩,
       d1.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map f .nil)⟩,
       d1.eps.map (Action.actComp f)⟩
    have hP2 := prodsWellTyped_append_suffix ntT1 lpT1 (h1.hTyped.ntsTyped s1.val).2
      (.map f .nil) trivial h1.valTpEquiv.1
    exact ⟨k1 + 1, ph1.weaken false, ntT1.weaken a.tp, lpT1,
      { hShift := shiftRen_comp h1.hShift shiftRen_weaken
        hTyped := freshNT_stateTyped s1.st ntT1 lpT1 h1.hTyped def2 a.tp
          (fun hE => by
            simp only [def2, Option.isSome_map] at hE
            exact h1.valTpEquiv.1.null ((h1.hTyped.ntsTyped s1.val).1 hE))
          hP2
        phPres := fun nid => h1.phPres nid
        ntTpPres := fun nid => h1.ntTpPres nid
        ntVarsEmptyPres := fun nid hE =>
          freshNT_ntVarsEmpty_pres s1.st def2 (s1.ren nid) (h1.ntVarsEmptyPres nid hE)
        valNotPh := rfl
        valTpEquiv := tpEquiv_refl _
        valGuarded := fun hGu => by
          simp [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, h1.valGuarded hGu] }⟩
  | _, Γ, _, _, _, .seq (α := α1) (β := β1) (a1 := a1) (a2 := a2) h1Ann h2Ann hSep, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm]
    cases hEmp : Tp.isEmptyType a1.tp || Tp.isEmptyType a2.tp with
    | true =>
      simp only [↓reduceIte]
      let defB : OpenNTDef st.ntSig st.loopSig arr Tok Payload (α1 × β1) := OpenNTDef.empty
      exact ⟨1, ph.weaken false, ntT.weaken (Tp.tConcat a1.tp a2.tp), lpT,
        { hShift := shiftRen_weaken
          hTyped := freshNT_stateTyped st ntT lpT hSt defB (Tp.tConcat a1.tp a2.tp)
            (fun h => by simp [defB, OpenNTDef.empty] at h) (prodsWellTyped_empty ntT lpT _)
          phPres := fun _ => rfl
          ntTpPres := fun _ => tpEquiv_refl _
          ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defB nid hE
          valNotPh := rfl
          valTpEquiv := tpEquiv_refl _
          valGuarded := fun _ => rfl }⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hEmp1 : Tp.isEmptyType a1.tp = false := by
        cases h : Tp.isEmptyType a1.tp <;> simp [h] at hEmp ⊢
      have hEmp2 : Tp.isEmptyType a2.tp = false := by
        cases h : Tp.isEmptyType a2.tp <;> simp [h] at hEmp ⊢
      let s1 := DGNFNorm.norm st env a1
      rcases norm_typed h1Ann st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
      let env1 := HList.map (EnvBind.rename s1.ren) env
      let s2 := DGNFNorm.norm s1.st env1 a2
      rcases norm_typed h2Ann s1.st ph1 ntT1 lpT1 env1 h1.hTyped (envTyped_lift hEnv h1) with
        ⟨k2, ph2, ntT2, lpT2, h2⟩
      let n1 := s2.ren s1.val
      let n2 := s2.val
      let d1 := HList.lookup n1 s2.st.nts
      let def3 : OpenNTDef s2.st.ntSig s2.st.loopSig arr Tok Payload _ :=
        ⟨d1.label,
         d1.terms.map fun p => ⟨p.tok, NTSeq.append p.seq (.cons n2 .nil)⟩,
         d1.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.cons n2 .nil)⟩,
         none⟩
      have hN1Eq : TpEquiv (ntT2.get n1) a1.tp := tpEquiv_trans (h2.ntTpPres s1.val) h1.valTpEquiv
      have hN2Eq : TpEquiv (ntT2.get n2) a2.tp := h2.valTpEquiv
      have hN2Ne : Tp.isEmptyType (ntT2.get n2) = false := tpLe_not_isEmpty_of_left hN2Eq.2 hEmp2
      have hSep12 : Tp.separable (ntT2.get n1) (ntT2.get n2) = true :=
        tpLe_separable_left hN1Eq.1 (tpLe_separable_right hN2Eq.1 hSep)
      have hP3 := prodsWellTyped_append_suffix ntT2 lpT2 (h2.hTyped.ntsTyped n1).2
        (.cons n2 .nil) ⟨hN2Ne, hSep12, trivial⟩
        (tpLe_tConcat_both hN1Eq.1 hN2Eq.1 hSep)
      exact ⟨(k1 + k2) + 1, ph2.weaken false, ntT2.weaken (Tp.tConcat a1.tp a2.tp), lpT2,
        { hShift := shiftRen_comp (shiftRen_comp h1.hShift h2.hShift) shiftRen_weaken
          hTyped := freshNT_stateTyped s2.st ntT2 lpT2 h2.hTyped def3 (Tp.tConcat a1.tp a2.tp)
            (fun h => by cases h) hP3
          phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
          ntTpPres := fun nid => tpEquiv_trans (h2.ntTpPres (s1.ren nid)) (h1.ntTpPres nid)
          ntVarsEmptyPres := fun nid hE =>
            freshNT_ntVarsEmpty_pres s2.st def3 (s2.ren (s1.ren nid))
              (h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE))
          valNotPh := rfl
          valTpEquiv := tpEquiv_refl _
          valGuarded := fun hGu => by
            have hG1 : a1.tp.guarded = true := by unfold Tp.tConcat at hGu; split at hGu <;> exact hGu
            have hD1 : d1.vars = [] := h2.ntVarsEmptyPres s1.val (h1.valGuarded hG1)
            change ((d1.vars.map _).map _) = []
            rw [hD1]; rfl }⟩
  | _, Γ, _, _, _, .alt (a1 := a1) (a2 := a2) h1Ann h2Ann hApart, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let s1 := DGNFNorm.norm st env a1
    rcases norm_typed h1Ann st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    let env1 := HList.map (EnvBind.rename s1.ren) env
    let s2 := DGNFNorm.norm s1.st env1 a2
    rcases norm_typed h2Ann s1.st ph1 ntT1 lpT1 env1 h1.hTyped (envTyped_lift hEnv h1) with
      ⟨k2, ph2, ntT2, lpT2, h2⟩
    let n1 := s2.ren s1.val
    let n2 := s2.val
    let d1 := HList.lookup n1 s2.st.nts
    let d2 := HList.lookup n2 s2.st.nts
    let def3 : OpenNTDef s2.st.ntSig s2.st.loopSig arr Tok Payload _ :=
      ⟨none, d1.terms ++ d2.terms, d1.vars ++ d2.vars, d1.eps.orElse (fun _ => d2.eps)⟩
    have hN1Eq : TpEquiv (ntT2.get n1) a1.tp := tpEquiv_trans (h2.ntTpPres s1.val) h1.valTpEquiv
    have hN2Eq : TpEquiv (ntT2.get n2) a2.tp := h2.valTpEquiv
    have hP1 : ProdsWellTyped ntT2 lpT2 d1.terms d1.vars a1.tp :=
      prodsWellTyped_mono_bound hN1Eq.1 (h2.hTyped.ntsTyped n1).2
    have hP2 : ProdsWellTyped ntT2 lpT2 d2.terms d2.vars a2.tp :=
      prodsWellTyped_mono_bound hN2Eq.1 (h2.hTyped.ntsTyped n2).2
    have hDisj12 := Tp.apart_disjoint_first hApart
    have hP3 : ProdsWellTyped ntT2 lpT2 def3.terms def3.vars (Tp.tDisj a1.tp a2.tp) := by
      refine { termsNodup := ?_, termsValid := ?_, varsValid := ?_, termsVarsDisj := ?_, varsPairwiseDisj := ?_ }
      · rw [List.map_append]
        apply list_nodup_append_of_disj hP1.termsNodup hP2.termsNodup
        intro tok h1m h2m
        rcases List.mem_map.mp h1m with ⟨tp1, ht1, rfl⟩
        rcases List.mem_map.mp h2m with ⟨tp2, ht2, hEq⟩
        exact hDisj12 tp1.tok ⟨prodsWellTyped_term_mem_first hP1 ht1,
          hEq ▸ prodsWellTyped_term_mem_first hP2 ht2⟩
      · intro tp hM
        rcases List.mem_append.mp hM with h1m | h2m
        · exact ⟨(hP1.termsValid tp h1m).1, tpLe_trans (hP1.termsValid tp h1m).2 (tpLe_tDisj_left _ _)⟩
        · exact ⟨(hP2.termsValid tp h2m).1, tpLe_trans (hP2.termsValid tp h2m).2 (tpLe_tDisj_right _ _)⟩
      · intro vp hM
        rcases List.mem_append.mp hM with h1m | h2m
        · exact ⟨(hP1.varsValid vp h1m).1, tpLe_trans (hP1.varsValid vp h1m).2 (tpLe_tDisj_left _ _)⟩
        · exact ⟨(hP2.varsValid vp h2m).1, tpLe_trans (hP2.varsValid vp h2m).2 (tpLe_tDisj_right _ _)⟩
      · intro tp hMt vp hMv
        rcases List.mem_append.mp hMt with ht1 | ht2 <;> rcases List.mem_append.mp hMv with hv1 | hv2
        · exact hP1.termsVarsDisj tp ht1 vp hv1
        · cases hMem : TokSet.mem tp.tok (ntT2.get vp.varId).first with
          | false => rfl
          | true =>
            exact False.elim (hDisj12 tp.tok
              ⟨prodsWellTyped_term_mem_first hP1 ht1, prodsWellTyped_var_first_sub hP2 hv2 hMem⟩)
        · cases hMem : TokSet.mem tp.tok (ntT2.get vp.varId).first with
          | false => rfl
          | true =>
            exact False.elim (hDisj12 tp.tok
              ⟨prodsWellTyped_var_first_sub hP1 hv1 hMem, prodsWellTyped_term_mem_first hP2 ht2⟩)
        · exact hP2.termsVarsDisj tp ht2 vp hv2
      · exact List.pairwise_append.mpr ⟨hP1.varsPairwiseDisj, hP2.varsPairwiseDisj,
          fun vp1 hv1 vp2 hv2 t ht1 ht2 =>
            hDisj12 t ⟨prodsWellTyped_var_first_sub hP1 hv1 ht1,
                       prodsWellTyped_var_first_sub hP2 hv2 ht2⟩⟩
    exact ⟨(k1 + k2) + 1, ph2.weaken false, ntT2.weaken (Tp.tDisj a1.tp a2.tp), lpT2,
      { hShift := shiftRen_comp (shiftRen_comp h1.hShift h2.hShift) shiftRen_weaken
        hTyped := freshNT_stateTyped s2.st ntT2 lpT2 h2.hTyped def3 (Tp.tDisj a1.tp a2.tp)
          (fun hE => by
            rcases (option_orElse_isSome _ _).mp hE with hE1 | hE2
            · exact (tpLe_tDisj_left a1.tp a2.tp).null (hN1Eq.1.null ((h2.hTyped.ntsTyped n1).1 hE1))
            · exact (tpLe_tDisj_right a1.tp a2.tp).null (hN2Eq.1.null ((h2.hTyped.ntsTyped n2).1 hE2)))
          hP3
        phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
        ntTpPres := fun nid => tpEquiv_trans (h2.ntTpPres (s1.ren nid)) (h1.ntTpPres nid)
        ntVarsEmptyPres := fun nid hE =>
          freshNT_ntVarsEmpty_pres s2.st def3 (s2.ren (s1.ren nid))
            (h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE))
        valNotPh := rfl
        valTpEquiv := tpEquiv_refl _
        valGuarded := fun hGu => by
          simp only [Tp.tDisj, Bool.and_eq_true] at hGu
          have hD1 : d1.vars = [] := h2.ntVarsEmptyPres s1.val (h1.valGuarded hGu.1)
          have hD2 : d2.vars = [] := h2.valGuarded hGu.2
          change ((d1.vars ++ d2.vars).map _) = []
          rw [hD1, hD2]; rfl }⟩
  | _, Γ, _, _, _, .var (i := idx), st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    have hI := hEnv idx
    cases hLk : HList.lookup idx env with
    | envLet nid =>
      rw [hLk] at hI
      exact ⟨0, ph, ntT, lpT,
        { hShift := shiftRen_id
          hTyped := hSt
          phPres := fun _ => rfl
          ntTpPres := fun _ => tpEquiv_refl _
          ntVarsEmptyPres := fun _ hE => hE
          valNotPh := hI.1
          valTpEquiv := hI.2.1
          valGuarded := hI.2.2 }⟩
    | envFix alpha =>
      rw [hLk] at hI
      let defV : OpenNTDef st.ntSig st.loopSig arr Tok Payload _ := ⟨none, [], [⟨_, alpha, .nil⟩], none⟩
      have hProds : ProdsWellTyped ntT lpT defV.terms defV.vars (CtxTp.lookup idx Γ) :=
        { termsNodup := List.nodup_nil
          termsValid := fun _ h => by cases h
          varsValid := fun vp hM => by
            simp only [defV, List.mem_singleton] at hM; subst hM
            exact ⟨trivial, hI.2.1.1⟩
          termsVarsDisj := fun _ h => by cases h
          varsPairwiseDisj := List.pairwise_singleton _ _ }
      exact ⟨1, ph.weaken false, ntT.weaken (CtxTp.lookup idx Γ), lpT,
        { hShift := shiftRen_weaken
          hTyped := freshNT_stateTyped st ntT lpT hSt defV (CtxTp.lookup idx Γ)
            (fun h => by cases h) hProds
          phPres := fun _ => rfl
          ntTpPres := fun _ => tpEquiv_refl _
          ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defV nid hE
          valNotPh := rfl
          valTpEquiv := tpEquiv_refl _
          valGuarded := fun hGu => by rw [hI.2.2] at hGu; cases hGu }⟩
  | _, Γ, _, _, _, .letIn (ag := ag) (ab := ab) hG hB, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let s1 := DGNFNorm.norm st env ag
    rcases norm_typed hG st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    let env1 : NormEnv s1.st.ntSig (_ :: _) := .cons (.envLet s1.val) (HList.map (EnvBind.rename s1.ren) env)
    have hEnv1 : EnvTyped s1.st ph1 ntT1 (.cons ag.tp Γ) env1 := by
      intro β idx
      cases idx with
      | here => exact ⟨h1.valNotPh, h1.valTpEquiv, h1.valGuarded⟩
      | there idx' => exact envTyped_lift hEnv h1 idx'
    rcases norm_typed hB s1.st ph1 ntT1 lpT1 env1 h1.hTyped hEnv1 with ⟨k2, ph2, ntT2, lpT2, h2⟩
    exact ⟨k1 + k2, ph2, ntT2, lpT2,
      { hShift := shiftRen_comp h1.hShift h2.hShift
        hTyped := h2.hTyped
        phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
        ntTpPres := fun nid => tpEquiv_trans (h2.ntTpPres (s1.ren nid)) (h1.ntTpPres nid)
        ntVarsEmptyPres := fun nid hE => h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE)
        valNotPh := h2.valNotPh
        valTpEquiv := h2.valTpEquiv
        valGuarded := h2.valGuarded }⟩
  | _, Γ, _, _, _, .label (lbl := lbl) (a := a) hG, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let s1 := DGNFNorm.norm st env a
    rcases norm_typed hG st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    let d1 := HList.lookup s1.val s1.st.nts
    let def2 : OpenNTDef s1.st.ntSig s1.st.loopSig arr Tok Payload _ := { d1 with label := some lbl }
    exact ⟨k1 + 1, ph1.weaken false, ntT1.weaken a.tp, lpT1,
      { hShift := shiftRen_comp h1.hShift shiftRen_weaken
        hTyped := freshNT_stateTyped s1.st ntT1 lpT1 h1.hTyped def2 a.tp
          (fun hE => h1.valTpEquiv.1.null ((h1.hTyped.ntsTyped s1.val).1 hE))
          (prodsWellTyped_mono_bound h1.valTpEquiv.1 (h1.hTyped.ntsTyped s1.val).2)
        phPres := fun nid => h1.phPres nid
        ntTpPres := fun nid => h1.ntTpPres nid
        ntVarsEmptyPres := fun nid hE =>
          freshNT_ntVarsEmpty_pres s1.st def2 (s1.ren nid) (h1.ntVarsEmptyPres nid hE)
        valNotPh := rfl
        valTpEquiv := tpEquiv_refl _
        valGuarded := fun hGu => by
          simp [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, h1.valGuarded hGu] }⟩
  | _, Γ, _, _, _, .foldL (acc := acc1) (step := step) (init := initVal) (ab := ab) hB hSep, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm]
    cases hEmp : Tp.isEmptyType ab.tp with
    | true =>
      simp only [↓reduceIte]
      let defE : OpenNTDef st.ntSig st.loopSig arr Tok Payload acc1 := ⟨none, [], [], some initVal⟩
      exact ⟨1, ph.weaken false, ntT.weaken (Tp.tStar ab.tp), lpT,
        { hShift := shiftRen_weaken
          hTyped := freshNT_stateTyped st ntT lpT hSt defE (Tp.tStar ab.tp)
            (fun _ => rfl) (prodsWellTyped_empty ntT lpT _)
          phPres := fun _ => rfl
          ntTpPres := fun _ => tpEquiv_refl _
          ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defE nid hE
          valNotPh := rfl
          valTpEquiv := tpEquiv_refl _
          valGuarded := fun _ => rfl }⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let s1 := DGNFNorm.norm st env ab
      rcases norm_typed hB st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
      let bd := HList.lookup s1.val s1.st.nts
      let defLoop : OpenLoopDef s1.st.ntSig s1.st.loopSig arr Tok Payload acc1 :=
        ⟨bd.label, _, step, bd.terms, bd.vars⟩
      let lpTL : LoopTypeMap Tok (acc1 :: s1.st.loopSig) := lpT1.weaken ab.tp
      let stL := freshLoopState s1.st defLoop
      have hStL : StateTyped stL ntT1 lpTL :=
        freshLoop_stateTyped s1.st ntT1 lpT1 h1.hTyped defLoop ab.tp
          (prodsWellTyped_mono_bound h1.valTpEquiv.1 (h1.hTyped.ntsTyped s1.val).2)
      let bd' := HList.lookup s1.val stL.nts
      let firstStep := Action.actComp step (Action.actPair (Action.actConst initVal) Action.actId)
      let def2 : OpenNTDef stL.ntSig stL.loopSig arr Tok Payload _ :=
        ⟨bd'.label,
         bd'.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.map firstStep (.loop .here .nil))⟩,
         bd'.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map firstStep (.loop .here .nil))⟩,
         some initVal⟩
      have hSep1 : Tp.separable (ntT1.get s1.val) (Tp.tStar ab.tp) = true :=
        tpLe_separable_left h1.valTpEquiv.1 hSep
      have hP2 := prodsWellTyped_append_suffix ntT1 lpTL (hStL.ntsTyped s1.val).2
        (.map firstStep (.loop .here .nil))
        ⟨hSep1, trivial⟩
        (tpLe_tConcat_tStar h1.valTpEquiv.1 hSep)
      exact ⟨k1 + 1, ph1.weaken false, ntT1.weaken (Tp.tStar ab.tp), lpTL,
        { hShift := shiftRen_comp h1.hShift shiftRen_weaken
          hTyped := freshNT_stateTyped stL ntT1 lpTL hStL def2 (Tp.tStar ab.tp) (fun _ => rfl) hP2
          phPres := fun nid => h1.phPres nid
          ntTpPres := fun nid => h1.ntTpPres nid
          ntVarsEmptyPres := fun nid hE =>
            freshNT_ntVarsEmpty_pres stL def2 (s1.ren nid)
              (freshLoop_ntVarsEmpty_pres s1.st defLoop (s1.ren nid) (h1.ntVarsEmptyPres nid hE))
          valNotPh := rfl
          valTpEquiv := tpEquiv_refl _
          valGuarded := fun hGu => by
            have hBd' : bd'.vars = [] := freshLoop_ntVarsEmpty_pres s1.st defLoop s1.val (h1.valGuarded hGu)
            change ((bd'.vars.map _).map _) = []
            rw [hBd']; rfl }⟩
  | _, Γ, _, _, _, .foldL1 (acc := acc1) (step := step) (as_ := as_) (ab := ab) hS hB hSepB hSepS,
      st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm]
    cases hEmpS : Tp.isEmptyType as_.tp with
    | true =>
      simp only [↓reduceIte]
      let defB : OpenNTDef st.ntSig st.loopSig arr Tok Payload acc1 := OpenNTDef.empty
      exact ⟨1, ph.weaken false, ntT.weaken (Tp.tConcat as_.tp (Tp.tStar ab.tp)), lpT,
        { hShift := shiftRen_weaken
          hTyped := freshNT_stateTyped st ntT lpT hSt defB (Tp.tConcat as_.tp (Tp.tStar ab.tp))
            (fun h => by simp [defB, OpenNTDef.empty] at h) (prodsWellTyped_empty ntT lpT _)
          phPres := fun _ => rfl
          ntTpPres := fun _ => tpEquiv_refl _
          ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defB nid hE
          valNotPh := rfl
          valTpEquiv := tpEquiv_refl _
          valGuarded := fun _ => rfl }⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hEmpB : Tp.isEmptyType ab.tp with
      | true =>
        simp only [↓reduceIte]
        rcases norm_typed hS st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
        exact ⟨k1, ph1, ntT1, lpT1,
          { hShift := h1.hShift
            hTyped := h1.hTyped
            phPres := h1.phPres
            ntTpPres := h1.ntTpPres
            ntVarsEmptyPres := h1.ntVarsEmptyPres
            valNotPh := h1.valNotPh
            valTpEquiv := tpEquiv_trans h1.valTpEquiv (tpEquiv_tConcat_emptyStar hEmpS hEmpB hSepS)
            valGuarded := fun hGu => by
              have hGS : as_.tp.guarded = true := by unfold Tp.tConcat at hGu; split at hGu <;> exact hGu
              exact h1.valGuarded hGS }⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let s1 := DGNFNorm.norm st env as_
        rcases norm_typed hS st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
        let env1 := HList.map (EnvBind.rename s1.ren) env
        let s2 := DGNFNorm.norm s1.st env1 ab
        rcases norm_typed hB s1.st ph1 ntT1 lpT1 env1 h1.hTyped (envTyped_lift hEnv h1) with
          ⟨k2, ph2, ntT2, lpT2, h2⟩
        let seedId := s2.ren s1.val
        let bodyId := s2.val
        let bd := HList.lookup bodyId s2.st.nts
        let defLoop : OpenLoopDef s2.st.ntSig s2.st.loopSig arr Tok Payload acc1 :=
          ⟨bd.label, _, step, bd.terms, bd.vars⟩
        let lpTL : LoopTypeMap Tok (acc1 :: s2.st.loopSig) := lpT2.weaken ab.tp
        let stL := freshLoopState s2.st defLoop
        have hStL : StateTyped stL ntT2 lpTL :=
          freshLoop_stateTyped s2.st ntT2 lpT2 h2.hTyped defLoop ab.tp
            (prodsWellTyped_mono_bound h2.valTpEquiv.1 (h2.hTyped.ntsTyped bodyId).2)
        let sd' := HList.lookup seedId stL.nts
        let def3 : OpenNTDef stL.ntSig stL.loopSig arr Tok Payload _ :=
          ⟨sd'.label,
           sd'.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.loop .here .nil)⟩,
           sd'.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.loop .here .nil)⟩,
           none⟩
        have hSdEq : TpEquiv (ntT2.get seedId) as_.tp := tpEquiv_trans (h2.ntTpPres s1.val) h1.valTpEquiv
        have hSepSd : Tp.separable (ntT2.get seedId) (Tp.tStar ab.tp) = true :=
          tpLe_separable_left hSdEq.1 hSepS
        have hP3 := prodsWellTyped_append_suffix ntT2 lpTL (hStL.ntsTyped seedId).2
          (.loop .here .nil) ⟨hSepSd, trivial⟩ (tpLe_tConcat_left hSdEq.1 hSepS)
        exact ⟨(k1 + k2) + 1, ph2.weaken false, ntT2.weaken (Tp.tConcat as_.tp (Tp.tStar ab.tp)), lpTL,
          { hShift := shiftRen_comp (shiftRen_comp h1.hShift h2.hShift) shiftRen_weaken
            hTyped := freshNT_stateTyped stL ntT2 lpTL hStL def3 (Tp.tConcat as_.tp (Tp.tStar ab.tp))
              (fun h => by cases h) hP3
            phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
            ntTpPres := fun nid => tpEquiv_trans (h2.ntTpPres (s1.ren nid)) (h1.ntTpPres nid)
            ntVarsEmptyPres := fun nid hE =>
              freshNT_ntVarsEmpty_pres stL def3 (s2.ren (s1.ren nid))
                (freshLoop_ntVarsEmpty_pres s2.st defLoop (s2.ren (s1.ren nid))
                  (h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE)))
            valNotPh := rfl
            valTpEquiv := tpEquiv_refl _
            valGuarded := fun hGu => by
              have hGS : as_.tp.guarded = true := by unfold Tp.tConcat at hGu; split at hGu <;> exact hGu
              have hSd' : sd'.vars = [] :=
                freshLoop_ntVarsEmpty_pres s2.st defLoop seedId (h2.ntVarsEmptyPres s1.val (h1.valGuarded hGS))
              change ((sd'.vars.map _).map _) = []
              rw [hSd']; rfl }⟩
  | _, Γ, _, _, _, .fixRec (recs := recs) (annBinds := annBinds) (idx := idx) (tps := tps) (tps' := tps')
      hRec hEq hGuard, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let sP := DGNFNorm.allocPlaceholders st recs
    let phP := allocPh st ph recs
    let ntTP := allocNTTypeMap st ntT tps'
    let lpTP := allocLoopTypeMap st lpT recs
    let recEnv : NormEnv sP.st.ntSig (recs ++ _) :=
      HList.append (DGNFNorm.toFixEnv sP.val) (HList.map (EnvBind.rename sP.ren) env)
    have hStP : StateTyped sP.st ntTP lpTP := allocPlaceholders_stateTyped hSt tps'
    have hRecEnv : EnvTyped sP.st phP ntTP (HList.append (unmarkGuarded tps) Γ) recEnv := by
      intro β x
      cases hSp : idxSplit x with
      | inl i =>
        rw [lookup_append_inl x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_toFixEnv]
        refine ⟨allocPh_val st ph recs i, ?_, ?_⟩
        · change TpEquiv (ntTP.get (HList.lookup i sP.val))
            (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ))
          simp only [CtxTp.lookup]
          rw [lookup_append_inl x hSp (unmarkGuarded tps) Γ, allocNTTypeMap_val st ntT tps' i]
          exact tpEquiv_unmarkGuarded_lookup hEq i
        · change (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)).guarded = false
          simp only [CtxTp.lookup]
          rw [lookup_append_inl x hSp (unmarkGuarded tps) Γ]
          exact unmarkGuarded_lookup_guarded tps i
      | inr j =>
        rw [lookup_append_inr x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_hlist_map]
        have hJ := hEnv j
        cases hLk : HList.lookup j env with
        | envFix alpha =>
          rw [hLk] at hJ
          change phP.get (sP.ren alpha) = true ∧
            TpEquiv (ntTP.get (sP.ren alpha)) (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)) ∧
            (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)).guarded = false
          simp only [CtxTp.lookup]
          rw [lookup_append_inr x hSp (unmarkGuarded tps) Γ, allocNTTypeMap_ren st ntT tps' alpha]
          exact ⟨(allocPh_ren st ph recs alpha).trans hJ.1, hJ.2.1, hJ.2.2⟩
        | envLet nid =>
          rw [hLk] at hJ
          change phP.get (sP.ren nid) = false ∧
            TpEquiv (ntTP.get (sP.ren nid)) (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)) ∧
            ((CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)).guarded = true →
              (HList.lookup (sP.ren nid) sP.st.nts).vars = [])
          simp only [CtxTp.lookup]
          rw [lookup_append_inr x hSp (unmarkGuarded tps) Γ, allocNTTypeMap_ren st ntT tps' nid]
          exact ⟨(allocPh_ren st ph recs nid).trans hJ.1, hJ.2.1,
                 fun hG => allocPlaceholders_ntVarsEmptyPres recs nid (hJ.2.2 hG)⟩
    let sB := DGNFNorm.normRecBinds sP.st recEnv annBinds
    rcases normRecBinds_typed hRec sP.st phP ntTP lpTP recEnv hStP hRecEnv with
      ⟨kB, phB, ntTB, lpTB, hB⟩
    let alphas : HList (Idx sB.st.ntSig) recs := HList.map sB.ren sP.val
    let alphaIds := DGNFNorm.collectIds alphas
    let stCopied := copiedState sB.st alphas sB.val
    let phOut : NTPred sB.st.ntSig := ⟨fun nid => if alphaIds.contains nid.toNat then false else phB.get nid⟩
    have hLookupAlpha : ∀ {β} (i : Idx recs β), HList.lookup i alphas = sB.ren (HList.lookup i sP.val) :=
      fun i => lookup_hlist_map sB.ren i sP.val
    have hAlphaPhB : ∀ {β} (i : Idx recs β), phB.get (HList.lookup i alphas) = true := by
      intro β i; rw [hLookupAlpha i, hB.phPres (HList.lookup i sP.val)]
      exact allocPh_val st ph recs i
    have hDist : ∀ {β γ} (i : Idx recs β) (j : Idx recs γ),
        (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat := by
      intro β γ i j h
      rw [hLookupAlpha i, hLookupAlpha j] at h
      exact allocPlaceholders_val_inj st recs i j (shiftRen_inj hB.hShift h)
    have hDisj : ∀ {β γ} (i : Idx recs β) (j : Idx recs γ),
        (HList.lookup i alphas).toNat ≠ (HList.lookup j sB.val).toNat := by
      intro β γ i j h
      rcases idx_toNat_eq (HList.lookup i alphas) (HList.lookup j sB.val) h with ⟨hTy, hIdx⟩
      cases hTy; dsimp only at hIdx
      have hT := hAlphaPhB i
      rw [hIdx, hB.valNotPh j] at hT; cases hT
    have hOldNotAlpha : ∀ {r} (nid : Idx st.ntSig r), alphaIds.contains (sB.ren (sP.ren nid)).toNat = false := by
      intro r nid
      cases hC : alphaIds.contains (sB.ren (sP.ren nid)).toNat with
      | false => rfl
      | true =>
        rcases (mem_collectIds_iff alphas _).mp hC with ⟨β, i, hi⟩
        rw [hLookupAlpha i] at hi
        have hEq1 := shiftRen_inj hB.hShift hi
        have hShP : (sP.ren nid).toNat = nid.toNat + recs.length := allocPlaceholders_shift st recs nid
        have hLt : (HList.lookup i sP.val).toNat < recs.length := allocPlaceholders_val_lt st recs i
        omega
    have hAlphaTp : ∀ {β} (i : Idx recs β), TpEquiv (ntTB.get (HList.lookup i alphas)) (CtxTp.lookup i tps') := by
      intro β i
      rw [hLookupAlpha i]
      have h1 := hB.ntTpPres (HList.lookup i sP.val)
      rw [allocNTTypeMap_val st ntT tps' i] at h1
      exact h1
    have hBoundTyped : ∀ {r} (nid : Idx sB.st.ntSig r), alphaIds.contains nid.toNat = true →
        (HList.lookup nid stCopied.nts).vars = [] ∧
        ((HList.lookup nid stCopied.nts).eps.isSome = true → (ntTB.get nid).nullable = true) ∧
        ProdsWellTyped ntTB lpTB (HList.lookup nid stCopied.nts).terms [] (ntTB.get nid) := by
      intro r nid hC
      rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
      cases hTy; dsimp only at hIdx; subst hIdx
      have hLk : HList.lookup (HList.lookup i alphas) stCopied.nts =
          HList.lookup (HList.lookup i sB.val) sB.st.nts :=
        copyRecDefs_lookup_alpha sB.st.nts alphas sB.val hDist hDisj i
      have hVarsNil : (HList.lookup (HList.lookup i sB.val) sB.st.nts).vars = [] :=
        hB.valGuarded i (allGuarded_lookup hGuard i)
      have hBodyToAlpha : TpLe (ntTB.get (HList.lookup i sB.val)) (ntTB.get (HList.lookup i alphas)) :=
        tpLe_trans (hB.valTpEquiv i).1 (hAlphaTp i).2
      rw [hLk]
      refine ⟨hVarsNil, fun hE => hBodyToAlpha.null ((hB.hTyped.ntsTyped (HList.lookup i sB.val)).1 hE), ?_⟩
      have hPB := prodsWellTyped_mono_bound hBodyToAlpha (hB.hTyped.ntsTyped (HList.lookup i sB.val)).2
      rwa [hVarsNil] at hPB
    have hCopiedTyped : StateTyped stCopied ntTB lpTB := by
      refine { ntsTyped := ?_, loopsTyped := hB.hTyped.loopsTyped }
      intro r nid
      cases hC : alphaIds.contains nid.toNat with
      | false =>
        have hLk : HList.lookup nid stCopied.nts = HList.lookup nid sB.st.nts :=
          copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC
        rw [hLk]; exact hB.hTyped.ntsTyped nid
      | true =>
        have ⟨hV, hE, hP⟩ := hBoundTyped nid hC
        exact ⟨hE, by rw [hV]; exact hP⟩
    have hElimTyped : StateTyped (elimState stCopied alphaIds) ntTB lpTB := by
      refine { ntsTyped := ?_, loopsTyped := ?_ }
      · intro r nid
        dsimp only [elimState, DGNFNorm.eliminatePlaceholders]
        rw [lookup_hlist_map]
        exact substNTDef_wellTyped stCopied.nts ntTB lpTB alphaIds hBoundTyped
          (HList.lookup nid stCopied.nts) (ntTB.get nid)
          (hCopiedTyped.ntsTyped nid).1 (hCopiedTyped.ntsTyped nid).2
      · intro acc lid
        dsimp only [elimState, DGNFNorm.eliminatePlaceholders]
        rw [lookup_hlist_map]
        exact substLoopDef_wellTyped stCopied.nts ntTB lpTB alphaIds hBoundTyped
          (HList.lookup lid stCopied.loops) (lpTB.get lid) (hCopiedTyped.loopsTyped lid)
    exact ⟨recs.length + kB, phOut, ntTB, lpTB,
      { hShift := shiftRen_comp (allocPlaceholders_shift st recs) hB.hShift
        hTyped := hElimTyped
        phPres := fun nid => by
          dsimp only [phOut, Ren.comp]
          rw [hOldNotAlpha nid]
          exact (hB.phPres (sP.ren nid)).trans (allocPh_ren st ph recs nid)
        ntTpPres := fun nid => by
          dsimp only [Ren.comp]
          have h1 := hB.ntTpPres (sP.ren nid)
          rw [allocNTTypeMap_ren st ntT tps' nid] at h1
          exact h1
        ntVarsEmptyPres := fun nid hE => by
          have hEB := hB.ntVarsEmptyPres (sP.ren nid) (allocPlaceholders_ntVarsEmptyPres recs nid hE)
          have hEC : (HList.lookup (sB.ren (sP.ren nid)) stCopied.nts).vars = [] := by
            dsimp only [stCopied, copiedState]
            rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val _ (hOldNotAlpha nid)]
            exact hEB
          change (HList.lookup (sB.ren (sP.ren nid)) (elimState stCopied alphaIds).nts).vars = []
          dsimp only [elimState, DGNFNorm.eliminatePlaceholders]
          rw [lookup_hlist_map]
          simp [DGNFNorm.substNTDef, hEC, DGNFNorm.expandVars]
        valNotPh := by
          dsimp only [phOut]
          have hIn : alphaIds.contains (HList.lookup idx alphas).toNat = true :=
            (mem_collectIds_iff alphas _).mpr ⟨_, idx, rfl⟩
          rw [hIn]; rfl
        valTpEquiv := hAlphaTp idx
        valGuarded := fun _ => by
          have hIn : alphaIds.contains (HList.lookup idx alphas).toNat = true :=
            (mem_collectIds_iff alphas _).mpr ⟨_, idx, rfl⟩
          have hEC := (hBoundTyped (HList.lookup idx alphas) hIn).1
          change (HList.lookup (HList.lookup idx alphas) (elimState stCopied alphaIds).nts).vars = []
          dsimp only [elimState, DGNFNorm.eliminatePlaceholders]
          rw [lookup_hlist_map]
          simp [DGNFNorm.substNTDef, hEC, DGNFNorm.expandVars] }⟩

theorem normRecBinds_typed [Action arr] :
    {fullCtx : List Type} → {Γ : CtxTp Tok fullCtx} →
    {recs : List Type} → {binds : RecBinds arr Tok Payload fullCtx recs} →
    {annBinds : AnnRecBinds arr Tok Payload fullCtx recs} →
    {tps : CtxTp Tok recs} →
    AnnRecChecked Γ binds annBinds tps →
    (st : OpenState arr Tok Payload) → (ph : NTPred st.ntSig) →
    (ntT : NTTypeMap Tok st.ntSig) → (lpT : LoopTypeMap Tok st.loopSig) →
    (env : NormEnv st.ntSig fullCtx) →
    StateTyped st ntT lpT → EnvTyped st ph ntT Γ env →
    NormRecTypedPost st ph ntT lpT tps (DGNFNorm.normRecBinds st env annBinds)
  | _, _, _, _, _, _, .nil, st, ph, ntT, lpT, _, hSt, _ =>
    ⟨0, ph, ntT, lpT,
      { hShift := shiftRen_id
        hTyped := hSt
        phPres := fun _ => rfl
        ntTpPres := fun _ => tpEquiv_refl _
        ntVarsEmptyPres := fun _ hE => hE
        valNotPh := fun i => by cases i
        valTpEquiv := fun i => by cases i
        valGuarded := fun i => by cases i }⟩
  | _, Γ, _, _, _, _, .cons (a := a) (arest := arest) hG hRest, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.normRecBinds]
    let s1 := DGNFNorm.norm st env a
    rcases norm_typed hG st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    let env1 := HList.map (EnvBind.rename s1.ren) env
    rcases normRecBinds_typed hRest s1.st ph1 ntT1 lpT1 env1 h1.hTyped (envTyped_lift hEnv h1) with
      ⟨k2, ph2, ntT2, lpT2, h2⟩
    exact ⟨k1 + k2, ph2, ntT2, lpT2,
      { hShift := shiftRen_comp h1.hShift h2.hShift
        hTyped := h2.hTyped
        phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
        ntTpPres := fun nid => tpEquiv_trans (h2.ntTpPres (s1.ren nid)) (h1.ntTpPres nid)
        ntVarsEmptyPres := fun nid hE => h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE)
        valNotPh := fun i => by
          cases i with
          | here => exact (h2.phPres s1.val).trans h1.valNotPh
          | there i' => exact h2.valNotPh i'
        valTpEquiv := fun i => by
          cases i with
          | here => exact tpEquiv_trans (h2.ntTpPres s1.val) h1.valTpEquiv
          | there i' => exact h2.valTpEquiv i'
        valGuarded := fun i hGu => by
          cases i with
          | here => exact h2.ntVarsEmptyPres s1.val (h1.valGuarded hGu)
          | there i' => exact h2.valGuarded i' hGu }⟩
end

-- ---------------------------------------------------------------------------
-- 5. Bridging `StateTyped` to `DGNF.validate = []` (Theorem 3.7)
-- ---------------------------------------------------------------------------

omit [DecidableEq Tok] in
private theorem closeNTs_lookup_val {ntSig loopSig : List Type} :
    {sig : List Type} →
    (openNTs : HList (OpenNTDef ntSig loopSig arr Tok Payload) sig) →
    {r : Type} → (nid : Idx sig r) →
    HList.lookup nid (DGNFNorm.closeNTs openNTs) =
      ⟨(HList.lookup nid openNTs).label, (HList.lookup nid openNTs).terms, (HList.lookup nid openNTs).eps⟩
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ ds, _, .there i' => closeNTs_lookup_val ds i'

omit [DecidableEq Tok] in
private theorem closeLoops_lookup_val {ntSig loopSig : List Type} :
    {sig : List Type} →
    (openLoops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) sig) →
    {acc : Type} → (lid : Idx sig acc) →
    HList.lookup lid (DGNFNorm.closeLoops openLoops) =
      ⟨(HList.lookup lid openLoops).label, (HList.lookup lid openLoops).elem,
       (HList.lookup lid openLoops).step, (HList.lookup lid openLoops).terms⟩
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ ds, _, .there i' => closeLoops_lookup_val ds i'

private theorem mem_foldr_insert_terms {ns ls : List Type} {r : Type}
    (ts : List (TermProd ns ls arr Tok Payload r)) (t : Tok) :
    TokSet.mem t (ts.foldr (fun tp acc => TokSet.insert tp.tok acc) []) = true →
    ∃ tp ∈ ts, tp.tok = t := by
  induction ts with
  | nil => intro h; cases h
  | cons tp rest ih =>
    intro h
    simp only [List.foldr_cons, TokSet.mem_insert, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hR
    · exact ⟨tp, List.Mem.head _, rfl⟩
    · rcases ih hR with ⟨tp', hM, hEq⟩
      exact ⟨tp', List.Mem.tail _ hM, hEq⟩

private theorem mem_ntFirst_sub {st : OpenState arr Tok Payload}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ntT lpT) {r : Type} (nid : Idx st.ntSig r) {t : Tok}
    (ht : TokSet.mem t (DGNF.ntFirst (DGNFNorm.closeNTs st.nts) nid) = true) :
    TokSet.mem t (ntT.get nid).first = true := by
  unfold DGNF.ntFirst at ht
  rw [closeNTs_lookup_val st.nts nid] at ht
  rcases mem_foldr_insert_terms _ t ht with ⟨tp, hM, rfl⟩
  exact prodsWellTyped_term_mem_first (hSt.ntsTyped nid).2 hM

private theorem mem_loopFirst_sub {st : OpenState arr Tok Payload}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ntT lpT) {acc : Type} (lid : Idx st.loopSig acc) {t : Tok}
    (ht : TokSet.mem t (DGNF.loopFirst (DGNFNorm.closeLoops st.loops) lid) = true) :
    TokSet.mem t (lpT.get lid).first = true := by
  unfold DGNF.loopFirst at ht
  have hGo : ∀ (d : ClosedLoopDef st.ntSig st.loopSig arr Tok Payload acc),
      d = ⟨(HList.lookup lid st.loops).label, (HList.lookup lid st.loops).elem,
           (HList.lookup lid st.loops).step, (HList.lookup lid st.loops).terms⟩ →
      TokSet.mem t (d.terms.foldr (fun tp acc => TokSet.insert tp.tok acc) []) = true →
      TokSet.mem t (lpT.get lid).first = true := by
    intro d hd hm
    subst hd
    rcases mem_foldr_insert_terms _ t hm with ⟨tp, hM, rfl⟩
    exact prodsWellTyped_term_mem_first (hSt.loopsTyped lid) hM
  exact hGo _ (closeLoops_lookup_val st.loops lid) ht

private theorem ntNullable_imp_tp {st : OpenState arr Tok Payload}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ntT lpT) {r : Type} (nid : Idx st.ntSig r)
    (hN : DGNF.ntNullable (DGNFNorm.closeNTs st.nts) nid = true) :
    (ntT.get nid).nullable = true := by
  unfold DGNF.ntNullable at hN
  rw [closeNTs_lookup_val st.nts nid] at hN
  exact (hSt.ntsTyped nid).1 hN

private theorem seqFirst_disjoint_flast {st : OpenState arr Tok Payload}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ntT lpT) :
    {x y : Type} → (s : NTSeq st.ntSig st.loopSig arr x y) →
    ∀ {q : Tp Tok} {c : Tok}, TokSet.mem c q.first = true → seqValid ntT lpT q s →
    ∀ t, TokSet.mem t (DGNF.seqFirst (DGNFNorm.closeNTs st.nts) (DGNFNorm.closeLoops st.loops) s) = true →
         TokSet.mem t q.flast = true → False
  | _, _, .nil, _, _, _, _, _, ht, _ => by cases ht
  | _, _, .map _ rest, _, _, hc, hV, t, ht, hFl =>
    seqFirst_disjoint_flast hSt rest hc hV t ht hFl
  | _, _, .cons nid rest, q, c, hc, hV, t, ht, hFl => by
    rcases hV with ⟨hNe, hSep, hR⟩
    unfold DGNF.seqFirst at ht
    cases hN : DGNF.ntNullable (DGNFNorm.closeNTs st.nts) nid with
    | false =>
      simp only [hN, Bool.false_eq_true, ↓reduceIte] at ht
      exact Tp.separable_disjoint_flast_first hSep t ⟨hFl, mem_ntFirst_sub hSt nid ht⟩
    | true =>
      simp only [hN, ↓reduceIte, TokSet.mem_union, Bool.or_eq_true] at ht
      rcases ht with h1 | h2
      · exact Tp.separable_disjoint_flast_first hSep t ⟨hFl, mem_ntFirst_sub hSt nid h1⟩
      · have hNq := ntNullable_imp_tp hSt nid hN
        have hFl' := mem_flast_tConcat_of_left_flast (isEmpty_false_of_mem_first hc) hNe hNq hFl
        exact seqFirst_disjoint_flast hSt rest (mem_first_tConcat hc hNe) hR t h2 hFl'
  | _, _, .loop lid rest, q, c, hc, hV, t, ht, hFl => by
    rcases hV with ⟨hSep, hR⟩
    unfold DGNF.seqFirst at ht
    simp only [TokSet.mem_union, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · exact Tp.separable_disjoint_flast_first hSep t ⟨hFl, mem_loopFirst_sub hSt lid h1⟩
    · have hEs : Tp.isEmptyType (Tp.tStar (lpT.get lid)) = false := by simp [Tp.isEmptyType, Tp.tStar]
      have hFl' := mem_flast_tConcat_of_left_flast (isEmpty_false_of_mem_first hc) hEs rfl hFl
      exact seqFirst_disjoint_flast hSt rest (mem_first_tConcat hc hEs) hR t h2 hFl'

private theorem tokSet_inter_eq_nil {s1 s2 : TokSet Tok}
    (hDisj : ∀ t, TokSet.mem t s1 = true → TokSet.mem t s2 = true → False) :
    TokSet.inter s1 s2 = [] := by
  cases h : TokSet.inter s1 s2 with
  | nil => rfl
  | cons t _ =>
    exfalso
    have hm : TokSet.mem t (TokSet.inter s1 s2) = true := by rw [h]; simp [TokSet.mem]
    rw [TokSet.mem_inter, Bool.and_eq_true] at hm
    exact hDisj t hm.1 hm.2

private theorem checkSeqGuarded_eq_nil [TokenName Tok]
    {st : OpenState arr Tok Payload}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ntT lpT) (owner : Nat) :
    {x y : Type} → (s : NTSeq st.ntSig st.loopSig arr x y) →
    ∀ {p : Tp Tok} {c : Tok}, TokSet.mem c p.first = true → seqValid ntT lpT p s →
    DGNF.checkSeqGuarded (DGNFNorm.closeNTs st.nts) (DGNFNorm.closeLoops st.loops) owner s = []
  | _, _, .nil, _, _, _, _ => rfl
  | _, _, .map _ rest, _, _, hc, hV => checkSeqGuarded_eq_nil hSt owner rest hc hV
  | _, _, .cons nid rest, p, c, hc, hV => by
    rcases hV with ⟨hNe, _, hR⟩
    unfold DGNF.checkSeqGuarded
    have hTail := checkSeqGuarded_eq_nil hSt owner rest (mem_first_tConcat hc hNe) hR
    rw [hTail, List.append_nil]
    cases hN : DGNF.ntNullable (DGNFNorm.closeNTs st.nts) nid with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hNq := ntNullable_imp_tp hSt nid hN
      have hOvNil : TokSet.inter (DGNF.ntFirst (DGNFNorm.closeNTs st.nts) nid)
          (DGNF.seqFirst (DGNFNorm.closeNTs st.nts) (DGNFNorm.closeLoops st.loops) rest) = [] :=
        tokSet_inter_eq_nil fun t h1 h2 =>
          seqFirst_disjoint_flast hSt rest (mem_first_tConcat hc hNe) hR t h2
            (mem_flast_tConcat_of_right_first (isEmpty_false_of_mem_first hc) hNe hNq
              (mem_ntFirst_sub hSt nid h1))
      rw [hOvNil]; rfl
  | _, _, .loop lid rest, p, c, hc, hV => by
    rcases hV with ⟨_, hR⟩
    unfold DGNF.checkSeqGuarded
    have hEs : Tp.isEmptyType (Tp.tStar (lpT.get lid)) = false := by simp [Tp.isEmptyType, Tp.tStar]
    have hTail := checkSeqGuarded_eq_nil hSt owner rest (mem_first_tConcat hc hEs) hR
    rw [hTail, List.append_nil]
    have hOvNil : TokSet.inter (DGNF.loopFirst (DGNFNorm.closeLoops st.loops) lid)
        (DGNF.seqFirst (DGNFNorm.closeNTs st.nts) (DGNFNorm.closeLoops st.loops) rest) = [] :=
      tokSet_inter_eq_nil fun t h1 h2 =>
        seqFirst_disjoint_flast hSt rest (mem_first_tConcat hc hEs) hR t h2
          (mem_flast_tConcat_of_right_first (isEmpty_false_of_mem_first hc) hEs rfl
            (mem_loopFirst_sub hSt lid h1))
    rw [hOvNil]; rfl

private theorem checkDistinct_eq_nil [TokenName Tok] {ns ls : List Type} {r : Type}
    (owner : Nat) :
    (seen : TokSet Tok) → (ps : List (TermProd ns ls arr Tok Payload r)) →
    (ps.map (·.tok)).Nodup →
    (∀ tp ∈ ps, seen.contains tp.tok = false) →
    DGNF.checkDistinct owner seen ps = []
  | _, [], _, _ => rfl
  | seen, tp :: ps, hNd, hFresh => by
    simp only [DGNF.checkDistinct, hFresh tp (List.Mem.head _), Bool.false_eq_true, ↓reduceIte]
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases hNd with ⟨hNotIn, hRestNd⟩
    refine checkDistinct_eq_nil owner (tp.tok :: seen) ps hRestNd fun tp' hM => ?_
    have hNe : tp'.tok ≠ tp.tok := fun hEq =>
      hNotIn (List.mem_map.mpr ⟨tp', hM, hEq⟩)
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨hNe, hFresh tp' (List.Mem.tail _ hM)⟩

private theorem flatMap_eq_nil_of_all {α : Type u} {β : Type v} {f : α → List β} {xs : List α}
    (h : ∀ x ∈ xs, f x = []) : xs.flatMap f = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem validateNTs_eq_nil [TokenName Tok] {ns ls : List Type}
    (allNTs : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (allLoops : HList (ClosedLoopDef ns ls arr Tok Payload) ls) :
    {sig : List Type} → (idx : Nat) →
    (ds : HList (ClosedNTDef ns ls arr Tok Payload) sig) →
    (∀ {r} (i : Idx sig r),
      ((HList.lookup i ds).terms.map (·.tok)).Nodup ∧
      ∀ tp ∈ (HList.lookup i ds).terms, ∀ owner,
        DGNF.checkSeqGuarded allNTs allLoops owner tp.seq = []) →
    DGNF.validateNTs allNTs allLoops idx ds = []
  | [], _, .nil, _ => rfl
  | _ :: _, idx, .cons d ds, hAll => by
    simp only [DGNF.validateNTs]
    have ⟨hNd, hSeq⟩ := hAll .here
    have hFM : d.terms.flatMap (fun tp => DGNF.checkSeqGuarded allNTs allLoops idx tp.seq) = [] :=
      flatMap_eq_nil_of_all (fun tp hm => hSeq tp hm idx)
    rw [checkDistinct_eq_nil idx [] d.terms hNd (fun _ _ => rfl), hFM,
        validateNTs_eq_nil allNTs allLoops (idx + 1) ds (fun i => hAll (.there i))]
    rfl

private theorem validateLoops_eq_nil [TokenName Tok] {ns ls : List Type}
    (allNTs : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (allLoops : HList (ClosedLoopDef ns ls arr Tok Payload) ls) :
    {sig : List Type} → (idx : Nat) →
    (ds : HList (ClosedLoopDef ns ls arr Tok Payload) sig) →
    (∀ {acc} (i : Idx sig acc),
      ((HList.lookup i ds).terms.map (·.tok)).Nodup ∧
      ∀ tp ∈ (HList.lookup i ds).terms, ∀ owner,
        DGNF.checkSeqGuarded allNTs allLoops owner tp.seq = []) →
    DGNF.validateLoops allNTs allLoops idx ds = []
  | [], _, .nil, _ => rfl
  | _ :: _, idx, .cons d ds, hAll => by
    simp only [DGNF.validateLoops]
    have ⟨hNd, hSeq⟩ := hAll .here
    have hFM : d.terms.flatMap (fun tp => DGNF.checkSeqGuarded allNTs allLoops idx tp.seq) = [] :=
      flatMap_eq_nil_of_all (fun tp hm => hSeq tp hm idx)
    rw [checkDistinct_eq_nil idx [] d.terms hNd (fun _ _ => rfl), hFM,
        validateLoops_eq_nil allNTs allLoops (idx + 1) ds (fun i => hAll (.there i))]
    rfl

-- ---------------------------------------------------------------------------
-- 6. Public Theorem 3.7 Exports
-- ---------------------------------------------------------------------------

/--
**Theorem 3.7 — Determinism (`normalize_dgnf_nodup`)**:
Every nonterminal and loop in `DGNFNorm.normalize cg` has pairwise distinct leading
terminal tokens (1-token deterministic dispatch).
-/
theorem normalize_dgnf_nodup [Action arr]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    let g := DGNFNorm.normalize cg
    (∀ {r} (nid : Idx g.ntSig r), ((HList.lookup nid g.nts).terms.map (·.tok)).Nodup) ∧
    (∀ {acc} (lid : Idx g.loopSig acc), ((HList.lookup lid g.loops).terms.map (·.tok)).Nodup) := by
  dsimp only [DGNFNorm.normalize]
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := DGNFNorm.norm initSt .nil cg.ann
  have hInitSt : StateTyped initSt NTTypeMap.empty LoopTypeMap.empty :=
    ⟨(fun i => by cases i), (fun l => by cases l)⟩
  have hInitEnv : EnvTyped initSt (NTPred.empty []) NTTypeMap.empty .nil .nil :=
    fun i => by cases i
  rcases norm_typed cg.hAnn initSt (NTPred.empty []) NTTypeMap.empty LoopTypeMap.empty .nil hInitSt hInitEnv with
    ⟨_, _, ntT', lpT', hPost⟩
  refine ⟨fun nid => ?_, fun lid => ?_⟩
  · change ((HList.lookup nid (DGNFNorm.closeNTs res.st.nts)).terms.map (·.tok)).Nodup
    rw [closeNTs_lookup_val res.st.nts nid]
    exact (hPost.hTyped.ntsTyped nid).2.termsNodup
  · change ((HList.lookup lid (DGNFNorm.closeLoops res.st.loops)).terms.map (·.tok)).Nodup
    have hGo : ∀ (d : ClosedLoopDef res.st.ntSig res.st.loopSig arr Tok Payload _),
        d = ⟨(HList.lookup lid res.st.loops).label, (HList.lookup lid res.st.loops).elem,
             (HList.lookup lid res.st.loops).step, (HList.lookup lid res.st.loops).terms⟩ →
        (d.terms.map (·.tok)).Nodup := by
      intro d hd; subst hd
      exact (hPost.hTyped.loopsTyped lid).termsNodup
    exact hGo _ (closeLoops_lookup_val res.st.loops lid)

/--
**Theorem 3.7 — Guarded ε-productions (`normalize_dgnf_guarded_eps`)**:
In every production sequence of `DGNFNorm.normalize cg`, every nullable nonterminal
and every loop has its `FIRST` set disjoint from the `FIRST` set of its continuation.
-/
theorem normalize_dgnf_guarded_eps [Action arr] [TokenName Tok]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    let g := DGNFNorm.normalize cg
    (∀ {r} (nid : Idx g.ntSig r) tp, tp ∈ (HList.lookup nid g.nts).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = []) ∧
    (∀ {acc} (lid : Idx g.loopSig acc) tp, tp ∈ (HList.lookup lid g.loops).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = []) := by
  dsimp only [DGNFNorm.normalize]
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := DGNFNorm.norm initSt .nil cg.ann
  have hInitSt : StateTyped initSt NTTypeMap.empty LoopTypeMap.empty :=
    ⟨(fun i => by cases i), (fun l => by cases l)⟩
  have hInitEnv : EnvTyped initSt (NTPred.empty []) NTTypeMap.empty .nil .nil :=
    fun i => by cases i
  rcases norm_typed cg.hAnn initSt (NTPred.empty []) NTTypeMap.empty LoopTypeMap.empty .nil hInitSt hInitEnv with
    ⟨_, _, ntT', lpT', hPost⟩
  refine ⟨fun nid tp hM owner => ?_, fun lid tp hM owner => ?_⟩
  · change tp ∈ (HList.lookup nid (DGNFNorm.closeNTs res.st.nts)).terms at hM
    rw [closeNTs_lookup_val res.st.nts nid] at hM
    have hV := ((hPost.hTyped.ntsTyped nid).2.termsValid tp hM).1
    exact checkSeqGuarded_eq_nil hPost.hTyped owner tp.seq (c := tp.tok) (by simp [Tp.tTok, TokSet.mem]) hV
  · have hGo : ∀ (d : ClosedLoopDef res.st.ntSig res.st.loopSig arr Tok Payload _),
        d = ⟨(HList.lookup lid res.st.loops).label, (HList.lookup lid res.st.loops).elem,
             (HList.lookup lid res.st.loops).step, (HList.lookup lid res.st.loops).terms⟩ →
        ∀ tp' : TermProd res.st.ntSig res.st.loopSig arr Tok Payload d.elem, tp' ∈ d.terms →
          DGNF.checkSeqGuarded (DGNFNorm.closeNTs res.st.nts) (DGNFNorm.closeLoops res.st.loops) owner tp'.seq = [] := by
      intro d hd tp' hM'
      subst hd
      have hV := ((hPost.hTyped.loopsTyped lid).termsValid tp' hM').1
      exact checkSeqGuarded_eq_nil hPost.hTyped owner tp'.seq (c := tp'.tok) (by simp [Tp.tTok, TokSet.mem]) hV
    exact hGo _ (closeLoops_lookup_val res.st.loops lid) tp hM

/--
**Theorem 3.7 — Formal DGNF Validation (`normalize_validate_nil`)**:
For every closed, typechecked grammar `cg`, `DGNF.validate (DGNFNorm.normalize cg)`
provably produces zero violations (`[]`).
-/
theorem normalize_validate_nil [Action arr] [TokenName Tok]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    DGNF.validate (DGNFNorm.normalize cg) = [] := by
  unfold DGNF.validate
  have ⟨hNdNT, hNdLoop⟩ := normalize_dgnf_nodup cg
  have ⟨hGuNT, hGuLoop⟩ := normalize_dgnf_guarded_eps cg
  rw [validateNTs_eq_nil _ _ 0 _ (fun i => ⟨hNdNT i, fun tp hm => hGuNT i tp hm⟩),
      validateLoops_eq_nil _ _ 0 _ (fun i => ⟨hNdLoop i, fun tp hm => hGuLoop i tp hm⟩)]
  rfl

end ValidateSection
end Lasp
