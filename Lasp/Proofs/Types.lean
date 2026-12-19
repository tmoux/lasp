import Lasp.Types

/-!
# Lasp.Proofs.Types

Canonical algebraic laws and lattice order (`TpLe`, `TpLe4`, `TpEquiv`) for `TokSet`
and `Tp`, shared across `Lasp.Typecheck`, `Lasp.Proofs.Grammar`, and `Lasp.Proofs.DGNF.Validate`.
-/

namespace Lasp

-- ---------------------------------------------------------------------------
-- 1. `TokSet` Algebraic Laws
-- ---------------------------------------------------------------------------

namespace TokSet
variable {Tok : Type} [DecidableEq Tok]

@[simp] theorem mem_empty (t : Tok) : mem t ([] : TokSet Tok) = false := rfl

theorem mem_iff_list_mem (x : Tok) (s : TokSet Tok) : mem x s = true ↔ x ∈ s :=
  List.contains_iff_mem

@[simp] theorem mem_insert (t x : Tok) (s : TokSet Tok) :
    mem x (insert t s) = (x == t || mem x s) := by
  unfold insert mem
  split <;> by_cases hx : x = t <;> simp_all

@[simp] theorem mem_union (x : Tok) (s1 s2 : TokSet Tok) :
    mem x (union s1 s2) = (mem x s1 || mem x s2) := by
  induction s1 with
  | nil => simp [union, mem]
  | cons a as ih =>
    change mem x (insert a (union as s2)) = (mem x (a :: as) || mem x s2)
    rw [mem_insert, ih]
    unfold mem
    by_cases hx : x = a <;> simp [hx]

@[simp] theorem mem_inter (x : Tok) (s1 s2 : TokSet Tok) :
    mem x (inter s1 s2) = (mem x s1 && mem x s2) := by
  simp [inter, mem, List.mem_filter]

theorem mem_insert_iff {a x : Tok} {s : TokSet Tok} :
    x ∈ insert a s ↔ x = a ∨ x ∈ s := by
  rw [← mem_iff_list_mem, mem_insert, Bool.or_eq_true, beq_iff_eq, mem_iff_list_mem]

theorem mem_union_iff {x : Tok} {s1 s2 : TokSet Tok} :
    x ∈ union s1 s2 ↔ x ∈ s1 ∨ x ∈ s2 := by
  rw [← mem_iff_list_mem, mem_union, Bool.or_eq_true, mem_iff_list_mem, mem_iff_list_mem]

theorem isEmpty_eq_true_of_no_mem {s : TokSet Tok}
    (h : ∀ t, mem t s = true → False) : s.isEmpty = true := by
  cases s with
  | nil => rfl
  | cons a _ => exact absurd (by simp [mem]) (h a)

theorem disjoint_iff (s1 s2 : TokSet Tok) :
    disjoint s1 s2 = true ↔ ∀ t, ¬ (mem t s1 = true ∧ mem t s2 = true) := by
  unfold disjoint isEmpty inter
  cases hf : s1.filter (fun x => s2.contains x) with
  | nil =>
    simp only [List.isEmpty_nil, true_iff]
    intro t ⟨h1, h2⟩
    have hIn : t ∈ s1.filter (fun x => s2.contains x) :=
      List.mem_filter.mpr ⟨List.contains_iff_mem.mp h1, h2⟩
    rw [hf] at hIn; cases hIn
  | cons t _ =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, false_iff]
    intro hAll
    have hIn : t ∈ s1.filter (fun x => s2.contains x) := by rw [hf]; exact List.Mem.head _
    rcases List.mem_filter.mp hIn with ⟨hm1, hm2⟩
    exact hAll t ⟨List.contains_iff_mem.mpr hm1, hm2⟩

theorem setEq_mem (s1 s2 : TokSet Tok) (h : setEq s1 s2 = true) (t : Tok) :
    mem t s1 = mem t s2 := by
  unfold setEq at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  cases hm1 : mem t s1 <;> cases hm2 : mem t s2
  · rfl
  · have := h.2 t (List.contains_iff_mem.mp hm2); simp [mem] at hm1; simp_all
  · have := h.1 t (List.contains_iff_mem.mp hm1); simp [mem] at hm2; simp_all
  · rfl

end TokSet

-- ---------------------------------------------------------------------------
-- 2. Algebraic Grammar Type Laws (`apart`, `separable`, `isEmptyType`, `tpEq`)
-- ---------------------------------------------------------------------------

namespace Tp
variable {Tok : Type} [DecidableEq Tok]

theorem apart_disjoint_first {t1 t2 : Tp Tok} (h : apart t1 t2 = true) (t : Tok) :
    ¬ (TokSet.mem t t1.first = true ∧ TokSet.mem t t2.first = true) := by
  unfold apart at h; simp only [Bool.and_eq_true] at h
  exact (TokSet.disjoint_iff t1.first t2.first).mp h.1 t

theorem apart_not_both_nullable {t1 t2 : Tp Tok} (h : apart t1 t2 = true) :
    ¬ (t1.nullable = true ∧ t2.nullable = true) := by
  unfold apart at h; rintro ⟨h1, h2⟩; simp [h1, h2] at h

theorem separable_not_left_nullable {t1 t2 : Tp Tok} (h : separable t1 t2 = true) :
    t1.nullable = false := by
  unfold separable at h; simp_all

theorem separable_disjoint_flast_first {t1 t2 : Tp Tok} (h : separable t1 t2 = true) (t : Tok) :
    ¬ (TokSet.mem t t1.flast = true ∧ TokSet.mem t t2.first = true) := by
  unfold separable at h; simp only [Bool.and_eq_true] at h
  exact (TokSet.disjoint_iff t1.flast t2.first).mp h.1 t

theorem seqSeparable_disjoint_flast_first {t1 t2 : Tp Tok} (h : seqSeparable t1 t2 = true) (t : Tok) :
    ¬ (TokSet.mem t t1.flast = true ∧ TokSet.mem t t2.first = true) := by
  unfold seqSeparable at h; simp only [Bool.and_eq_true] at h
  exact (TokSet.disjoint_iff t1.flast t2.first).mp h.1 t

theorem seqSeparable_disjoint_first_of_nullable {t1 t2 : Tp Tok}
    (h : seqSeparable t1 t2 = true) (hN : t1.nullable = true) (t : Tok) :
    ¬ (TokSet.mem t t1.first = true ∧ TokSet.mem t t2.first = true) := by
  unfold seqSeparable at h
  simp only [hN, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact (TokSet.disjoint_iff t1.first t2.first).mp h.2 t

theorem seqSeparable_of_separable {t1 t2 : Tp Tok} (h : separable t1 t2 = true) :
    seqSeparable t1 t2 = true := by
  unfold separable at h; unfold seqSeparable
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, by simp [h.2]⟩

omit [DecidableEq Tok] in
theorem isEmptyType_iff {t : Tp Tok} :
    isEmptyType t = true ↔ t.nullable = false ∧ t.first = [] ∧ t.flast = [] := by
  simp [isEmptyType, TokSet.isEmpty, and_assoc]

theorem isEmptyType_sound {t : Tp Tok} (h : isEmptyType t = true) :
    t.nullable = false ∧ ∀ c, TokSet.mem c t.first = false := by
  rcases isEmptyType_iff.mp h with ⟨hN, hF, _⟩
  exact ⟨hN, fun c => by simp [hF]⟩

theorem isEmpty_false_of_mem_first {p : Tp Tok} {c : Tok}
    (hc : TokSet.mem c p.first = true) : isEmptyType p = false := by
  cases h : isEmptyType p with
  | false => rfl
  | true => rw [(isEmptyType_sound h).2 c] at hc; cases hc

theorem tpEq_null {t1 t2 : Tp Tok} (h : tpEq t1 t2 = true) : t1.nullable = t2.nullable := by
  unfold tpEq at h; simp_all

theorem tpEq_first {t1 t2 : Tp Tok} (h : tpEq t1 t2 = true) (c : Tok) :
    TokSet.mem c t1.first = TokSet.mem c t2.first := by
  unfold tpEq at h; simp only [Bool.and_eq_true] at h
  exact TokSet.setEq_mem t1.first t2.first h.1.1.2 c

theorem tpEq_flast {t1 t2 : Tp Tok} (h : tpEq t1 t2 = true) (c : Tok) :
    TokSet.mem c t1.flast = TokSet.mem c t2.flast := by
  unfold tpEq at h; simp only [Bool.and_eq_true] at h
  exact TokSet.setEq_mem t1.flast t2.flast h.1.2 c

theorem tpEq_guard {t1 t2 : Tp Tok} (h : tpEq t1 t2 = true) : t1.guarded = t2.guarded := by
  unfold tpEq at h; simp_all

end Tp

-- ---------------------------------------------------------------------------
-- 3. Unified Lattice Order (`TpLe`, `TpLe4`, `TpEquiv`) & Monotonicity
-- ---------------------------------------------------------------------------

section TpOrder
variable {Tok : Type} [DecidableEq Tok]

/-- 3-component semantic subtyping on `(nullable, first, flast)` (ignoring `guarded`). -/
structure TpLe (t1 t2 : Tp Tok) : Prop where
  null  : t1.nullable = true → t2.nullable = true
  first : ∀ t, TokSet.mem t t1.first = true → TokSet.mem t t2.first = true
  flast : ∀ t, TokSet.mem t t1.flast = true → TokSet.mem t t2.flast = true

/-- 4-component lattice order including `guarded` (used for Kleene fixed-point termination).
    `guarded` is ordered antithetically (`true ⊑ false`, i.e., `unguarded = !guarded` grows
    monotonically from `false` to `true`) so that `tConcat` is unconditionally monotone in `TpLe4`
    even when `t1.nullable` increases under full LL(1) sequencing. -/
structure TpLe4 (t1 t2 : Tp Tok) : Prop extends TpLe t1 t2 where
  guard : t2.guarded = true → t1.guarded = true

/-- Set-based equivalence on `(nullable, first, flast)`. -/
def TpEquiv (t1 t2 : Tp Tok) : Prop :=
  TpLe t1 t2 ∧ TpLe t2 t1

theorem tpLe_refl (t : Tp Tok) : TpLe t t :=
  ⟨id, fun _ h => h, fun _ h => h⟩

theorem tpLe_trans {t1 t2 t3 : Tp Tok} (h12 : TpLe t1 t2) (h23 : TpLe t2 t3) : TpLe t1 t3 :=
  ⟨fun h => h23.null (h12.null h),
   fun t h => h23.first t (h12.first t h),
   fun t h => h23.flast t (h12.flast t h)⟩

theorem tpLe4_refl (t : Tp Tok) : TpLe4 t t :=
  ⟨tpLe_refl t, id⟩

theorem tpLe4_trans {t1 t2 t3 : Tp Tok} (h12 : TpLe4 t1 t2) (h23 : TpLe4 t2 t3) : TpLe4 t1 t3 :=
  ⟨tpLe_trans h12.toTpLe h23.toTpLe, fun h => h12.guard (h23.guard h)⟩

theorem tpLe_bot (g : Bool) (t : Tp Tok) : TpLe { Tp.tBot with guarded := g } t :=
  ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem tpLe4_tMin (t : Tp Tok) : TpLe4 Tp.tMin t :=
  ⟨tpLe_bot true t, fun _ => rfl⟩

theorem tpEquiv_refl (t : Tp Tok) : TpEquiv t t := ⟨tpLe_refl t, tpLe_refl t⟩
theorem tpEquiv_symm {t1 t2 : Tp Tok} (h : TpEquiv t1 t2) : TpEquiv t2 t1 := ⟨h.2, h.1⟩
theorem tpEquiv_trans {t1 t2 t3 : Tp Tok} (h12 : TpEquiv t1 t2) (h23 : TpEquiv t2 t3) :
    TpEquiv t1 t3 := ⟨tpLe_trans h12.1 h23.1, tpLe_trans h23.2 h12.2⟩

theorem tpEquiv_of_tpEq {t1 t2 : Tp Tok} (h : Tp.tpEq t1 t2 = true) : TpEquiv t1 t2 :=
  ⟨⟨fun hn => Tp.tpEq_null h ▸ hn,
    fun t ht => Tp.tpEq_first h t ▸ ht,
    fun t ht => Tp.tpEq_flast h t ▸ ht⟩,
   ⟨fun hn => (Tp.tpEq_null h).symm ▸ hn,
    fun t ht => (Tp.tpEq_first h t).symm ▸ ht,
    fun t ht => (Tp.tpEq_flast h t).symm ▸ ht⟩⟩

theorem tpLe4_of_tpEq {t1 t2 : Tp Tok} (h : Tp.tpEq t1 t2 = true) :
    TpLe4 t1 t2 ∧ TpLe4 t2 t1 :=
  let hEq := tpEquiv_of_tpEq h
  let hG := Tp.tpEq_guard h
  ⟨⟨hEq.1, fun hg => hG.symm ▸ hg⟩, ⟨hEq.2, fun hg => hG ▸ hg⟩⟩

theorem tpLe_isEmpty_of_right {t1 t2 : Tp Tok} (hLe : TpLe t1 t2)
    (hEmp : Tp.isEmptyType t2 = true) : Tp.isEmptyType t1 = true := by
  rcases Tp.isEmptyType_iff.mp hEmp with ⟨hN2, hF2, hFl2⟩
  refine Tp.isEmptyType_iff.mpr ⟨?_, ?_, ?_⟩
  · cases h : t1.nullable with
    | false => rfl
    | true => rw [hLe.null h] at hN2; cases hN2
  · exact List.isEmpty_iff.mp (TokSet.isEmpty_eq_true_of_no_mem fun t ht => by
      have := hLe.first t ht; simp [hF2] at this)
  · exact List.isEmpty_iff.mp (TokSet.isEmpty_eq_true_of_no_mem fun t ht => by
      have := hLe.flast t ht; simp [hFl2] at this)

theorem tpLe_not_isEmpty_of_left {t1 t2 : Tp Tok} (hLe : TpLe t1 t2)
    (hNe : Tp.isEmptyType t1 = false) : Tp.isEmptyType t2 = false := by
  cases h : Tp.isEmptyType t2 with
  | false => rfl
  | true => rw [tpLe_isEmpty_of_right hLe h] at hNe; cases hNe

theorem tpLe_separable_left {p1 p2 q : Tp Tok} (hLe : TpLe p1 p2)
    (hSep : Tp.separable p2 q = true) : Tp.separable p1 q = true := by
  unfold Tp.separable
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨(TokSet.disjoint_iff p1.flast q.first).mpr fun t ⟨h1, h2⟩ =>
            Tp.separable_disjoint_flast_first hSep t ⟨hLe.flast t h1, h2⟩, ?_⟩
  cases hn : p1.nullable with
  | false => rfl
  | true => have := hLe.null hn; rw [Tp.separable_not_left_nullable hSep] at this; cases this

theorem tpLe_separable_right {p q1 q2 : Tp Tok} (hLe : TpLe q1 q2)
    (hSep : Tp.separable p q2 = true) : Tp.separable p q1 = true := by
  unfold Tp.separable
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨(TokSet.disjoint_iff p.flast q1.first).mpr fun t ⟨h1, h2⟩ =>
           Tp.separable_disjoint_flast_first hSep t ⟨h1, hLe.first t h2⟩,
         Tp.separable_not_left_nullable hSep⟩

theorem tpLe_seqSeparable_left {p1 p2 q : Tp Tok} (hLe : TpLe p1 p2)
    (hSep : Tp.seqSeparable p2 q = true) : Tp.seqSeparable p1 q = true := by
  unfold Tp.seqSeparable
  simp only [Bool.and_eq_true]
  refine ⟨(TokSet.disjoint_iff p1.flast q.first).mpr fun t ⟨h1, h2⟩ =>
            Tp.seqSeparable_disjoint_flast_first hSep t ⟨hLe.flast t h1, h2⟩, ?_⟩
  cases hN1 : p1.nullable with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    exact (TokSet.disjoint_iff p1.first q.first).mpr fun t ⟨h1, h2⟩ =>
      Tp.seqSeparable_disjoint_first_of_nullable hSep (hLe.null hN1) t ⟨hLe.first t h1, h2⟩

theorem tpLe_seqSeparable_right {p q1 q2 : Tp Tok} (hLe : TpLe q1 q2)
    (hSep : Tp.seqSeparable p q2 = true) : Tp.seqSeparable p q1 = true := by
  unfold Tp.seqSeparable
  simp only [Bool.and_eq_true]
  refine ⟨(TokSet.disjoint_iff p.flast q1.first).mpr fun t ⟨h1, h2⟩ =>
            Tp.seqSeparable_disjoint_flast_first hSep t ⟨h1, hLe.first t h2⟩, ?_⟩
  cases hN : p.nullable with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    exact (TokSet.disjoint_iff p.first q1.first).mpr fun t ⟨h1, h2⟩ =>
      Tp.seqSeparable_disjoint_first_of_nullable hSep hN t ⟨h1, hLe.first t h2⟩

/-- Unconditional monotonicity of `Tp.tConcat` in both arguments. -/
theorem tpLe_tConcat {a1 a2 b1 b2 : Tp Tok} (ha : TpLe a1 a2) (hb : TpLe b1 b2) :
    TpLe (Tp.tConcat a1 b1) (Tp.tConcat a2 b2) := by
  unfold Tp.tConcat
  cases hEa1 : Tp.isEmptyType a1 with
  | true => simp only [Bool.true_or, ↓reduceIte]; exact tpLe_bot _ _
  | false =>
    cases hEb1 : Tp.isEmptyType b1 with
    | true => simp only [Bool.or_true, ↓reduceIte]; exact tpLe_bot _ _
    | false =>
      have hEa2 := tpLe_not_isEmpty_of_left ha hEa1
      have hEb2 := tpLe_not_isEmpty_of_left hb hEb1
      simp only [hEa2, hEb2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro hn; simp only [Bool.and_eq_true] at hn ⊢; exact ⟨ha.null hn.1, hb.null hn.2⟩
      · intro x hx
        cases hNa1 : a1.nullable with
        | false =>
          simp only [hNa1, Bool.false_eq_true, ↓reduceIte, TokSet.mem_union, TokSet.mem_empty,
            Bool.or_false] at hx
          simp [ha.first x hx]
        | true =>
          have hNa2 := ha.null hNa1
          simp only [hNa1, hNa2, ↓reduceIte, TokSet.mem_union, Bool.or_eq_true] at hx ⊢
          exact hx.imp (ha.first x) (hb.first x)
      · intro x hx
        cases hNb1 : b1.nullable with
        | false =>
          simp only [hNb1, Bool.false_eq_true, ↓reduceIte, TokSet.mem_union, TokSet.mem_empty,
            Bool.or_false] at hx
          simp [hb.flast x hx]
        | true =>
          have hNb2 := hb.null hNb1
          simp only [hNb1, hNb2, ↓reduceIte, TokSet.mem_union, Bool.or_eq_true] at hx ⊢
          rcases hx with h1 | h2 | h3
          · exact .inl (hb.flast x h1)
          · exact .inr (.inl (hb.first x h2))
          · exact .inr (.inr (ha.flast x h3))

theorem tpLe_tDisj {a1 a2 b1 b2 : Tp Tok} (ha : TpLe a1 a2) (hb : TpLe b1 b2) :
    TpLe (Tp.tDisj a1 b1) (Tp.tDisj a2 b2) :=
  ⟨fun hn => by simp only [Tp.tDisj, Bool.or_eq_true] at hn ⊢; exact hn.imp ha.null hb.null,
   fun x hx => by simp only [Tp.tDisj, TokSet.mem_union, Bool.or_eq_true] at hx ⊢; exact hx.imp (ha.first x) (hb.first x),
   fun x hx => by simp only [Tp.tDisj, TokSet.mem_union, Bool.or_eq_true] at hx ⊢; exact hx.imp (ha.flast x) (hb.flast x)⟩

theorem tpLe_tStar_mono {t1 t2 : Tp Tok} (h : TpLe t1 t2) : TpLe (Tp.tStar t1) (Tp.tStar t2) :=
  ⟨fun _ => rfl, h.first, fun t ht => by
    simp only [Tp.tStar, TokSet.mem_union, Bool.or_eq_true] at ht ⊢
    exact ht.imp (h.flast t) (h.first t)⟩

theorem tpLe4_tConcat {a1 a2 b1 b2 : Tp Tok} (ha : TpLe4 a1 a2) (hb : TpLe4 b1 b2) :
    TpLe4 (Tp.tConcat a1 b1) (Tp.tConcat a2 b2) :=
  ⟨tpLe_tConcat ha.toTpLe hb.toTpLe, by
    unfold Tp.tConcat
    by_cases h1 : (a1.isEmptyType || b1.isEmptyType) = true
    · by_cases h2 : (a2.isEmptyType || b2.isEmptyType) = true
      · simp only [h1, h2, ↓reduceIte]; exact ha.guard
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        intro hg; exact ha.guard hg.1
    · have h2 : (a2.isEmptyType || b2.isEmptyType) = false := by
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h1
        simp only [Bool.or_eq_false_iff]
        exact ⟨tpLe_not_isEmpty_of_left ha.toTpLe h1.1, tpLe_not_isEmpty_of_left hb.toTpLe h1.2⟩
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      intro ⟨hg2, hnr2⟩
      refine ⟨ha.guard hg2, ?_⟩
      cases hNa1 : a1.nullable with
      | false => rfl
      | true =>
        have hNa2 := ha.null hNa1
        simp only [hNa2, Bool.not_true, Bool.false_or] at hnr2
        simp [hb.guard hnr2]⟩

theorem tpLe4_tDisj {a1 a2 b1 b2 : Tp Tok} (ha : TpLe4 a1 a2) (hb : TpLe4 b1 b2) :
    TpLe4 (Tp.tDisj a1 b1) (Tp.tDisj a2 b2) :=
  ⟨tpLe_tDisj ha.toTpLe hb.toTpLe,
   fun hg => by simp only [Tp.tDisj, Bool.and_eq_true] at hg ⊢; exact ⟨ha.guard hg.1, hb.guard hg.2⟩⟩

theorem tpLe4_tStar {t1 t2 : Tp Tok} (h : TpLe4 t1 t2) : TpLe4 (Tp.tStar t1) (Tp.tStar t2) :=
  ⟨tpLe_tStar_mono h.toTpLe, h.guard⟩

theorem tpLe_right_tConcat_of_nullable {p q : Tp Tok}
    (hp : p.nullable = true) (hq : Tp.isEmptyType q = false) :
    TpLe q (Tp.tConcat p q) := by
  have hEp : Tp.isEmptyType p = false := by simp [Tp.isEmptyType, hp]
  unfold Tp.tConcat
  simp only [hEp, hq, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun hn => by simp [hp, hn],
         fun t ht => by simp [hp, ht],
         fun t ht => by simp [ht]⟩

theorem mem_first_tConcat_right_of_nullable {p q : Tp Tok} {c : Tok}
    (hp : p.nullable = true) (hc : TokSet.mem c q.first = true) :
    TokSet.mem c (Tp.tConcat p q).first = true :=
  (tpLe_right_tConcat_of_nullable hp (Tp.isEmpty_false_of_mem_first hc)).first c hc

theorem tpEquiv_tStar_congr {t1 t2 : Tp Tok} (h : TpEquiv t1 t2) :
    TpEquiv (Tp.tStar t1) (Tp.tStar t2) :=
  ⟨tpLe_tStar_mono h.1, tpLe_tStar_mono h.2⟩

theorem tpLe_tDisj_left (t1 t2 : Tp Tok) : TpLe t1 (Tp.tDisj t1 t2) :=
  ⟨fun h => by simp [Tp.tDisj, h],
   fun _ h => by simp [Tp.tDisj, h],
   fun _ h => by simp [Tp.tDisj, h]⟩

theorem tpLe_tDisj_right (t1 t2 : Tp Tok) : TpLe t2 (Tp.tDisj t1 t2) :=
  ⟨fun h => by simp [Tp.tDisj, h],
   fun _ h => by simp [Tp.tDisj, h],
   fun _ h => by simp [Tp.tDisj, h]⟩

theorem tpLe_tConcat_tStar {p tpB : Tp Tok} (hLe : TpLe p tpB)
    (hSep : Tp.separable tpB (Tp.tStar tpB) = true) :
    TpLe (Tp.tConcat p (Tp.tStar tpB)) (Tp.tStar tpB) := by
  have hNp : p.nullable = false := Tp.separable_not_left_nullable (tpLe_separable_left hLe hSep)
  unfold Tp.tConcat
  cases hEp : Tp.isEmptyType p with
  | true => simp only [Bool.true_or, ↓reduceIte]; exact tpLe_bot _ _
  | false =>
    have hEs : Tp.isEmptyType (Tp.tStar tpB) = false := by simp [Tp.isEmptyType, Tp.tStar]
    simp only [hEs, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hNp, Bool.false_and]
    refine ⟨(fun h => by cases h),
      fun t ht => by simp only [TokSet.mem_union, TokSet.mem_empty, Bool.or_false] at ht; exact hLe.first t ht,
      fun t ht => by
        simp only [Tp.tStar, ↓reduceIte, TokSet.mem_union, Bool.or_eq_true] at ht ⊢
        rcases ht with (h1 | h2) | (h3 | h4)
        · exact .inl h1
        · exact .inr h2
        · exact .inr h3
        · exact .inl (hLe.flast t h4)⟩

theorem tpEquiv_tConcat_emptyStar {tpS tpB : Tp Tok}
    (hEmpS : Tp.isEmptyType tpS = false)
    (hEmpB : Tp.isEmptyType tpB = true)
    (hSepS : Tp.separable tpS (Tp.tStar tpB) = true) :
    TpEquiv tpS (Tp.tConcat tpS (Tp.tStar tpB)) := by
  have hNS := Tp.separable_not_left_nullable hSepS
  rcases Tp.isEmptyType_iff.mp hEmpB with ⟨_, hBF, hBFl⟩
  have hEs : Tp.isEmptyType (Tp.tStar tpB) = false := by simp [Tp.isEmptyType, Tp.tStar]
  have hEqC : Tp.tConcat tpS (Tp.tStar tpB) =
      { nullable := tpS.nullable && (Tp.tStar tpB).nullable
        first := TokSet.union tpS.first (if tpS.nullable then (Tp.tStar tpB).first else [])
        flast := TokSet.union (Tp.tStar tpB).flast
                   (if (Tp.tStar tpB).nullable then TokSet.union (Tp.tStar tpB).first tpS.flast else [])
        guarded := tpS.guarded } := by
    simp [Tp.tConcat, hEmpS, hEs, hNS]
  rw [hEqC]
  refine ⟨⟨(fun h => by rw [hNS] at h; cases h),
           (fun t h => by simp [hNS, h]),
           (fun t h => by simp [Tp.tStar, hBF, hBFl, h])⟩,
          ⟨(fun h => by simp [hNS] at h),
           (fun t h => by simpa [hNS] using h),
           (fun t h => by simpa [Tp.tStar, hBF, hBFl] using h)⟩⟩

theorem mem_first_tConcat {p q : Tp Tok} {c : Tok}
    (hc : TokSet.mem c p.first = true) (hq : Tp.isEmptyType q = false) :
    TokSet.mem c (Tp.tConcat p q).first = true := by
  have hp := Tp.isEmpty_false_of_mem_first hc
  simp [Tp.tConcat, hp, hq, hc]

theorem mem_flast_tConcat_of_right_first {p q : Tp Tok}
    (hp : Tp.isEmptyType p = false) (hq : Tp.isEmptyType q = false)
    (hNq : q.nullable = true) {t : Tok} (ht : TokSet.mem t q.first = true) :
    TokSet.mem t (Tp.tConcat p q).flast = true := by
  simp [Tp.tConcat, hp, hq, hNq, ht]

theorem mem_flast_tConcat_of_left_flast {p q : Tp Tok}
    (hp : Tp.isEmptyType p = false) (hq : Tp.isEmptyType q = false)
    (hNq : q.nullable = true) {t : Tok} (ht : TokSet.mem t p.flast = true) :
    TokSet.mem t (Tp.tConcat p q).flast = true := by
  simp [Tp.tConcat, hp, hq, hNq, ht]

end TpOrder

end Lasp
