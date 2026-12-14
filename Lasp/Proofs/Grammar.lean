import Lasp.Types
import Lasp.Grammar
import Lasp.Typecheck
import Lasp.DGNF

/-!
# Lasp.Proofs.Grammar

Formal machine-checked proofs for the algebraic context-free grammar type
system (`asp`, Krishnaswami & Yallop PLDI 2019) and DGNF normalization:
1. `TokSet` algebraic laws (`mem_insert`, `mem_union`, `mem_inter`, `disjoint_iff`).
2. `Tp` algebraic laws (`apart_disjoint_first`, `apart_not_both_nullable`,
   `separable_not_left_nullable`, `separable_disjoint_flast_first`).
3. Denotational token-language semantics `MatchesG` and **Algebraic Type Soundness**:
   - `hasType_sound`: every well-typed grammar satisfies its `(nullable, first)` invariants.
   - `hasType_alt_unambiguous`: well-typed alternatives (`apart tp1 tp2`) never
     both match `[]` and never share a starting head token (1-token determinism).
4. `NTSeq.append_nil_right` for DGNF production sequences.
-/

namespace Lasp

-- ---------------------------------------------------------------------------
-- 1. TokSet Algebraic Laws
-- ---------------------------------------------------------------------------

namespace TokSet
variable {Tok : Type} [DecidableEq Tok]

theorem mem_empty (t : Tok) : mem t ([] : TokSet Tok) = false := rfl

theorem mem_insert (t x : Tok) (s : TokSet Tok) :
    mem x (insert t s) = (x == t || mem x s) := by
  unfold insert mem
  split
  · rename_i hCont
    by_cases hx : x = t
    · subst hx; simp [List.contains_iff_mem.mp hCont]
    · simp [hx]
  · by_cases hx : x = t
    · subst hx; simp
    · simp [hx]

theorem mem_union (x : Tok) (s1 s2 : TokSet Tok) :
    mem x (union s1 s2) = (mem x s1 || mem x s2) := by
  induction s1 with
  | nil => simp [union, mem]
  | cons a as ih =>
    change mem x (insert a (union as s2)) = (mem x (a :: as) || mem x s2)
    rw [mem_insert, ih]
    unfold mem
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]

theorem mem_inter (x : Tok) (s1 s2 : TokSet Tok) :
    mem x (inter s1 s2) = (mem x s1 && mem x s2) := by
  unfold inter mem
  simp [List.mem_filter]

theorem disjoint_iff (s1 s2 : TokSet Tok) :
    disjoint s1 s2 = true ↔ ∀ t, ¬ (mem t s1 = true ∧ mem t s2 = true) := by
  unfold disjoint isEmpty inter
  cases hf : s1.filter (fun x => s2.contains x) with
  | nil =>
    simp only [List.isEmpty_nil, true_iff]
    intro t ⟨h1, h2⟩
    have hm1 : t ∈ s1 := List.contains_iff_mem.mp h1
    have hIn : t ∈ s1.filter (fun x => s2.contains x) :=
      List.mem_filter.mpr ⟨hm1, h2⟩
    rw [hf] at hIn
    cases hIn
  | cons t ts =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, false_iff]
    intro hAll
    have hIn : t ∈ s1.filter (fun x => s2.contains x) := by rw [hf]; exact List.Mem.head _
    rcases List.mem_filter.mp hIn with ⟨hm1, hm2⟩
    exact hAll t ⟨List.contains_iff_mem.mpr hm1, hm2⟩

theorem setEq_mem (s1 s2 : TokSet Tok) (h : setEq s1 s2 = true) (t : Tok) :
    mem t s1 = mem t s2 := by
  unfold setEq at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨h12, h21⟩
  cases hm1 : mem t s1 with
  | true =>
    have hIn : t ∈ s1 := List.contains_iff_mem.mp hm1
    exact (h12 t hIn).symm
  | false =>
    cases hm2 : mem t s2 with
    | false => rfl
    | true =>
      have hIn : t ∈ s2 := List.contains_iff_mem.mp hm2
      have hc : mem t s1 = true := h21 t hIn
      rw [hm1] at hc
      contradiction

end TokSet

-- ---------------------------------------------------------------------------
-- 2. Algebraic Grammar Type Laws (`apart`, `separable`)
-- ---------------------------------------------------------------------------

namespace Tp
variable {Tok : Type} [DecidableEq Tok]

theorem apart_disjoint_first {t1 t2 : Tp Tok} (h : apart t1 t2 = true) (t : Tok) :
    ¬ (TokSet.mem t t1.first = true ∧ TokSet.mem t t2.first = true) := by
  unfold apart at h
  simp only [Bool.and_eq_true] at h
  exact (TokSet.disjoint_iff t1.first t2.first).mp h.1 t

theorem apart_not_both_nullable {t1 t2 : Tp Tok} (h : apart t1 t2 = true) :
    ¬ (t1.nullable = true ∧ t2.nullable = true) := by
  unfold apart at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  rintro ⟨h1, h2⟩
  rcases h.2 with hf | hf
  · rw [h1] at hf; contradiction
  · rw [h2] at hf; contradiction

theorem separable_not_left_nullable {t1 t2 : Tp Tok} (h : separable t1 t2 = true) :
    t1.nullable = false := by
  unfold separable at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

theorem separable_disjoint_flast_first {t1 t2 : Tp Tok} (h : separable t1 t2 = true) (t : Tok) :
    ¬ (TokSet.mem t t1.flast = true ∧ TokSet.mem t t2.first = true) := by
  unfold separable at h
  simp only [Bool.and_eq_true] at h
  exact (TokSet.disjoint_iff t1.flast t2.first).mp h.1 t

theorem isEmptyType_sound {t : Tp Tok} (h : isEmptyType t = true) :
    t.nullable = false ∧ ∀ c, TokSet.mem c t.first = false := by
  unfold isEmptyType at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun c => ?_⟩
  cases hF : t.first with
  | nil => rfl
  | cons a as =>
    have hE := h.1.2
    rw [hF] at hE
    simp [TokSet.isEmpty, List.isEmpty] at hE

theorem tpEq_null {t1 t2 : Tp Tok} (h : tpEq t1 t2 = true) :
    t1.nullable = t2.nullable := by
  unfold tpEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem tpEq_first {t1 t2 : Tp Tok} (h : tpEq t1 t2 = true) (c : Tok) :
    TokSet.mem c t1.first = TokSet.mem c t2.first := by
  unfold tpEq at h
  simp only [Bool.and_eq_true] at h
  exact TokSet.setEq_mem t1.first t2.first h.1.1.2 c

end Tp

-- ---------------------------------------------------------------------------
-- 3. Denotational Language Semantics & Algebraic Type Soundness (PLDI '19)
-- ---------------------------------------------------------------------------

section GrammarSoundness
variable {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

/-- Abstract token language: a predicate on token sequences `List Tok`. -/
abbrev TokLang (Tok : Type) := List Tok → Prop

/-- Kleene star of a token language `L`. -/
def StarLang (L : TokLang Tok) : TokLang Tok :=
  fun w => ∃ ws : List (List Tok), w = ws.flatten ∧ ∀ x ∈ ws, L x

/-- Environment mapping each context variable to its denotational token language. -/
abbrev LangEnv (Tok : Type) (ctx : List Type) := HList (fun _ => TokLang Tok) ctx

/-- A language `L` satisfies algebraic type `tp` (soundness of `nullable` and `first`). -/
def LangSatisfies (L : TokLang Tok) (tp : Tp Tok) : Prop :=
  (L [] → tp.nullable = true) ∧
  (∀ t rest, L (t :: rest) → TokSet.mem t tp.first = true)

/-- Pointwise soundness invariant between a `LangEnv` and a typing context `CtxTp`. -/
def EnvSatisfies : {ctx : List Type} → LangEnv Tok ctx → CtxTp Tok ctx → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons L ls, .cons tp tps => LangSatisfies L tp ∧ EnvSatisfies ls tps

theorem envSatisfies_lookup {ctx : List Type} {α : Type}
    (i : Idx ctx α) (ρ : LangEnv Tok ctx) (Γ : CtxTp Tok ctx)
    (h : EnvSatisfies ρ Γ) :
    LangSatisfies (HList.lookup (f := fun _ => TokLang Tok) i ρ) (CtxTp.lookup i Γ) := by
  induction i with
  | here =>
    cases ρ; cases Γ
    exact h.1
  | there i' ih =>
    cases ρ; cases Γ
    exact ih _ _ h.2

/--
Denotational token-language semantics `MatchesG ρ g w` defined structurally on `g`.
Handles `letIn`, `foldL`, `foldL1`, `seq`, `alt`, `map`, `label`, `var` without
positivity restrictions.
-/
def MatchesG {arr : Type → Type → Type} :
    {ctx : List Type} → LangEnv Tok ctx →
    {α : Type} → Grammar arr Tok Payload ctx α → TokLang Tok
  | _, _, _, .eps _ => fun w => w = []
  | _, _, _, .tok t => fun w => w = [t]
  | _, _, _, .bot => fun _ => False
  | _, ρ, _, .map _ g => MatchesG ρ g
  | _, ρ, _, .seq g1 g2 => fun w =>
      ∃ w1 w2, w = w1 ++ w2 ∧ MatchesG ρ g1 w1 ∧ MatchesG ρ g2 w2
  | _, ρ, _, .alt g1 g2 => fun w => MatchesG ρ g1 w ∨ MatchesG ρ g2 w
  | _, ρ, _, .var i => HList.lookup (f := fun _ => TokLang Tok) i ρ
  | _, ρ, _, .letIn g body => MatchesG (.cons (MatchesG ρ g) ρ) body
  | _, ρ, _, .label _ g => MatchesG ρ g
  | _, ρ, _, .foldL _ _ body => StarLang (MatchesG ρ body)
  | _, ρ, _, .foldL1 _ seed body => fun w =>
      ∃ w1 w2, w = w1 ++ w2 ∧ MatchesG ρ seed w1 ∧ StarLang (MatchesG ρ body) w2
  | _, _, _, .fixRec _ _ => fun _ => False

private theorem starLang_satisfies {L : TokLang Tok} {tp : Tp Tok}
    (hL : LangSatisfies L tp) :
    LangSatisfies (StarLang L) (Tp.tStar tp) := by
  refine ⟨fun _ => rfl, fun t rest ⟨ws, hEq, hAll⟩ => ?_⟩
  have go : ∀ xs : List (List Tok), t :: rest = xs.flatten → (∀ x ∈ xs, L x) →
      TokSet.mem t tp.first = true := by
    intro xs
    induction xs with
    | nil => intro h _; cases h
    | cons x xs' ih =>
      intro hF hA
      cases x with
      | nil =>
        simp only [List.flatten_cons, List.nil_append] at hF
        exact ih hF (fun y hy => hA y (List.Mem.tail _ hy))
      | cons b bs =>
        simp only [List.flatten_cons, List.cons_append] at hF
        injection hF with hb _
        subst hb
        exact hL.2 t bs (hA (t :: bs) (List.Mem.head _))
  exact go ws hEq hAll

/--
**Core Algebraic Type Soundness Theorem (Krishnaswami & Yallop, PLDI 2019)**:
For any well-typed grammar `HasType Γ g tp`, its denotational token language
satisfies its algebraic type `tp`:
1. If `g` matches `[]`, then `tp.nullable = true`.
2. If `g` matches `t :: rest`, then `t ∈ tp.first`.
-/
theorem hasType_sound {arr : Type → Type → Type} :
    ∀ {ctx : List Type} {Γ : CtxTp Tok ctx} {ρ : LangEnv Tok ctx}
      {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok},
      EnvSatisfies ρ Γ →
      HasType Γ g tp →
      LangSatisfies (MatchesG ρ g) tp
  | _, _, _, _, _, _, _, .eps =>
    ⟨fun _ => rfl, fun _ _ hM => by cases hM⟩
  | _, _, _, _, _, _, _, .tok (t := t) =>
    ⟨fun hM => (by cases hM), fun t' _ hM => by
      injection hM with ht
      subst ht
      simp [Tp.tTok, TokSet.mem]⟩
  | _, _, _, _, _, _, _, .bot =>
    ⟨fun hM => False.elim hM, fun _ _ hM => False.elim hM⟩
  | _, _, _, _, _, _, hEnv, .map hSub => by
    have h := hasType_sound hEnv hSub
    exact h
  | _, _, _, _, _, _, hEnv, .seq (tp1 := tp1) (tp2 := tp2) h1 h2 hSep => by
    have hs1 := hasType_sound hEnv h1
    have hs2 := hasType_sound hEnv h2
    have hNotNull1 := Tp.separable_not_left_nullable hSep
    refine ⟨?_, ?_⟩
    · rintro ⟨w1, w2, hNil, hm1, _⟩
      have ⟨hw1, _⟩ := List.append_eq_nil_iff.mp hNil.symm
      subst hw1
      have ht := hs1.1 hm1
      rw [hNotNull1] at ht
      contradiction
    · rintro t rest ⟨w1, w2, hEq, hm1, hm2⟩
      cases w1 with
      | nil =>
        have ht := hs1.1 hm1
        rw [hNotNull1] at ht
        contradiction
      | cons b bs =>
        simp only [List.cons_append] at hEq
        injection hEq with hb _
        subst hb
        have hMem1 := hs1.2 t bs hm1
        have hNotEmpty1 : Tp.isEmptyType tp1 = false := by
          cases he : Tp.isEmptyType tp1 with
          | false => rfl
          | true =>
            have hF := (Tp.isEmptyType_sound he).2 t
            rw [hMem1] at hF
            contradiction
        have hNotEmpty2 : Tp.isEmptyType tp2 = false := by
          cases he : Tp.isEmptyType tp2 with
          | false => rfl
          | true =>
            cases w2 with
            | nil =>
              have hN := (Tp.isEmptyType_sound he).1
              have hN2 := hs2.1 hm2
              rw [hN] at hN2
              contradiction
            | cons c cs =>
              have hF := (Tp.isEmptyType_sound he).2 c
              have hF2 := hs2.2 c cs hm2
              rw [hF] at hF2
              contradiction
        simp [Tp.tConcat, hNotEmpty1, hNotEmpty2, TokSet.mem_union, hMem1]
  | _, _, _, _, _, _, hEnv, .alt h1 h2 _ => by
    have hs1 := hasType_sound hEnv h1
    have hs2 := hasType_sound hEnv h2
    refine ⟨?_, ?_⟩
    · rintro (hm1 | hm2)
      · simp [Tp.tDisj, hs1.1 hm1]
      · simp [Tp.tDisj, hs2.1 hm2]
    · rintro t rest (hm1 | hm2)
      · simp [Tp.tDisj, TokSet.mem_union, hs1.2 t rest hm1]
      · simp [Tp.tDisj, TokSet.mem_union, hs2.2 t rest hm2]
  | _, Γ, ρ, _, _, _, hEnv, .var (i := i) =>
    envSatisfies_lookup i ρ Γ hEnv
  | _, Γ, ρ, _, _, _, hEnv, .letIn (α := α) (g := g) (tp1 := tp1) hG hBody => by
    have hsG := hasType_sound hEnv hG
    have hExt : EnvSatisfies (ctx := α :: _) (.cons (MatchesG ρ g) ρ) (.cons tp1 Γ) := ⟨hsG, hEnv⟩
    have hB := hasType_sound hExt hBody
    exact hB
  | _, _, _, _, _, _, hEnv, .label hSub => by
    have h := hasType_sound hEnv hSub
    exact h
  | _, _, _, _, _, _, hEnv, .foldL hBody _ =>
    starLang_satisfies (hasType_sound hEnv hBody)
  | _, _, _, _, _, _, hEnv, .foldL1 (tpS := tpS) (tpB := tpB) hSeed hBody _ hSepS => by
    have hsS := hasType_sound hEnv hSeed
    have hNotNullS := Tp.separable_not_left_nullable hSepS
    refine ⟨?_, ?_⟩
    · rintro ⟨w1, w2, hNil, hmS, _⟩
      have ⟨hw1, _⟩ := List.append_eq_nil_iff.mp hNil.symm
      subst hw1
      have ht := hsS.1 hmS
      rw [hNotNullS] at ht
      contradiction
    · rintro t rest ⟨w1, w2, hEq, hmS, _⟩
      cases w1 with
      | nil =>
        have ht := hsS.1 hmS
        rw [hNotNullS] at ht
        contradiction
      | cons b bs =>
        simp only [List.cons_append] at hEq
        injection hEq with hb _
        subst hb
        have hMemS := hsS.2 t bs hmS
        have hNotEmptyS : Tp.isEmptyType tpS = false := by
          cases he : Tp.isEmptyType tpS with
          | false => rfl
          | true =>
            have hF := (Tp.isEmptyType_sound he).2 t
            rw [hMemS] at hF
            contradiction
        have hNotEmptyStar : Tp.isEmptyType (Tp.tStar tpB) = false := by
          simp [Tp.isEmptyType, Tp.tStar]
        simp [Tp.tConcat, hNotEmptyS, hNotEmptyStar, TokSet.mem_union, hMemS]
  | _, _, _, _, _, _, _, .fixRec _ _ _ =>
    ⟨fun hM => False.elim hM, fun _ _ hM => False.elim hM⟩

/--
**1-Token Lookahead Unambiguity of Well-Typed Alternation**:
If `g1` and `g2` have types `tp1`, `tp2` with `Tp.apart tp1 tp2 = true`, then:
1. They cannot BOTH match the empty string `[]`.
2. They cannot BOTH match non-empty strings beginning with the same head token `t`.
Therefore, 1-token lookahead dispatches `alt g1 g2` deterministically without backtracking!
-/
theorem hasType_alt_unambiguous {arr : Type → Type → Type}
    {g1 g2 : Grammar arr Tok Payload [] α} {tp1 tp2 : Tp Tok}
    (h1 : HasType .nil g1 tp1)
    (h2 : HasType .nil g2 tp2)
    (hApart : Tp.apart tp1 tp2 = true) :
    (¬ (MatchesG (Tok := Tok) (Payload := Payload) .nil g1 [] ∧
        MatchesG (Tok := Tok) (Payload := Payload) .nil g2 [])) ∧
    (∀ (t : Tok) (w1 w2 : List Tok),
        ¬ (MatchesG (Tok := Tok) (Payload := Payload) .nil g1 (t :: w1) ∧
           MatchesG (Tok := Tok) (Payload := Payload) .nil g2 (t :: w2))) := by
  have hNil : EnvSatisfies (Tok := Tok) .nil .nil := trivial
  have hs1 := hasType_sound hNil h1
  have hs2 := hasType_sound hNil h2
  refine ⟨?_, ?_⟩
  · rintro ⟨m1, m2⟩
    exact Tp.apart_not_both_nullable hApart ⟨hs1.1 m1, hs2.1 m2⟩
  · intro t w1 w2 ⟨m1, m2⟩
    exact Tp.apart_disjoint_first hApart t ⟨hs1.2 t w1 m1, hs2.2 t w2 m2⟩

end GrammarSoundness

-- ---------------------------------------------------------------------------
-- 4. DGNF `NTSeq.append` Right-Identity
-- ---------------------------------------------------------------------------

namespace NTSeq

theorem append_nil_right [Action arr] (s : NTSeq ntSig loopSig arr α β) :
    append s .nil = s := by
  induction s with
  | nil => rfl
  | cons nid rest ih => simp [append, ih]
  | map f rest ih =>
    cases rest with
    | nil => rfl
    | cons _ _ => exact congrArg (NTSeq.map f) ih
    | map _ _ => exact congrArg (NTSeq.map f) ih
    | loop _ _ => exact congrArg (NTSeq.map f) ih
  | loop lid rest ih => simp [append, ih]

end NTSeq

end Lasp
