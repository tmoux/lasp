import Lasp.Types
import Lasp.Grammar
import Lasp.Typecheck
import Lasp.DGNF
import Lasp.Fusion
import Lasp.Proofs.Fusion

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

section GrammarSemantics
variable {Tok : Type} {Payload : Tok → Type}

/-- Abstract token language: a predicate on token sequences `List Tok`. -/
abbrev TokLang (Tok : Type) := List Tok → Prop

/-- Kleene star of a token language `L`. -/
def StarLang (L : TokLang Tok) : TokLang Tok :=
  fun w => ∃ ws : List (List Tok), w = ws.flatten ∧ ∀ x ∈ ws, L x

/-- Environment mapping each context variable to its denotational token language. -/
abbrev LangEnv (Tok : Type) (ctx : List Type) := HList (fun _ => TokLang Tok) ctx

/-- Look up the `idx`-th binding in a `RecBinds` telescope. -/
def lookupRecBind {arr : Type → Type → Type} {fullCtx : List Type} :
    {recs : List Type} → {α : Type} → Idx recs α →
    RecBinds arr Tok Payload fullCtx recs → Grammar arr Tok Payload fullCtx α
  | _ :: _, _, .here, .cons g _ => g
  | _ :: _, _, .there i, .cons _ rest => lookupRecBind i rest

/-- Build a `LangEnv` over `sub` by evaluating each index through `f : Ren sub recs`. -/
def buildLangEnv {recs : List Type}
    (eval : ∀ {α : Type}, Idx recs α → TokLang Tok) :
    {sub : List Type} → Ren sub recs → LangEnv Tok sub
  | [], _ => .nil
  | _ :: _, f => .cons (eval (f .here)) (buildLangEnv eval (fun i => f (.there i)))

theorem lookup_buildLangEnv {recs : List Type}
    (eval : ∀ {α : Type}, Idx recs α → TokLang Tok) :
    {sub : List Type} → {α : Type} → (i : Idx sub α) → (f : Ren sub recs) →
    HList.lookup (f := fun _ => TokLang Tok) i (buildLangEnv eval f) = eval (f i)
  | _ :: _, _, .here, _ => rfl
  | _ :: _, _, .there i', f => lookup_buildLangEnv eval i' (fun j => f (.there j))

theorem lookup_hlist_append_left {f : Type → Type u} {xs ys : List Type} {α : Type}
    (i : Idx xs α) (a : HList f xs) (b : HList f ys) :
    HList.lookup (Idx.extendSuffix i) (HList.append a b) = HList.lookup i a := by
  induction i with
  | here => cases a; rfl
  | there i' ih => cases a; exact ih _

theorem lookup_hlist_append_right {f : Type → Type u} {xs ys : List Type} {α : Type}
    (i : Idx ys α) (a : HList f xs) (b : HList f ys) :
    HList.lookup (Idx.weakenPrefix xs i) (HList.append a b) = HList.lookup i b := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Pointwise inclusion on `LangEnv`. -/
def EnvLe {ctx : List Type} (ρ1 ρ2 : LangEnv Tok ctx) : Prop :=
  ∀ {α : Type} (i : Idx ctx α) (w : List Tok),
    HList.lookup (f := fun _ => TokLang Tok) i ρ1 w →
    HList.lookup (f := fun _ => TokLang Tok) i ρ2 w

theorem EnvLe.refl {ctx : List Type} (ρ : LangEnv Tok ctx) : EnvLe (Tok := Tok) ρ ρ :=
  fun _ _ h => h

theorem EnvLe.cons {ctx : List Type} {α : Type} {L1 L2 : TokLang Tok}
    {ρ1 ρ2 : LangEnv Tok ctx}
    (hL : ∀ w, L1 w → L2 w) (hρ : EnvLe ρ1 ρ2) :
    EnvLe (ctx := α :: ctx) (.cons L1 ρ1) (.cons L2 ρ2) := by
  intro β i w hw
  cases i with
  | here => exact hL w hw
  | there i' => exact hρ i' w hw

theorem EnvLe.append {xs ys : List Type} {a1 a2 : LangEnv Tok xs} {b1 b2 : LangEnv Tok ys}
    (ha : EnvLe a1 a2) (hb : EnvLe b1 b2) :
    EnvLe (HList.append a1 b1) (HList.append a2 b2) := by
  induction xs with
  | nil => cases a1; cases a2; exact hb
  | cons α rest ih =>
    cases a1; cases a2
    exact EnvLe.cons (α := α) (fun w hw => ha .here w hw)
      (ih (fun i w hw => ha (.there i) w hw))

/-- Pointwise directed union of a chain of environments `ρChain : Nat → LangEnv Tok ctx`. -/
def envSup {ctx : List Type} (ρChain : Nat → LangEnv Tok ctx) : LangEnv Tok ctx :=
  buildLangEnv (fun i w => ∃ k, HList.lookup (f := fun _ => TokLang Tok) i (ρChain k) w) Ren.id

theorem lookup_envSup {ctx : List Type} (ρChain : Nat → LangEnv Tok ctx)
    {α : Type} (i : Idx ctx α) (w : List Tok) :
    HList.lookup (f := fun _ => TokLang Tok) i (envSup ρChain) w ↔
    ∃ k, HList.lookup (f := fun _ => TokLang Tok) i (ρChain k) w := by
  unfold envSup
  rw [lookup_buildLangEnv]
  rfl

/-- Parameterized structural denotational semantics of `Grammar` given an oracle `fixEval`
    for `fixRec` nodes. -/
def MatchesGWith {arr : Type → Type → Type}
    (fixEval : ∀ {ctx recs : List Type} {α : Type},
      LangEnv Tok ctx → RecBinds arr Tok Payload (recs ++ ctx) recs →
      Idx recs α → TokLang Tok) :
    {ctx : List Type} → LangEnv Tok ctx →
    {α : Type} → Grammar arr Tok Payload ctx α → TokLang Tok
  | _, _, _, .eps _ => fun w => w = []
  | _, _, _, .tok t => fun w => w = [t]
  | _, _, _, .bot => fun _ => False
  | _, ρ, _, .map _ g => MatchesGWith fixEval ρ g
  | _, ρ, _, .seq g1 g2 => fun w =>
      ∃ w1 w2, w = w1 ++ w2 ∧ MatchesGWith fixEval ρ g1 w1 ∧ MatchesGWith fixEval ρ g2 w2
  | _, ρ, _, .alt g1 g2 => fun w =>
      MatchesGWith fixEval ρ g1 w ∨ MatchesGWith fixEval ρ g2 w
  | _, ρ, _, .var i => HList.lookup (f := fun _ => TokLang Tok) i ρ
  | _, ρ, _, .letIn g body =>
      MatchesGWith fixEval (.cons (MatchesGWith fixEval ρ g) ρ) body
  | _, ρ, _, .label _ g => MatchesGWith fixEval ρ g
  | _, ρ, _, .foldL _ _ body => StarLang (MatchesGWith fixEval ρ body)
  | _, ρ, _, .foldL1 _ seed body => fun w =>
      ∃ w1 w2, w = w1 ++ w2 ∧ MatchesGWith fixEval ρ seed w1 ∧
        StarLang (MatchesGWith fixEval ρ body) w2
  | _, ρ, _, .fixRec binds idx => fixEval ρ binds idx

/-- Kleene `k`-step approximant of `MatchesG` (exact least fixed point for mutually recursive `fixRec`). -/
def MatchesGStep {arr : Type → Type → Type} :
    Nat → {ctx : List Type} → LangEnv Tok ctx →
    {α : Type} → Grammar arr Tok Payload ctx α → TokLang Tok
  | 0 => MatchesGWith (fun _ _ _ _ => False)
  | k + 1 => MatchesGWith (fun ρ binds idx =>
      let recEnv := buildLangEnv (fun j => MatchesGStep k ρ (.fixRec binds j)) Ren.id
      MatchesGStep k (HList.append recEnv ρ) (lookupRecBind idx binds))

/--
Full least fixed-point denotational token-language semantics `MatchesG ρ g w`
covering ALL grammar combinators including mutually recursive `fixRec`.
-/
def MatchesG {arr : Type → Type → Type}
    {ctx : List Type} (ρ : LangEnv Tok ctx)
    {α : Type} (g : Grammar arr Tok Payload ctx α) : TokLang Tok :=
  fun w => ∃ k, MatchesGStep k ρ g w

private theorem starLang_mono {L1 L2 : TokLang Tok} (h : ∀ w, L1 w → L2 w)
    {w : List Tok} (hw : StarLang L1 w) : StarLang L2 w := by
  rcases hw with ⟨ws, hEq, hAll⟩
  exact ⟨ws, hEq, fun x hx => h x (hAll x hx)⟩

private theorem starLang_dirUnion {L : Nat → TokLang Tok}
    (hMono : ∀ {k1 k2 w}, k1 ≤ k2 → L k1 w → L k2 w)
    {w : List Tok} (hw : StarLang (fun x => ∃ k, L k x) w) :
    ∃ k, StarLang (L k) w := by
  rcases hw with ⟨ws, hEq, hAll⟩
  have hEx : ∃ k, ∀ x ∈ ws, L k x := by
    clear hEq w
    induction ws with
    | nil => exact ⟨0, fun _ h => by cases h⟩
    | cons a as ih =>
      rcases hAll a (List.Mem.head _) with ⟨k1, hk1⟩
      rcases ih (fun y hy => hAll y (List.Mem.tail _ hy)) with ⟨k2, hk2⟩
      refine ⟨max k1 k2, fun x hx => ?_⟩
      cases hx with
      | head => exact hMono (Nat.le_max_left k1 k2) hk1
      | tail _ hIn => exact hMono (Nat.le_max_right k1 k2) (hk2 x hIn)
  rcases hEx with ⟨k, hk⟩
  exact ⟨k, ws, hEq, hk⟩

theorem matchesGWith_mono {arr : Type → Type → Type}
    {fix1 fix2 : ∀ {ctx recs : List Type} {α : Type},
      LangEnv Tok ctx → RecBinds arr Tok Payload (recs ++ ctx) recs →
      Idx recs α → TokLang Tok}
    (hFix : ∀ {ctx recs : List Type} {α : Type}
      {ρ1 ρ2 : LangEnv Tok ctx} (binds : RecBinds arr Tok Payload (recs ++ ctx) recs)
      (idx : Idx recs α) (w : List Tok),
      EnvLe ρ1 ρ2 → fix1 ρ1 binds idx w → fix2 ρ2 binds idx w) :
    ∀ {ctx : List Type} {ρ1 ρ2 : LangEnv Tok ctx} {α : Type}
      (g : Grammar arr Tok Payload ctx α) {w : List Tok},
      EnvLe ρ1 ρ2 → MatchesGWith fix1 ρ1 g w → MatchesGWith fix2 ρ2 g w
  | _, _, _, _, .eps _, _, _, hw => hw
  | _, _, _, _, .tok _, _, _, hw => hw
  | _, _, _, _, .bot, _, _, hw => hw
  | _, _, _, _, .map _ g, _, hρ, hw => matchesGWith_mono hFix g hρ hw
  | _, _, _, _, .seq g1 g2, _, hρ, hw => by
      rcases hw with ⟨w1, w2, hEq, h1, h2⟩
      exact ⟨w1, w2, hEq, matchesGWith_mono hFix g1 hρ h1, matchesGWith_mono hFix g2 hρ h2⟩
  | _, _, _, _, .alt g1 g2, _, hρ, hw => by
      rcases hw with h1 | h2
      · exact Or.inl (matchesGWith_mono hFix g1 hρ h1)
      · exact Or.inr (matchesGWith_mono hFix g2 hρ h2)
  | _, _, _, _, .var i, _, hρ, hw => hρ i _ hw
  | _, _, _, _, .letIn (α := α) g body, _, hρ, hw =>
      matchesGWith_mono hFix body (EnvLe.cons (α := α) (fun _ h => matchesGWith_mono hFix g hρ h) hρ) hw
  | _, _, _, _, .label _ g, _, hρ, hw => matchesGWith_mono hFix g hρ hw
  | _, _, _, _, .foldL _ _ body, _, hρ, hw =>
      starLang_mono (fun _ h => matchesGWith_mono hFix body hρ h) hw
  | _, _, _, _, .foldL1 _ seed body, _, hρ, hw => by
      rcases hw with ⟨w1, w2, hEq, h1, h2⟩
      exact ⟨w1, w2, hEq, matchesGWith_mono hFix seed hρ h1,
        starLang_mono (fun _ h => matchesGWith_mono hFix body hρ h) h2⟩
  | _, _, _, _, .fixRec binds idx, _, hρ, hw => hFix binds idx _ hρ hw

theorem matchesGStep_mono {arr : Type → Type → Type} :
    ∀ {k1 k2 : Nat}, k1 ≤ k2 →
    ∀ {ctx : List Type} {ρ1 ρ2 : LangEnv Tok ctx} {α : Type}
      (g : Grammar arr Tok Payload ctx α) {w : List Tok},
      EnvLe ρ1 ρ2 → MatchesGStep k1 ρ1 g w → MatchesGStep k2 ρ2 g w
  | 0, 0, _, _, _, _, _, g, _, hρ, hw =>
      matchesGWith_mono (fun _ _ _ _ h => False.elim h) g hρ hw
  | 0, k2 + 1, _, _, _, _, _, g, _, hρ, hw =>
      matchesGWith_mono (fun _ _ _ _ h => False.elim h) g hρ hw
  | k1 + 1, k2 + 1, hle, _, _, _, _, g, _, hρ, hw => by
      have hk : k1 ≤ k2 := Nat.le_of_succ_le_succ hle
      refine matchesGWith_mono (fun {ctx' recs' α' ρ1' ρ2'} binds idx w hρ' hFix => ?_) g hρ hw
      have hRecLe : EnvLe
          (buildLangEnv (fun j => MatchesGStep k1 ρ1' (.fixRec binds j)) Ren.id)
          (buildLangEnv (fun j => MatchesGStep k2 ρ2' (.fixRec binds j)) Ren.id) := by
        intro β j w' hw'
        rw [lookup_buildLangEnv] at hw' ⊢
        exact matchesGStep_mono hk (.fixRec binds j) hρ' hw'
      exact matchesGStep_mono hk (lookupRecBind idx binds) (EnvLe.append hRecLe hρ') hFix

theorem matchesG_mono {arr : Type → Type → Type}
    {ctx : List Type} {ρ1 ρ2 : LangEnv Tok ctx} {α : Type}
    (g : Grammar arr Tok Payload ctx α) {w : List Tok}
    (hρ : EnvLe ρ1 ρ2) (hw : MatchesG ρ1 g w) : MatchesG ρ2 g w := by
  rcases hw with ⟨k, hk⟩
  exact ⟨k, matchesGStep_mono (Nat.le_refl k) g hρ hk⟩

theorem matchesGWith_dirUnion {arr : Type → Type → Type}
    {fixEval : ∀ {ctx recs : List Type} {α : Type},
      LangEnv Tok ctx → RecBinds arr Tok Payload (recs ++ ctx) recs →
      Idx recs α → TokLang Tok}
    (hFixMono : ∀ {ctx recs : List Type} {α : Type}
      {ρ1 ρ2 : LangEnv Tok ctx} (binds : RecBinds arr Tok Payload (recs ++ ctx) recs)
      (idx : Idx recs α) (w : List Tok),
      EnvLe ρ1 ρ2 → fixEval ρ1 binds idx w → fixEval ρ2 binds idx w)
    (hFixCont : ∀ {ctx recs : List Type} {α : Type}
      (ρChain : Nat → LangEnv Tok ctx),
      (∀ {k1 k2}, k1 ≤ k2 → EnvLe (ρChain k1) (ρChain k2)) →
      ∀ (binds : RecBinds arr Tok Payload (recs ++ ctx) recs)
      (idx : Idx recs α) (w : List Tok),
      fixEval (envSup ρChain) binds idx w → ∃ k, fixEval (ρChain k) binds idx w) :
    ∀ {ctx : List Type} (ρChain : Nat → LangEnv Tok ctx),
      (∀ {k1 k2}, k1 ≤ k2 → EnvLe (ρChain k1) (ρChain k2)) →
      ∀ {α : Type} (g : Grammar arr Tok Payload ctx α) {w : List Tok},
      MatchesGWith fixEval (envSup ρChain) g w →
      ∃ k, MatchesGWith fixEval (ρChain k) g w
  | _, _, _, _, .eps _, _, hw => ⟨0, hw⟩
  | _, _, _, _, .tok _, _, hw => ⟨0, hw⟩
  | _, _, _, _, .bot, _, hw => False.elim hw
  | _, ρChain, hCh, _, .map _ g, _, hw =>
      matchesGWith_dirUnion hFixMono hFixCont ρChain hCh g hw
  | _, ρChain, hCh, _, .seq g1 g2, _, hw => by
      rcases hw with ⟨w1, w2, hEq, h1, h2⟩
      rcases matchesGWith_dirUnion hFixMono hFixCont ρChain hCh g1 h1 with ⟨k1, hk1⟩
      rcases matchesGWith_dirUnion hFixMono hFixCont ρChain hCh g2 h2 with ⟨k2, hk2⟩
      refine ⟨max k1 k2, w1, w2, hEq, ?_, ?_⟩
      · exact matchesGWith_mono hFixMono g1 (hCh (Nat.le_max_left k1 k2)) hk1
      · exact matchesGWith_mono hFixMono g2 (hCh (Nat.le_max_right k1 k2)) hk2
  | _, ρChain, hCh, _, .alt g1 g2, _, hw => by
      rcases hw with h1 | h2
      · rcases matchesGWith_dirUnion hFixMono hFixCont ρChain hCh g1 h1 with ⟨k, hk⟩
        exact ⟨k, Or.inl hk⟩
      · rcases matchesGWith_dirUnion hFixMono hFixCont ρChain hCh g2 h2 with ⟨k, hk⟩
        exact ⟨k, Or.inr hk⟩
  | _, ρChain, _, _, .var i, w, hw =>
      (lookup_envSup ρChain i w).mp hw
  | _, ρChain, hCh, _, .letIn (α := α) g body, _, hw => by
      let extChain : Nat → LangEnv Tok (α :: _) := fun k =>
        .cons (MatchesGWith fixEval (ρChain k) g) (ρChain k)
      have hExtCh : ∀ {k1 k2}, k1 ≤ k2 → EnvLe (extChain k1) (extChain k2) := by
        intro k1 k2 hle
        exact EnvLe.cons (α := α) (fun _ h => matchesGWith_mono hFixMono g (hCh hle) h) (hCh hle)
      have hSub : EnvLe (ctx := α :: _) (.cons (MatchesGWith fixEval (envSup ρChain) g) (envSup ρChain)) (envSup extChain) := by
        intro β i w' hw'
        rw [lookup_envSup]
        cases i with
        | here => exact matchesGWith_dirUnion hFixMono hFixCont ρChain hCh g hw'
        | there i' => exact (lookup_envSup ρChain i' w').mp hw'
      have hw' := matchesGWith_mono hFixMono body hSub hw
      exact matchesGWith_dirUnion hFixMono hFixCont extChain hExtCh body hw'
  | _, ρChain, hCh, _, .label _ g, _, hw =>
      matchesGWith_dirUnion hFixMono hFixCont ρChain hCh g hw
  | _, ρChain, hCh, _, .foldL _ _ body, _, hw => by
      have hStar : StarLang (fun x => ∃ k, MatchesGWith fixEval (ρChain k) body x) _ :=
        starLang_mono (fun _ h => matchesGWith_dirUnion hFixMono hFixCont ρChain hCh body h) hw
      exact starLang_dirUnion (L := fun k => MatchesGWith fixEval (ρChain k) body)
        (fun hle h => matchesGWith_mono hFixMono body (hCh hle) h) hStar
  | _, ρChain, hCh, _, .foldL1 _ seed body, _, hw => by
      rcases hw with ⟨w1, w2, hEq, h1, h2⟩
      rcases matchesGWith_dirUnion hFixMono hFixCont ρChain hCh seed h1 with ⟨k1, hk1⟩
      have hStar : StarLang (fun x => ∃ k, MatchesGWith fixEval (ρChain k) body x) w2 :=
        starLang_mono (fun _ h => matchesGWith_dirUnion hFixMono hFixCont ρChain hCh body h) h2
      rcases starLang_dirUnion (L := fun k => MatchesGWith fixEval (ρChain k) body)
        (fun hle h => matchesGWith_mono hFixMono body (hCh hle) h) hStar with ⟨k2, hk2⟩
      refine ⟨max k1 k2, w1, w2, hEq, ?_, ?_⟩
      · exact matchesGWith_mono hFixMono seed (hCh (Nat.le_max_left k1 k2)) hk1
      · exact starLang_mono (fun _ h => matchesGWith_mono hFixMono body (hCh (Nat.le_max_right k1 k2)) h) hk2
  | _, ρChain, hCh, _, .fixRec binds idx, _, hw =>
      hFixCont ρChain hCh binds idx _ hw

theorem matchesGStep_dirUnion {arr : Type → Type → Type} :
    ∀ (m : Nat) {ctx : List Type} (ρChain : Nat → LangEnv Tok ctx),
      (∀ {k1 k2}, k1 ≤ k2 → EnvLe (ρChain k1) (ρChain k2)) →
      ∀ {α : Type} (g : Grammar arr Tok Payload ctx α) {w : List Tok},
      MatchesGStep m (envSup ρChain) g w →
      ∃ k, MatchesGStep m (ρChain k) g w
  | 0, _, ρChain, hCh, _, g, _, hw =>
      matchesGWith_dirUnion (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
        ρChain hCh g hw
  | m + 1, _, ρChain, hCh, _, g, _, hw => by
      refine matchesGWith_dirUnion ?_ ?_ ρChain hCh g hw
      · intro ctx' recs' α' ρ1 ρ2 binds idx w' hρ hFix
        have hRecLe : EnvLe
            (buildLangEnv (fun j => MatchesGStep m ρ1 (.fixRec binds j)) Ren.id)
            (buildLangEnv (fun j => MatchesGStep m ρ2 (.fixRec binds j)) Ren.id) := by
          intro β j w'' hw''
          rw [lookup_buildLangEnv] at hw'' ⊢
          exact matchesGStep_mono (Nat.le_refl m) (.fixRec binds j) hρ hw''
        exact matchesGStep_mono (Nat.le_refl m) (lookupRecBind idx binds) (EnvLe.append hRecLe hρ) hFix
      · intro ctx' recs' α' ρCh hCh' binds idx w' hFix
        let recChain : Nat → LangEnv Tok (recs' ++ ctx') := fun k =>
          HList.append (buildLangEnv (fun j => MatchesGStep m (ρCh k) (.fixRec binds j)) Ren.id) (ρCh k)
        have hRecCh : ∀ {k1 k2}, k1 ≤ k2 → EnvLe (recChain k1) (recChain k2) := by
          intro k1 k2 hle
          have hRL : EnvLe
              (buildLangEnv (fun j => MatchesGStep m (ρCh k1) (.fixRec binds j)) Ren.id)
              (buildLangEnv (fun j => MatchesGStep m (ρCh k2) (.fixRec binds j)) Ren.id) := by
            intro β j w'' hw''
            rw [lookup_buildLangEnv] at hw'' ⊢
            exact matchesGStep_mono (Nat.le_refl m) (.fixRec binds j) (hCh' hle) hw''
          intro β i w'' hw''
          exact EnvLe.append hRL (hCh' hle) i w'' hw''
        have hSub : EnvLe
            (HList.append (buildLangEnv (fun j => MatchesGStep m (envSup ρCh) (.fixRec binds j)) Ren.id) (envSup ρCh))
            (envSup recChain) := by
          have go : ∀ {xs : List Type} (a : LangEnv Tok xs) (aCh : Nat → LangEnv Tok xs),
              (∀ {β} (j : Idx xs β) (x : List Tok),
                HList.lookup (f := fun _ => TokLang Tok) j a x →
                ∃ k, HList.lookup (f := fun _ => TokLang Tok) j (aCh k) x) →
              EnvLe (HList.append a (envSup ρCh)) (envSup (fun k => HList.append (aCh k) (ρCh k))) := by
            intro xs
            induction xs with
            | nil =>
              intro a aCh _ β i x hx
              cases a
              rw [lookup_envSup]
              have hEq : ∀ k, HList.append (aCh k) (ρCh k) = ρCh k := fun k => by cases aCh k; rfl
              simpa [hEq] using (lookup_envSup ρCh i x).mp hx
            | cons t ts ih =>
              intro a aCh hA β i x hx
              cases a with
              | cons ha as =>
                cases i with
                | here =>
                  rw [lookup_envSup]
                  rcases hA .here x hx with ⟨k, hk⟩
                  refine ⟨k, ?_⟩
                  cases hAk : aCh k with
                  | cons hd tl => rw [hAk] at hk; exact hk
                | there i' =>
                  let tailCh : Nat → LangEnv Tok ts := fun k =>
                    match aCh k with | .cons _ tl => tl
                  have hATail : ∀ {β} (j : Idx ts β) (y : List Tok),
                      HList.lookup (f := fun _ => TokLang Tok) j as y →
                      ∃ k, HList.lookup (f := fun _ => TokLang Tok) j (tailCh k) y := by
                    intro β j y hy
                    rcases hA (.there j) y hy with ⟨k, hk⟩
                    refine ⟨k, ?_⟩
                    dsimp only [tailCh]
                    cases hAk : aCh k with
                    | cons hd tl => rw [hAk] at hk; exact hk
                  rcases (lookup_envSup _ i' x).mp (ih as tailCh hATail i' x hx) with ⟨k, hk⟩
                  rw [lookup_envSup]
                  refine ⟨k, ?_⟩
                  dsimp only [tailCh] at hk
                  cases hAk : aCh k with
                  | cons hd tl => rw [hAk] at hk; exact hk
          apply go _ (fun k => buildLangEnv (fun j => MatchesGStep m (ρCh k) (.fixRec binds j)) Ren.id)
          intro β j x hx
          rw [lookup_buildLangEnv] at hx
          rcases matchesGStep_dirUnion m ρCh hCh' (.fixRec binds j) hx with ⟨k, hk⟩
          exact ⟨k, by rw [lookup_buildLangEnv]; exact hk⟩
        have hFix' := matchesGStep_mono (Nat.le_refl m) (lookupRecBind idx binds) hSub hFix
        exact matchesGStep_dirUnion m recChain hRecCh (lookupRecBind idx binds) hFix'

-- Exact unfolding equations for `MatchesG`

theorem matchesG_eps {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {α : Type} {v : arr Unit α} {w : List Tok} :
    MatchesG (Payload := Payload) ρ (.eps v) w ↔ w = [] :=
  ⟨fun ⟨k, hk⟩ => by cases k <;> exact hk, fun h => ⟨0, h⟩⟩

theorem matchesG_tok {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {t : Tok} {w : List Tok} :
    MatchesG (arr := arr) (Payload := Payload) ρ (.tok t) w ↔ w = [t] :=
  ⟨fun ⟨k, hk⟩ => by cases k <;> exact hk, fun h => ⟨0, h⟩⟩

theorem matchesG_bot {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {α : Type} {w : List Tok} :
    MatchesG (arr := arr) (Payload := Payload) ρ (.bot : Grammar arr Tok Payload ctx α) w ↔ False :=
  ⟨fun ⟨k, hk⟩ => by cases k <;> exact hk, False.elim⟩

theorem matchesG_map {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {α β : Type} {f : arr α β} {g : Grammar arr Tok Payload ctx α} {w : List Tok} :
    MatchesG ρ (.map f g) w ↔ MatchesG ρ g w :=
  ⟨fun ⟨k, hk⟩ => ⟨k, by cases k <;> exact hk⟩, fun ⟨k, hk⟩ => ⟨k, by cases k <;> exact hk⟩⟩

theorem matchesG_label {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {α : Type} {lbl : String} {g : Grammar arr Tok Payload ctx α} {w : List Tok} :
    MatchesG ρ (.label lbl g) w ↔ MatchesG ρ g w :=
  ⟨fun ⟨k, hk⟩ => ⟨k, by cases k <;> exact hk⟩, fun ⟨k, hk⟩ => ⟨k, by cases k <;> exact hk⟩⟩

theorem matchesG_var {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {α : Type} {i : Idx ctx α} {w : List Tok} :
    MatchesG (arr := arr) (Payload := Payload) ρ (.var i) w ↔
    HList.lookup (f := fun _ => TokLang Tok) i ρ w :=
  ⟨fun ⟨k, hk⟩ => by cases k <;> exact hk, fun h => ⟨0, h⟩⟩

theorem matchesG_alt {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {α : Type} {g1 g2 : Grammar arr Tok Payload ctx α} {w : List Tok} :
    MatchesG ρ (.alt g1 g2) w ↔ MatchesG ρ g1 w ∨ MatchesG ρ g2 w := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => rcases hk with h | h; exact Or.inl ⟨0, h⟩; exact Or.inr ⟨0, h⟩
    | succ n => rcases hk with h | h; exact Or.inl ⟨n + 1, h⟩; exact Or.inr ⟨n + 1, h⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, by cases k <;> exact Or.inl hk⟩
    · exact ⟨k, by cases k <;> exact Or.inr hk⟩

theorem matchesG_seq {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {α β : Type} {g1 : Grammar arr Tok Payload ctx α} {g2 : Grammar arr Tok Payload ctx β}
    {w : List Tok} :
    MatchesG ρ (.seq g1 g2) w ↔
    ∃ w1 w2, w = w1 ++ w2 ∧ MatchesG ρ g1 w1 ∧ MatchesG ρ g2 w2 := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => rcases hk with ⟨w1, w2, hEq, h1, h2⟩; exact ⟨w1, w2, hEq, ⟨0, h1⟩, ⟨0, h2⟩⟩
    | succ n => rcases hk with ⟨w1, w2, hEq, h1, h2⟩; exact ⟨w1, w2, hEq, ⟨n + 1, h1⟩, ⟨n + 1, h2⟩⟩
  · rintro ⟨w1, w2, hEq, ⟨k1, h1⟩, ⟨k2, h2⟩⟩
    have hm1 := matchesGStep_mono (Nat.le_max_left k1 k2) g1 (EnvLe.refl ρ) h1
    have hm2 := matchesGStep_mono (Nat.le_max_right k1 k2) g2 (EnvLe.refl ρ) h2
    refine ⟨max k1 k2, ?_⟩
    cases hM : max k1 k2 with
    | zero => rw [hM] at hm1 hm2; exact ⟨w1, w2, hEq, hm1, hm2⟩
    | succ n => rw [hM] at hm1 hm2; exact ⟨w1, w2, hEq, hm1, hm2⟩

theorem matchesG_foldL {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {acc α : Type} {step : arr (acc × α) acc} {init : arr Unit acc}
    {body : Grammar arr Tok Payload ctx α} {w : List Tok} :
    MatchesG ρ (.foldL step init body) w ↔ StarLang (MatchesG ρ body) w := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact starLang_mono (fun _ h => ⟨0, h⟩) hk
    | succ n => exact starLang_mono (fun _ h => ⟨n + 1, h⟩) hk
  · intro hStar
    rcases starLang_dirUnion (L := fun k => MatchesGStep k ρ body)
      (fun hle h => matchesGStep_mono hle body (EnvLe.refl ρ) h) hStar with ⟨k, hk⟩
    exact ⟨k, by cases k <;> exact hk⟩

theorem matchesG_foldL1 {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {acc α : Type} {step : arr (acc × α) acc}
    {seed : Grammar arr Tok Payload ctx acc} {body : Grammar arr Tok Payload ctx α}
    {w : List Tok} :
    MatchesG ρ (.foldL1 step seed body) w ↔
    ∃ w1 w2, w = w1 ++ w2 ∧ MatchesG ρ seed w1 ∧ StarLang (MatchesG ρ body) w2 := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      rcases hk with ⟨w1, w2, hEq, h1, h2⟩
      exact ⟨w1, w2, hEq, ⟨0, h1⟩, starLang_mono (fun _ h => ⟨0, h⟩) h2⟩
    | succ n =>
      rcases hk with ⟨w1, w2, hEq, h1, h2⟩
      exact ⟨w1, w2, hEq, ⟨n + 1, h1⟩, starLang_mono (fun _ h => ⟨n + 1, h⟩) h2⟩
  · rintro ⟨w1, w2, hEq, ⟨k1, h1⟩, hStar⟩
    rcases starLang_dirUnion (L := fun k => MatchesGStep k ρ body)
      (fun hle h => matchesGStep_mono hle body (EnvLe.refl ρ) h) hStar with ⟨k2, hk2⟩
    have hm1 := matchesGStep_mono (Nat.le_max_left k1 k2) seed (EnvLe.refl ρ) h1
    have hm2 := starLang_mono (fun _ h => matchesGStep_mono (Nat.le_max_right k1 k2) body (EnvLe.refl ρ) h) hk2
    refine ⟨max k1 k2, ?_⟩
    cases hM : max k1 k2 with
    | zero => rw [hM] at hm1 hm2; exact ⟨w1, w2, hEq, hm1, hm2⟩
    | succ n => rw [hM] at hm1 hm2; exact ⟨w1, w2, hEq, hm1, hm2⟩

theorem matchesG_letIn {arr : Type → Type → Type} {ctx : List Type} {ρ : LangEnv Tok ctx}
    {α β : Type} {g : Grammar arr Tok Payload ctx α} {body : Grammar arr Tok Payload (α :: ctx) β}
    {w : List Tok} :
    MatchesG ρ (.letIn g body) w ↔ MatchesG (.cons (MatchesG ρ g) ρ) body w := by
  constructor
  · rintro ⟨k, hk⟩
    have hSub : EnvLe (ctx := α :: ctx) (.cons (MatchesGStep k ρ g) ρ) (.cons (MatchesG ρ g) ρ) :=
      EnvLe.cons (α := α) (fun _ h => ⟨k, h⟩) (EnvLe.refl ρ)
    cases k with
    | zero => exact ⟨0, matchesGStep_mono (Nat.le_refl 0) body hSub hk⟩
    | succ n => exact ⟨n + 1, matchesGStep_mono (Nat.le_refl (n + 1)) body hSub hk⟩
  · rintro ⟨k, hk⟩
    let ρCh : Nat → LangEnv Tok (α :: ctx) := fun j => .cons (MatchesGStep j ρ g) ρ
    have hCh : ∀ {j1 j2}, j1 ≤ j2 → EnvLe (ρCh j1) (ρCh j2) :=
      fun hle => EnvLe.cons (α := α) (fun _ h => matchesGStep_mono hle g (EnvLe.refl ρ) h) (EnvLe.refl ρ)
    have hSub : EnvLe (ctx := α :: ctx) (.cons (MatchesG ρ g) ρ) (envSup ρCh) := by
      intro γ i x hx
      rw [lookup_envSup]
      cases i with
      | here => exact hx
      | there i' => exact ⟨0, hx⟩
    have hk' := matchesGStep_mono (Nat.le_refl k) body hSub hk
    rcases matchesGStep_dirUnion k ρCh hCh body hk' with ⟨j, hj⟩
    have hm := matchesGStep_mono (Nat.le_max_left k j) body
      (EnvLe.cons (α := α) (fun _ h => matchesGStep_mono (Nat.le_max_right k j) g (EnvLe.refl ρ) h) (EnvLe.refl ρ)) hj
    refine ⟨max k j, ?_⟩
    cases hM : max k j with
    | zero => rw [hM] at hm; exact hm
    | succ n => rw [hM] at hm; exact hm

/-- Exact least fixed-point unfolding equation for mutually recursive `fixRec`. -/
theorem matchesG_fixRec {arr : Type → Type → Type} {ctx recs : List Type} {ρ : LangEnv Tok ctx}
    {α : Type} (binds : RecBinds arr Tok Payload (recs ++ ctx) recs) (idx : Idx recs α)
    {w : List Tok} :
    MatchesG ρ (.fixRec binds idx) w ↔
    MatchesG (HList.append (buildLangEnv (fun j => MatchesG ρ (.fixRec binds j)) Ren.id) ρ)
      (lookupRecBind idx binds) w := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact False.elim hk
    | succ n =>
      have hRecLe : EnvLe
          (buildLangEnv (fun j => MatchesGStep n ρ (.fixRec binds j)) Ren.id)
          (buildLangEnv (fun j => MatchesG ρ (.fixRec binds j)) Ren.id) := by
        intro β j x hx
        rw [lookup_buildLangEnv] at hx ⊢
        exact ⟨n, hx⟩
      exact ⟨n, matchesGStep_mono (Nat.le_refl n) (lookupRecBind idx binds) (EnvLe.append hRecLe (EnvLe.refl ρ)) hk⟩
  · rintro ⟨k, hk⟩
    let ρCh : Nat → LangEnv Tok (recs ++ ctx) := fun j =>
      HList.append (buildLangEnv (fun i => MatchesGStep j ρ (.fixRec binds i)) Ren.id) ρ
    have hCh : ∀ {j1 j2}, j1 ≤ j2 → EnvLe (ρCh j1) (ρCh j2) := by
      intro j1 j2 hle
      have hRL : EnvLe
          (buildLangEnv (fun i => MatchesGStep j1 ρ (.fixRec binds i)) Ren.id)
          (buildLangEnv (fun i => MatchesGStep j2 ρ (.fixRec binds i)) Ren.id) := by
        intro β i x hx
        rw [lookup_buildLangEnv] at hx ⊢
        exact matchesGStep_mono hle (.fixRec binds i) (EnvLe.refl ρ) hx
      intro β i w'' hw''
      exact EnvLe.append hRL (EnvLe.refl ρ) i w'' hw''
    have hSub : EnvLe
        (HList.append (buildLangEnv (fun i => MatchesG ρ (.fixRec binds i)) Ren.id) ρ)
        (envSup ρCh) := by
      have go : ∀ {xs : List Type} (a : LangEnv Tok xs) (aCh : Nat → LangEnv Tok xs),
          (∀ {β} (i : Idx xs β) (x : List Tok),
            HList.lookup (f := fun _ => TokLang Tok) i a x →
            ∃ j, HList.lookup (f := fun _ => TokLang Tok) i (aCh j) x) →
          EnvLe (HList.append a ρ) (envSup (fun j => HList.append (aCh j) ρ)) := by
        intro xs
        induction xs with
        | nil =>
          intro a aCh _ β i x hx
          cases a
          rw [lookup_envSup]
          exact ⟨0, by cases aCh 0; exact hx⟩
        | cons t ts ih =>
          intro a aCh hA β i x hx
          cases a with
          | cons ha as =>
            cases i with
            | here =>
              rw [lookup_envSup]
              rcases hA .here x hx with ⟨j, hj⟩
              exact ⟨j, by cases hAj : aCh j with | cons hd tl => rw [hAj] at hj; exact hj⟩
            | there i' =>
              let tailCh : Nat → LangEnv Tok ts := fun j =>
                match aCh j with | .cons _ tl => tl
              have hATail : ∀ {β} (m : Idx ts β) (y : List Tok),
                  HList.lookup (f := fun _ => TokLang Tok) m as y →
                  ∃ j, HList.lookup (f := fun _ => TokLang Tok) m (tailCh j) y := by
                intro β m y hy
                rcases hA (.there m) y hy with ⟨j, hj⟩
                refine ⟨j, ?_⟩
                dsimp only [tailCh]
                cases hAj : aCh j with | cons hd tl => rw [hAj] at hj; exact hj
              rcases (lookup_envSup _ i' x).mp (ih as tailCh hATail i' x hx) with ⟨j, hj⟩
              rw [lookup_envSup]
              refine ⟨j, ?_⟩
              dsimp only [tailCh] at hj
              cases hAj : aCh j with | cons hd tl => rw [hAj] at hj; exact hj
      apply go _ (fun j => buildLangEnv (fun i => MatchesGStep j ρ (.fixRec binds i)) Ren.id)
      intro β i x hx
      rw [lookup_buildLangEnv] at hx
      rcases hx with ⟨j, hj⟩
      exact ⟨j, by rw [lookup_buildLangEnv]; exact hj⟩
    have hk' := matchesGStep_mono (Nat.le_refl k) (lookupRecBind idx binds) hSub hk
    rcases matchesGStep_dirUnion k ρCh hCh (lookupRecBind idx binds) hk' with ⟨j, hj⟩
    let m := max k j
    have hm : MatchesGStep m (ρCh m) (lookupRecBind idx binds) w :=
      matchesGStep_mono (Nat.le_max_left k j) (lookupRecBind idx binds) (hCh (Nat.le_max_right k j)) hj
    exact ⟨m + 1, hm⟩

end GrammarSemantics

section GrammarSoundness
variable {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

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

private theorem recHasType_lookup {arr : Type → Type → Type}
    {fullCtx : List Type} {Γ : CtxTp Tok fullCtx} :
    {recs : List Type} → {binds : RecBinds arr Tok Payload fullCtx recs} →
    {tps : CtxTp Tok recs} →
    RecHasType Γ binds tps →
    {α : Type} → (idx : Idx recs α) →
    HasType Γ (lookupRecBind idx binds) (CtxTp.lookup idx tps)
  | _ :: _, .cons _ _, .cons _ _, .cons hG _, _, .here => hG
  | _ :: _, .cons _ _, .cons _ _, .cons _ hRest, _, .there i' => recHasType_lookup hRest i'

theorem envSatisfies_append {xs ys : List Type}
    {a : LangEnv Tok xs} {b : LangEnv Tok ys}
    {Γ1 : CtxTp Tok xs} {Γ2 : CtxTp Tok ys}
    (h1 : EnvSatisfies a Γ1) (h2 : EnvSatisfies b Γ2) :
    EnvSatisfies (HList.append a b) (HList.append Γ1 Γ2) := by
  induction xs with
  | nil => cases a; cases Γ1; exact h2
  | cons α rest ih =>
    cases a; cases Γ1
    exact ⟨h1.1, ih h1.2⟩

private theorem langSatisfies_of_tpEq {L : TokLang Tok} {t1 t2 : Tp Tok}
    (hEq : Tp.tpEq t1 t2 = true) (h : LangSatisfies L t2) :
    LangSatisfies L { t1 with guarded := false } := by
  refine ⟨fun hNil => ?_, fun t rest hCons => ?_⟩
  · dsimp only
    rw [Tp.tpEq_null hEq]
    exact h.1 hNil
  · dsimp only
    rw [Tp.tpEq_first hEq t]
    exact h.2 t rest hCons

theorem envSatisfies_buildFix {recs : List Type}
    (eval : ∀ {α : Type}, Idx recs α → TokLang Tok)
    (tps tps' : CtxTp Tok recs)
    (hEq : ctxTpEq tps tps' = true)
    (hSat : ∀ {α} (j : Idx recs α), LangSatisfies (eval j) (CtxTp.lookup j tps')) :
    EnvSatisfies (buildLangEnv eval Ren.id) (unmarkGuarded tps) := by
  have go : ∀ {sub : List Type} (f : Ren sub recs)
      (subTps subTps' : CtxTp Tok sub),
      ctxTpEq subTps subTps' = true →
      (∀ {α} (j : Idx sub α), LangSatisfies (eval (f j)) (CtxTp.lookup j subTps')) →
      EnvSatisfies (buildLangEnv eval f) (unmarkGuarded subTps) := by
    intro sub
    induction sub with
    | nil =>
      intro f subTps subTps' _ _
      cases subTps; cases subTps'
      trivial
    | cons α rest ih =>
      intro f subTps subTps' hE hS
      cases subTps with
      | cons t1 ts1 =>
        cases subTps' with
        | cons t2 ts2 =>
          unfold ctxTpEq at hE
          simp only [Bool.and_eq_true] at hE
          exact ⟨langSatisfies_of_tpEq hE.1 (hS .here),
            ih (fun j => f (.there j)) ts1 ts2 hE.2 (fun j => hS (.there j))⟩
  exact go Ren.id tps tps' hEq hSat

private theorem hasType_sound_with {arr : Type → Type → Type}
    {fixEval : ∀ {ctx recs : List Type} {α : Type},
      LangEnv Tok ctx → RecBinds arr Tok Payload (recs ++ ctx) recs →
      Idx recs α → TokLang Tok}
    (hFixSat : ∀ {ctx recs : List Type} {α : Type}
      {Γ : CtxTp Tok ctx} {ρ : LangEnv Tok ctx}
      {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
      {idx : Idx recs α} {tps tps' : CtxTp Tok recs},
      EnvSatisfies ρ Γ →
      RecHasType (HList.append (unmarkGuarded tps) Γ) binds tps' →
      ctxTpEq tps tps' = true →
      allGuarded tps' = true →
      LangSatisfies (fixEval ρ binds idx) (CtxTp.lookup idx tps')) :
    ∀ {ctx : List Type} {Γ : CtxTp Tok ctx} {ρ : LangEnv Tok ctx}
      {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok},
      EnvSatisfies ρ Γ →
      HasType Γ g tp →
      LangSatisfies (MatchesGWith fixEval ρ g) tp
  | _, _, _, _, _, _, _, .eps =>
    ⟨fun _ => rfl, fun _ _ hM => by cases hM⟩
  | _, _, _, _, _, _, _, .tok (t := t) =>
    ⟨fun hM => (by cases hM), fun t' _ hM => (by
      injection hM with ht; subst ht; simp [Tp.tTok, TokSet.mem])⟩
  | _, _, _, _, _, _, _, .bot =>
    ⟨False.elim, fun _ _ => False.elim⟩
  | _, _, _, _, _, _, hEnv, .map hSub => by
    have h := hasType_sound_with hFixSat hEnv hSub
    exact h
  | _, _, _, _, _, _, hEnv, .seq (tp1 := tp1) (tp2 := tp2) h1 h2 hSep => by
    have hs1 := hasType_sound_with hFixSat hEnv h1
    have hs2 := hasType_sound_with hFixSat hEnv h2
    have hNotNull1 := Tp.separable_not_left_nullable hSep
    refine ⟨?_, ?_⟩
    · rintro ⟨w1, w2, hNil, hm1, _⟩
      have ⟨hw1, _⟩ := List.append_eq_nil_iff.mp hNil.symm
      subst hw1; have ht := hs1.1 hm1; rw [hNotNull1] at ht; contradiction
    · rintro t rest ⟨w1, w2, hEq, hm1, hm2⟩
      cases w1 with
      | nil => have ht := hs1.1 hm1; rw [hNotNull1] at ht; contradiction
      | cons b bs =>
        simp only [List.cons_append] at hEq
        injection hEq with hb _; subst hb
        have hMem1 := hs1.2 t bs hm1
        have hNotEmpty1 : Tp.isEmptyType tp1 = false := by
          cases he : Tp.isEmptyType tp1 with
          | false => rfl
          | true => have hF := (Tp.isEmptyType_sound he).2 t; rw [hMem1] at hF; contradiction
        have hNotEmpty2 : Tp.isEmptyType tp2 = false := by
          cases he : Tp.isEmptyType tp2 with
          | false => rfl
          | true =>
            cases w2 with
            | nil => have hN := (Tp.isEmptyType_sound he).1; have hN2 := hs2.1 hm2; rw [hN] at hN2; contradiction
            | cons c cs => have hF := (Tp.isEmptyType_sound he).2 c; have hF2 := hs2.2 c cs hm2; rw [hF] at hF2; contradiction
        simp [Tp.tConcat, hNotEmpty1, hNotEmpty2, TokSet.mem_union, hMem1]
  | _, _, _, _, _, _, hEnv, .alt h1 h2 _ => by
    have hs1 := hasType_sound_with hFixSat hEnv h1
    have hs2 := hasType_sound_with hFixSat hEnv h2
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
    have hsG := hasType_sound_with hFixSat hEnv hG
    have hExt : EnvSatisfies (ctx := α :: _) (.cons (MatchesGWith fixEval ρ g) ρ) (.cons tp1 Γ) := ⟨hsG, hEnv⟩
    have hB := hasType_sound_with hFixSat hExt hBody
    exact hB
  | _, _, _, _, _, _, hEnv, .label hSub => by
    have h := hasType_sound_with hFixSat hEnv hSub
    exact h
  | _, _, _, _, _, _, hEnv, .foldL hBody _ =>
    starLang_satisfies (hasType_sound_with hFixSat hEnv hBody)
  | _, _, _, _, _, _, hEnv, .foldL1 (tpS := tpS) (tpB := tpB) hSeed _ _ hSepS => by
    have hsS := hasType_sound_with hFixSat hEnv hSeed
    have hNotNullS := Tp.separable_not_left_nullable hSepS
    refine ⟨?_, ?_⟩
    · rintro ⟨w1, w2, hNil, hmS, _⟩
      have ⟨hw1, _⟩ := List.append_eq_nil_iff.mp hNil.symm
      subst hw1; have ht := hsS.1 hmS; rw [hNotNullS] at ht; contradiction
    · rintro t rest ⟨w1, w2, hEq, hmS, _⟩
      cases w1 with
      | nil => have ht := hsS.1 hmS; rw [hNotNullS] at ht; contradiction
      | cons b bs =>
        simp only [List.cons_append] at hEq
        injection hEq with hb _; subst hb
        have hMemS := hsS.2 t bs hmS
        have hNotEmptyS : Tp.isEmptyType tpS = false := by
          cases he : Tp.isEmptyType tpS with
          | false => rfl
          | true => have hF := (Tp.isEmptyType_sound he).2 t; rw [hMemS] at hF; contradiction
        have hNotEmptyStar : Tp.isEmptyType (Tp.tStar tpB) = false := by
          simp [Tp.isEmptyType, Tp.tStar]
        simp [Tp.tConcat, hNotEmptyS, hNotEmptyStar, TokSet.mem_union, hMemS]
  | _, _, _, _, _, _, hEnv, .fixRec hRec hEq hGuard =>
    hFixSat hEnv hRec hEq hGuard

/-- Step-indexed Algebraic Type Soundness (covers ALL constructors including `fixRec`!). -/
theorem hasType_sound_step {arr : Type → Type → Type} :
    ∀ (k : Nat) {ctx : List Type} {Γ : CtxTp Tok ctx} {ρ : LangEnv Tok ctx}
      {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok},
      EnvSatisfies ρ Γ →
      HasType Γ g tp →
      LangSatisfies (MatchesGStep k ρ g) tp
  | 0, _, _, _, _, _, _, hEnv, hTy =>
    hasType_sound_with (fun _ _ _ _ => ⟨False.elim, fun _ _ => False.elim⟩) hEnv hTy
  | n + 1, _, _, _, _, _, _, hEnv, hTy =>
    hasType_sound_with (fun hE hRec hEq hGuard => by
      have hRecSat := envSatisfies_buildFix _ _ _ hEq (fun j =>
        hasType_sound_step n hE (.fixRec hRec hEq hGuard))
      exact hasType_sound_step n (envSatisfies_append hRecSat hE) (recHasType_lookup hRec _)) hEnv hTy

/--
**Core Algebraic Type Soundness Theorem (Krishnaswami & Yallop, PLDI 2019)**:
For any well-typed grammar `HasType Γ g tp` (including mutually recursive `fixRec`),
its least fixed-point denotational language `MatchesG ρ g` satisfies its algebraic type `tp`:
1. If `g` matches `[]`, then `tp.nullable = true`.
2. If `g` matches `t :: rest`, then `t ∈ tp.first`.
-/
theorem hasType_sound {arr : Type → Type → Type}
    {ctx : List Type} {Γ : CtxTp Tok ctx} {ρ : LangEnv Tok ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok}
    (hEnv : EnvSatisfies ρ Γ) (hTy : HasType Γ g tp) :
    LangSatisfies (MatchesG ρ g) tp :=
  ⟨fun ⟨k, hk⟩ => (hasType_sound_step k hEnv hTy).1 hk,
   fun t rest ⟨k, hk⟩ => (hasType_sound_step k hEnv hTy).2 t rest hk⟩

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
