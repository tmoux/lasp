import Lasp.Rewrite
import Lasp.Proofs.Grammar
import Lasp.Proofs.DGNF

/-!
# Lasp.Proofs.Rewrite

Machine-checked semantic soundness proofs for all three grammar transformations
in `Lasp.Rewrite`:
1. `elimDirectLeftRec_sound`: Arden's lemma on the `MatchesG` least fixed point
   proves direct left-recursion elimination to `foldL` / `foldL1` preserves the
   exact token language.
2. `leftFactor_sound`: multi-token left-factoring preserves the exact token
   language (by well-founded induction on `tokCount`).
3. `unfoldNullableSeq_sound`: nullable-left sequencing unfolding preserves the
   exact token language.
4. `rewrite_sound` & `compile_pipeline_rewrite_sound`: full end-to-end soundness
   from an arbitrary raw grammar through `Rewrite.rewrite → Typecheck →
   DGNFNorm.normalize → Fusion.fuse`.
-/

namespace Lasp

section RewriteProofs
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

-- ---------------------------------------------------------------------------
-- 0. General `MatchesG` Congruence & Single-Fix Park Induction
-- ---------------------------------------------------------------------------

theorem matchesG_congr_env {ctx : List Type} {ρ1 ρ2 : LangEnv Tok ctx} {α : Type}
    (g : Grammar arr Tok Payload ctx α)
    (hEnv : ∀ {β} (i : Idx ctx β) w, HList.lookup (f := fun _ => TokLang Tok) i ρ1 w ↔
                                     HList.lookup (f := fun _ => TokLang Tok) i ρ2 w)
    (w : List Tok) :
    MatchesG ρ1 g w ↔ MatchesG ρ2 g w :=
  ⟨matchesG_mono g (fun i x hx => (hEnv i x).mp hx),
   matchesG_mono g (fun i x hx => (hEnv i x).mpr hx)⟩

/-- Park least-fixed-point induction principle for `fixRec`:
    if `Ls` is a post-fixed-point of `binds` under `ρ`, then `MatchesG ρ (.fixRec binds i) ⊆ Ls i`. -/
theorem matchesG_fixRec_ind {ctx recs : List Type}
    (ρ : LangEnv Tok ctx)
    (binds : RecBinds arr Tok Payload (recs ++ ctx) recs)
    (Ls : ∀ {β}, Idx recs β → TokLang Tok)
    (hClosed : ∀ {β} (i : Idx recs β) w,
      MatchesG (HList.append (buildLangEnv Ls Ren.id) ρ) (lookupRecBind i binds) w → Ls i w) :
    ∀ {β} (i : Idx recs β) w, MatchesG ρ (.fixRec binds i) w → Ls i w := by
  have hStep : ∀ (k : Nat) {β} (i : Idx recs β) w, MatchesGStep k ρ (.fixRec binds i) w → Ls i w := by
    intro k
    induction k with
    | zero => intro _ _ _ h; exact False.elim h
    | succ n ih =>
      intro β i w h
      have hLe : EnvLe
          (HList.append (buildLangEnv (fun j => MatchesGStep n ρ (.fixRec binds j)) Ren.id) ρ)
          (HList.append (buildLangEnv Ls Ren.id) ρ) :=
        EnvLe.append (fun {γ} j x hx => by
          rw [lookup_buildLangEnv] at hx ⊢; exact ih j x hx) (EnvLe.refl ρ)
      exact hClosed i w (matchesG_mono (lookupRecBind i binds) hLe ⟨n, h⟩)
  intro β i w ⟨k, hk⟩
  exact hStep k i w hk

/-- Specialization of `matchesG_fixRec_ind` to a single recursive nonterminal. -/
theorem matchesG_fixRec_single_ind {ctx : List Type} {α : Type}
    (ρ : LangEnv Tok ctx)
    (body : Grammar arr Tok Payload (α :: ctx) α)
    (L : TokLang Tok)
    (hClosed : ∀ w, MatchesG (.cons L ρ) body w → L w)
    (w : List Tok)
    (hFix : MatchesG ρ (.fixRec (recs := [α]) (.cons body .nil) .here) w) : L w := by
  let Ls : ∀ {β}, Idx [α] β → TokLang Tok := fun | .here => L
  have hClosed' : ∀ {β} (i : Idx [α] β) w',
      MatchesG (HList.append (buildLangEnv Ls Ren.id) ρ) (lookupRecBind i (.cons body .nil)) w' → Ls i w' := by
    intro β i w' hM
    cases i with
    | here => exact hClosed w' hM
    | there i' => cases i'
  exact matchesG_fixRec_ind ρ (.cons body .nil) Ls hClosed' .here w hFix

/-- Exact unfolding of a single-nonterminal `fixRec`. -/
theorem matchesG_fixRec_single {ctx : List Type} {α : Type}
    (ρ : LangEnv Tok ctx)
    (body : Grammar arr Tok Payload (α :: ctx) α) (w : List Tok) :
    MatchesG ρ (.fixRec (recs := [α]) (.cons body .nil) .here) w ↔
    MatchesG (.cons (MatchesG ρ (.fixRec (recs := [α]) (.cons body .nil) .here)) ρ) body w := by
  have h := matchesG_fixRec (ρ := ρ) (binds := .cons body .nil) (idx := .here) (w := w)
  exact h

/-- Pointwise equivalence of `RecBinds` lifts to `MatchesG` equivalence on `fixRec`. -/
theorem matchesG_fixRec_congr {ctx recs : List Type}
    {b1 b2 : RecBinds arr Tok Payload (recs ++ ctx) recs}
    (hEq : ∀ {β} (i : Idx recs β) (ρ' : LangEnv Tok (recs ++ ctx)) w,
      MatchesG ρ' (lookupRecBind i b1) w ↔ MatchesG ρ' (lookupRecBind i b2) w)
    (ρ : LangEnv Tok ctx) {α : Type} (idx : Idx recs α) (w : List Tok) :
    MatchesG ρ (.fixRec b1 idx) w ↔ MatchesG ρ (.fixRec b2 idx) w := by
  constructor
  · exact matchesG_fixRec_ind ρ b1 (fun j => MatchesG ρ (.fixRec b2 j)) (fun j w' hM =>
      (matchesG_fixRec (ρ := ρ) (binds := b2) (idx := j) (w := w')).mpr ((hEq j _ w').mp hM)) idx w
  · exact matchesG_fixRec_ind ρ b2 (fun j => MatchesG ρ (.fixRec b1 j)) (fun j w' hM =>
      (matchesG_fixRec (ρ := ρ) (binds := b1) (idx := j) (w := w')).mpr ((hEq j _ w').mpr hM)) idx w

theorem starLang_nil {L : TokLang Tok} : StarLang L [] :=
  ⟨[], rfl, fun _ h => by cases h⟩

theorem starLang_snoc {L : TokLang Tok} {w1 w2 : List Tok}
    (h1 : StarLang L w1) (h2 : L w2) : StarLang L (w1 ++ w2) := by
  rcases h1 with ⟨ws, rfl, hAll⟩
  refine ⟨ws ++ [w2], by simp [List.flatten_append], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hIn | hLast
  · exact hAll x hIn
  · simp only [List.mem_singleton] at hLast; subst hLast; exact h2

theorem extractEps?_sound [Action arr] {ctx : List Type} :
    {α : Type} → (g : Grammar arr Tok Payload ctx α) →
    ∀ {v : arr Unit α}, Rewrite.extractEps? g = some v →
    ∀ (ρ : LangEnv Tok ctx) w, MatchesG ρ g w ↔ w = []
  | _, .eps _, _, _, _, _ => matchesG_eps
  | _, .map _ g, _, h, ρ, w => by
    simp only [Rewrite.extractEps?] at h
    cases he : Rewrite.extractEps? g with
    | none => simp [he] at h
    | some v0 => exact matchesG_map.trans (extractEps?_sound g he ρ w)
  | _, .label _ g, _, h, ρ, w =>
    matchesG_label.trans (extractEps?_sound g h ρ w)
  | _, .tok _, _, h, _, _ => by simp [Rewrite.extractEps?] at h
  | _, .bot, _, h, _, _ => by simp [Rewrite.extractEps?] at h
  | _, .seq _ _, _, h, _, _ => by simp [Rewrite.extractEps?] at h
  | _, .alt _ _, _, h, _, _ => by simp [Rewrite.extractEps?] at h
  | _, .var _, _, h, _, _ => by simp [Rewrite.extractEps?] at h
  | _, .letIn _ _, _, h, _, _ => by simp [Rewrite.extractEps?] at h
  | _, .foldL _ _ _, _, h, _, _ => by simp [Rewrite.extractEps?] at h
  | _, .foldL1 _ _ _, _, h, _, _ => by simp [Rewrite.extractEps?] at h
  | _, .fixRec _ _, _, h, _, _ => by simp [Rewrite.extractEps?] at h

theorem combineAlts_sound {ctx : List Type} {α : Type}
    (acc : Grammar arr Tok Payload ctx α)
    (gs : List (Grammar arr Tok Payload ctx α))
    (ρ : LangEnv Tok ctx) (w : List Tok) :
    MatchesG ρ (Rewrite.combineAlts acc gs) w ↔
    MatchesG ρ acc w ∨ ∃ g ∈ gs, MatchesG ρ g w := by
  induction gs generalizing acc with
  | nil => simp [Rewrite.combineAlts]
  | cons g rest ih =>
    simp only [Rewrite.combineAlts]
    rw [ih (.alt acc g), matchesG_alt]
    constructor
    · rintro ((hA | hG) | ⟨g', hM, hM'⟩)
      · exact .inl hA
      · exact .inr ⟨g, List.Mem.head _, hG⟩
      · exact .inr ⟨g', List.Mem.tail _ hM, hM'⟩
    · rintro (hA | ⟨g', hM, hM'⟩)
      · exact .inl (.inl hA)
      · cases hM with
        | head => exact .inl (.inr hM')
        | tail _ hIn => exact .inr ⟨g', hIn, hM'⟩

-- ---------------------------------------------------------------------------
-- 1. Direct Left-Recursion Elimination Soundness (Arden's Lemma)
-- ---------------------------------------------------------------------------

theorem peelLeftVarView?_sound [Action arr] {ctx : List Type} {α : Type} :
    {γ : Type} → (g : Grammar arr Tok Payload (α :: ctx) γ) →
    (∀ {f : arr α γ}, Rewrite.peelLeftVarView? g = some (.bare f) →
      ∀ (L : TokLang Tok) (ρ : LangEnv Tok ctx) w, MatchesG (.cons L ρ) g w ↔ L w) ∧
    (∀ {β : Type} {step : arr (α × β) γ} {sfx : Grammar arr Tok Payload (α :: ctx) β},
      Rewrite.peelLeftVarView? g = some (.withSuffix step sfx) →
      ∀ (L : TokLang Tok) (ρ : LangEnv Tok ctx) w,
        MatchesG (.cons L ρ) g w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ L w1 ∧ MatchesG (.cons L ρ) sfx w2)
  | _, .var .here =>
    ⟨fun _ L ρ w => matchesG_var, fun h => by simp [Rewrite.peelLeftVarView?] at h⟩
  | _, .var (.there _) =>
    ⟨fun h => by simp [Rewrite.peelLeftVarView?] at h, fun h => by simp [Rewrite.peelLeftVarView?] at h⟩
  | _, .map f g => by
    have ⟨ihB, ihS⟩ := peelLeftVarView?_sound g
    refine ⟨fun h L ρ w => ?_, fun h L ρ w => ?_⟩
    · simp only [Rewrite.peelLeftVarView?] at h
      cases hp : Rewrite.peelLeftVarView? g with
      | none => simp [hp] at h
      | some v =>
        cases v with
        | bare _ => exact matchesG_map.trans (ihB hp L ρ w)
        | withSuffix _ _ => simp [hp] at h
    · simp only [Rewrite.peelLeftVarView?] at h
      cases hp : Rewrite.peelLeftVarView? g with
      | none => simp [hp] at h
      | some v =>
        cases v with
        | bare _ => simp [hp] at h
        | withSuffix step0 sfx0 =>
          simp only [hp, Option.some.injEq, Rewrite.LeftVarView.withSuffix.injEq] at h
          rcases h with ⟨rfl, _, hEq⟩; cases hEq
          exact matchesG_map.trans (ihS hp L ρ w)
  | _, .label _ g => by
    have ⟨ihB, ihS⟩ := peelLeftVarView?_sound g
    exact ⟨fun h L ρ w => by simp only [Rewrite.peelLeftVarView?] at h; exact matchesG_label.trans (ihB h L ρ w),
           fun h L ρ w => by simp only [Rewrite.peelLeftVarView?] at h; exact matchesG_label.trans (ihS h L ρ w)⟩
  | _, .seq g1 g2 => by
    have ⟨ihB, ihS⟩ := peelLeftVarView?_sound g1
    refine ⟨fun h => ?_, fun h L ρ w => ?_⟩
    · simp only [Rewrite.peelLeftVarView?] at h
      cases hp : Rewrite.peelLeftVarView? g1 with
      | none => simp [hp] at h
      | some v => cases v <;> simp [hp] at h
    · simp only [Rewrite.peelLeftVarView?] at h
      cases hp : Rewrite.peelLeftVarView? g1 with
      | none => simp [hp] at h
      | some v =>
        cases v with
        | bare f1 =>
          simp only [hp, Option.some.injEq, Rewrite.LeftVarView.withSuffix.injEq] at h
          rcases h with ⟨rfl, _, hEq⟩; cases hEq
          rw [matchesG_seq]
          exact exists_congr fun w1 => exists_congr fun w2 =>
            and_congr Iff.rfl (and_congr (ihB hp L ρ w1) Iff.rfl)
        | withSuffix step1 sfx1 =>
          simp only [hp, Option.some.injEq, Rewrite.LeftVarView.withSuffix.injEq] at h
          rcases h with ⟨rfl, _, hEq⟩; cases hEq
          rw [matchesG_seq]
          constructor
          · rintro ⟨w1, w2, rfl, h1, h2⟩
            rcases (ihS hp L ρ w1).mp h1 with ⟨u1, u2, rfl, hL, hSfx1⟩
            exact ⟨u1, u2 ++ w2, by simp [List.append_assoc], hL,
              matchesG_seq.mpr ⟨u2, w2, rfl, hSfx1, h2⟩⟩
          · rintro ⟨u1, v2, rfl, hL, hSeq⟩
            rcases matchesG_seq.mp hSeq with ⟨u2, w2, rfl, hSfx1, h2⟩
            exact ⟨u1 ++ u2, w2, by simp [List.append_assoc],
              (ihS hp L ρ (u1 ++ u2)).mpr ⟨u1, u2, rfl, hL, hSfx1⟩, h2⟩
  | _, .eps _ | _, .tok _ | _, .bot | _, .alt _ _
  | _, .letIn _ _ | _, .foldL _ _ _ | _, .foldL1 _ _ _ | _, .fixRec _ _ =>
    ⟨fun h => by simp [Rewrite.peelLeftVarView?] at h, fun h => by simp [Rewrite.peelLeftVarView?] at h⟩
termination_by _ g => sizeOf g

theorem peelLeftVar?_sound [Action arr] {ctx : List Type} {α γ : Type}
    (g : Grammar arr Tok Payload (α :: ctx) γ)
    {β : Type} {step : arr (α × β) γ} {sfx : Grammar arr Tok Payload (α :: ctx) β}
    (h : Rewrite.peelLeftVar? g = some ⟨step, sfx⟩)
    (L : TokLang Tok) (ρ : LangEnv Tok ctx) (w : List Tok) :
    MatchesG (.cons L ρ) g w ↔
    ∃ w1 w2, w = w1 ++ w2 ∧ L w1 ∧ MatchesG (.cons L ρ) sfx w2 := by
  unfold Rewrite.peelLeftVar? at h
  cases hp : Rewrite.peelLeftVarView? g with
  | none => simp [hp] at h
  | some v =>
    cases v with
    | bare _ => simp [hp] at h
    | withSuffix step0 sfx0 =>
      simp only [hp, Option.some.injEq, Rewrite.PeelLeftVar.mk.injEq] at h
      rcases h with ⟨rfl, _, hEq⟩; cases hEq
      exact (peelLeftVarView?_sound g).2 hp L ρ w

theorem splitLeftRecAlts_sound [Action arr] {ctx : List Type} {α : Type} :
    (body : Grammar arr Tok Payload (α :: ctx) α) →
    ∀ (L : TokLang Tok) (ρ : LangEnv Tok ctx) (w : List Tok),
    let (recs, bases) := Rewrite.splitLeftRecAlts body
    MatchesG (.cons L ρ) body w ↔
    (∃ br ∈ recs, match br with
      | ⟨_, sfx⟩ => ∃ w1 w2, w = w1 ++ w2 ∧ L w1 ∧ MatchesG (.cons L ρ) sfx w2) ∨
    (∃ b ∈ bases, MatchesG (.cons L ρ) b w)
  | .alt g1 g2, L, ρ, w => by
    have ih1 := splitLeftRecAlts_sound g1 L ρ w
    have ih2 := splitLeftRecAlts_sound g2 L ρ w
    simp only [Rewrite.splitLeftRecAlts, matchesG_alt, List.mem_append]
    dsimp only at ih1 ih2 ⊢
    rw [ih1, ih2]
    grind
  | .eps v, L, ρ, w => by
    simp only [Rewrite.splitLeftRecAlts, Rewrite.peelLeftVar?, Rewrite.peelLeftVarView?]
    simp
  | .tok t, L, ρ, w => by
    simp only [Rewrite.splitLeftRecAlts, Rewrite.peelLeftVar?, Rewrite.peelLeftVarView?]
    simp
  | .bot, L, ρ, w => by
    simp only [Rewrite.splitLeftRecAlts, Rewrite.peelLeftVar?, Rewrite.peelLeftVarView?]
    simp
  | .var i, L, ρ, w => by
    cases i <;> simp [Rewrite.splitLeftRecAlts, Rewrite.peelLeftVar?, Rewrite.peelLeftVarView?]
  | .map f g, L, ρ, w => by
    unfold Rewrite.splitLeftRecAlts
    cases hp : Rewrite.peelLeftVar? (.map f g) with
    | none => simp
    | some br =>
      rcases br with ⟨step, sfx⟩
      simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, false_and, exists_false, or_false]
      exact peelLeftVar?_sound (.map f g) hp L ρ w
  | .seq g1 g2, L, ρ, w => by
    unfold Rewrite.splitLeftRecAlts
    cases hp : Rewrite.peelLeftVar? (.seq g1 g2) with
    | none => simp
    | some br =>
      rcases br with ⟨step, sfx⟩
      simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, false_and, exists_false, or_false]
      exact peelLeftVar?_sound (.seq g1 g2) hp L ρ w
  | .letIn g1 g2, L, ρ, w => by
    simp only [Rewrite.splitLeftRecAlts, Rewrite.peelLeftVar?, Rewrite.peelLeftVarView?]
    simp
  | .label lbl g, L, ρ, w => by
    unfold Rewrite.splitLeftRecAlts
    cases hp : Rewrite.peelLeftVar? (.label lbl g) with
    | none => simp
    | some br =>
      rcases br with ⟨step, sfx⟩
      simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, false_and, exists_false, or_false]
      exact peelLeftVar?_sound (.label lbl g) hp L ρ w
  | .foldL step init b, L, ρ, w => by
    simp only [Rewrite.splitLeftRecAlts, Rewrite.peelLeftVar?, Rewrite.peelLeftVarView?]
    simp
  | .foldL1 step s b, L, ρ, w => by
    simp only [Rewrite.splitLeftRecAlts, Rewrite.peelLeftVar?, Rewrite.peelLeftVarView?]
    simp
  | .fixRec binds idx, L, ρ, w => by
    simp only [Rewrite.splitLeftRecAlts, Rewrite.peelLeftVar?, Rewrite.peelLeftVarView?]
    simp

theorem combineLeftRecBranches_sound [Action arr] {ctx : List Type} {α : Type}
    (acc : Rewrite.PeelLeftVar arr Tok Payload ctx α α)
    (rest : List (Rewrite.PeelLeftVar arr Tok Payload ctx α α))
    (L : TokLang Tok) (ρ : LangEnv Tok ctx) (w : List Tok) :
    (match Rewrite.combineLeftRecBranches acc rest with
     | ⟨_, sfx⟩ => MatchesG (.cons L ρ) sfx w) ↔
    (match acc with | ⟨_, sfx⟩ => MatchesG (.cons L ρ) sfx w) ∨
    ∃ br ∈ rest, match br with | ⟨_, sfx⟩ => MatchesG (.cons L ρ) sfx w := by
  induction rest generalizing acc with
  | nil => simp [Rewrite.combineLeftRecBranches]
  | cons br tl ih =>
    rcases acc with ⟨step1, sfx1⟩
    rcases br with ⟨step2, sfx2⟩
    simp only [Rewrite.combineLeftRecBranches]
    have hIH := ih ⟨Action.actCasePair step1 step2, .alt (.map Action.actInl sfx1) (.map Action.actInr sfx2)⟩
    dsimp only at hIH
    rw [hIH, matchesG_alt, matchesG_map, matchesG_map]
    constructor
    · rintro ((h1 | h2) | ⟨b, hM, hMb⟩)
      · exact .inl h1
      · exact .inr ⟨⟨step2, sfx2⟩, List.Mem.head _, h2⟩
      · exact .inr ⟨b, List.Mem.tail _ hM, hMb⟩
    · rintro (h1 | ⟨b, hM, hMb⟩)
      · exact .inl (.inl h1)
      · cases hM with
        | head => exact .inl (.inr hMb)
        | tail _ hIn => exact .inr ⟨b, hIn, hMb⟩

/-- **Arden's Lemma on Least Fixed Points**:
    For any monotone grammar operators `B` (`base`) and `S` (`sfx`),
    `lfp (X ↦ B(X) ∪ X · S(X)) = lfp (X ↦ B(X) · S(X)*)`. -/
theorem arden_fixRec_foldL1 {ctx : List Type} {α β : Type}
    (ρ : LangEnv Tok ctx)
    (body base : Grammar arr Tok Payload (α :: ctx) α)
    (sfx : Grammar arr Tok Payload (α :: ctx) β)
    (step : arr (α × β) α)
    (hBody : ∀ (L : TokLang Tok) w,
      MatchesG (.cons L ρ) body w ↔
      MatchesG (.cons L ρ) base w ∨
      ∃ w1 w2, w = w1 ++ w2 ∧ L w1 ∧ MatchesG (.cons L ρ) sfx w2)
    (w : List Tok) :
    MatchesG ρ (.fixRec (recs := [α]) (.cons (.foldL1 step base sfx) .nil) .here) w ↔
    MatchesG ρ (.fixRec (recs := [α]) (.cons body .nil) .here) w := by
  let L_orig := MatchesG ρ (.fixRec (recs := [α]) (.cons body .nil) .here)
  let L_new  := MatchesG ρ (.fixRec (recs := [α]) (.cons (.foldL1 step base sfx) .nil) .here)
  constructor
  · -- Direction `L_new ⊆ L_orig`: show `B(L_orig) · S(L_orig)* ⊆ L_orig`
    refine matchesG_fixRec_single_ind ρ (.foldL1 step base sfx) L_orig ?_ w
    intro u hFold
    rcases matchesG_foldL1.mp hFold with ⟨wB, wS, rfl, hB, ws, rfl, hAll⟩
    have hBaseIn : L_orig wB :=
      (matchesG_fixRec_single ρ body wB).mpr ((hBody L_orig wB).mpr (.inl hB))
    have hInd : ∀ (xs : List (List Tok)) (acc : List Tok),
        L_orig acc → (∀ x ∈ xs, MatchesG (.cons L_orig ρ) sfx x) →
        L_orig (acc ++ xs.flatten) := by
      intro xs
      induction xs with
      | nil => intro acc hA _; simpa using hA
      | cons x xs ih =>
        intro acc hA hAll'
        have hNext : L_orig (acc ++ x) :=
          (matchesG_fixRec_single ρ body _).mpr
            ((hBody L_orig _).mpr (.inr ⟨acc, x, rfl, hA, hAll' x (List.Mem.head _)⟩))
        simpa [List.flatten_cons, List.append_assoc] using
          ih (acc ++ x) hNext (fun y hy => hAll' y (List.Mem.tail _ hy))
    exact hInd ws wB hBaseIn hAll
  · -- Direction `L_orig ⊆ L_new`: show `B(L_new) ∪ L_new · S(L_new) ⊆ L_new`
    refine matchesG_fixRec_single_ind ρ body L_new ?_ w
    intro u hB
    rcases (hBody L_new u).mp hB with hBase | ⟨w1, w2, rfl, hL1, hSfx2⟩
    · exact (matchesG_fixRec_single ρ (.foldL1 step base sfx) u).mpr
        (matchesG_foldL1.mpr ⟨u, [], by simp, hBase, starLang_nil⟩)
    · have hUnf := matchesG_foldL1.mp ((matchesG_fixRec_single ρ (.foldL1 step base sfx) w1).mp hL1)
      rcases hUnf with ⟨u1, u2, rfl, hBase1, hStar1⟩
      exact (matchesG_fixRec_single ρ (.foldL1 step base sfx) _).mpr
        (matchesG_foldL1.mpr ⟨u1, u2 ++ w2, by simp [List.append_assoc], hBase1, starLang_snoc hStar1 hSfx2⟩)

theorem elimDirectLeftRecBody_sound [Action arr] {ctx : List Type} {α : Type}
    (ρ : LangEnv Tok ctx)
    (body : Grammar arr Tok Payload (α :: ctx) α) (w : List Tok) :
    MatchesG ρ (.fixRec (recs := [α]) (.cons (Rewrite.elimDirectLeftRecBody body) .nil) .here) w ↔
    MatchesG ρ (.fixRec (recs := [α]) (.cons body .nil) .here) w := by
  unfold Rewrite.elimDirectLeftRecBody
  cases hSp : Rewrite.splitLeftRecAlts body with
  | mk recs bases =>
    cases recs with
    | nil => exact Iff.rfl
    | cons r0 rs =>
      cases bases with
      | nil => exact Iff.rfl
      | cons b0 bs =>
        dsimp only
        cases hComb : Rewrite.combineLeftRecBranches r0 rs with
        | mk step sfx =>
          have hBodyIff : ∀ (L : TokLang Tok) u,
              MatchesG (.cons L ρ) body u ↔
              MatchesG (.cons L ρ) (Rewrite.combineAlts b0 bs) u ∨
              ∃ w1 w2, u = w1 ++ w2 ∧ L w1 ∧ MatchesG (.cons L ρ) sfx w2 := by
            intro L u
            have hS := splitLeftRecAlts_sound body L ρ u
            rw [hSp] at hS
            dsimp only at hS
            rw [hS, combineAlts_sound b0 bs (.cons L ρ) u]
            have hSfxIff : ∀ v, MatchesG (.cons L ρ) sfx v ↔
                (match r0 with | ⟨_, s⟩ => MatchesG (.cons L ρ) s v) ∨
                ∃ br ∈ rs, match br with | ⟨_, s⟩ => MatchesG (.cons L ρ) s v := by
              intro v
              have hC := combineLeftRecBranches_sound r0 rs L ρ v
              rw [hComb] at hC; exact hC
            constructor
            · rintro (⟨br, hM, hBr⟩ | ⟨b, hM, hB⟩)
              · refine .inr ?_
                cases hM with
                | head =>
                  rcases r0 with ⟨_, s0⟩; rcases hBr with ⟨w1, w2, rfl, hL, hS0⟩
                  exact ⟨w1, w2, rfl, hL, (hSfxIff w2).mpr (.inl hS0)⟩
                | tail _ hIn =>
                  rcases br with ⟨_, s⟩; rcases hBr with ⟨w1, w2, rfl, hL, hS⟩
                  exact ⟨w1, w2, rfl, hL, (hSfxIff w2).mpr (.inr ⟨⟨_, s⟩, hIn, hS⟩)⟩
              · cases hM with
                | head => exact .inl (.inl hB)
                | tail _ hIn => exact .inl (.inr ⟨b, hIn, hB⟩)
            · rintro ((hB0 | ⟨b, hIn, hB⟩) | ⟨w1, w2, rfl, hL, hSfx⟩)
              · exact .inr ⟨b0, List.Mem.head _, hB0⟩
              · exact .inr ⟨b, List.Mem.tail _ hIn, hB⟩
              · rcases (hSfxIff w2).mp hSfx with hR0 | ⟨br, hIn, hBr⟩
                · refine .inl ⟨r0, List.Mem.head _, ?_⟩
                  rcases r0 with ⟨_, s0⟩; exact ⟨w1, w2, rfl, hL, hR0⟩
                · refine .inl ⟨br, List.Mem.tail _ hIn, ?_⟩
                  rcases br with ⟨_, s⟩; exact ⟨w1, w2, rfl, hL, hBr⟩
          cases hEps : Rewrite.extractEps? (Rewrite.combineAlts b0 bs) with
          | none =>
            exact arden_fixRec_foldL1 ρ body (Rewrite.combineAlts b0 bs) sfx step hBodyIff w
          | some initVal =>
            have hFoldEq : ∀ (ρ' : LangEnv Tok (α :: ctx)) u,
                MatchesG ρ' (.foldL step initVal sfx) u ↔
                MatchesG ρ' (.foldL1 step (Rewrite.combineAlts b0 bs) sfx) u := by
              intro ρ' u
              rw [matchesG_foldL, matchesG_foldL1]
              constructor
              · intro hSt
                exact ⟨[], u, rfl, (extractEps?_sound _ hEps ρ' []).mpr rfl, hSt⟩
              · rintro ⟨w1, w2, rfl, hB1, hSt⟩
                have hNil := (extractEps?_sound _ hEps ρ' w1).mp hB1
                subst hNil; simpa using hSt
            have hCong := matchesG_fixRec_congr (recs := [α])
              (b1 := .cons (.foldL step initVal sfx) .nil)
              (b2 := .cons (.foldL1 step (Rewrite.combineAlts b0 bs) sfx) .nil)
              (fun i ρ' u => by cases i with | here => exact hFoldEq ρ' u | there i' => cases i')
              ρ .here w
            exact hCong.trans (arden_fixRec_foldL1 ρ body (Rewrite.combineAlts b0 bs) sfx step hBodyIff w)

theorem elimDirectLeftRecFix_sound [Action arr] {ctx : List Type} :
    {recs : List Type} → {α : Type} →
    (binds : RecBinds arr Tok Payload (recs ++ ctx) recs) → (idx : Idx recs α) →
    ∀ (ρ : LangEnv Tok ctx) w,
      MatchesG ρ (Rewrite.elimDirectLeftRecFix binds idx) w ↔
      MatchesG ρ (.fixRec binds idx) w
  | [_], _, .cons body .nil, .here, ρ, w =>
    elimDirectLeftRecBody_sound ρ body w
  | [], _, .nil, idx, _, _ => by cases idx
  | [_], _, .cons _ .nil, .there idx, _, _ => by cases idx
  | _ :: _ :: _, _, _, _, _, _ => Iff.rfl

mutual
/-- Exact token-language soundness of direct left-recursion elimination (`elimDirectLeftRec`). -/
theorem elimDirectLeftRec_sound [Action arr] {ctx : List Type} :
    {α : Type} → (g : Grammar arr Tok Payload ctx α) →
    ∀ (ρ : LangEnv Tok ctx) w, MatchesG ρ (Rewrite.elimDirectLeftRec g) w ↔ MatchesG ρ g w
  | _, .eps _, _, _ => Iff.rfl
  | _, .tok _, _, _ => Iff.rfl
  | _, .bot, _, _ => Iff.rfl
  | _, .map _ g, ρ, w => by
    simp only [Rewrite.elimDirectLeftRec, matchesG_map]
    exact elimDirectLeftRec_sound g ρ w
  | _, .seq g1 g2, ρ, w => by
    simp only [Rewrite.elimDirectLeftRec, matchesG_seq]
    exact exists_congr fun w1 => exists_congr fun w2 =>
      and_congr Iff.rfl (and_congr (elimDirectLeftRec_sound g1 ρ w1) (elimDirectLeftRec_sound g2 ρ w2))
  | _, .alt g1 g2, ρ, w => by
    simp only [Rewrite.elimDirectLeftRec, matchesG_alt]
    exact or_congr (elimDirectLeftRec_sound g1 ρ w) (elimDirectLeftRec_sound g2 ρ w)
  | _, .var _, _, _ => Iff.rfl
  | _, .letIn g1 g2, ρ, w => by
    simp only [Rewrite.elimDirectLeftRec, matchesG_letIn]
    have hEnv := matchesG_congr_env (ρ1 := .cons (MatchesG ρ (Rewrite.elimDirectLeftRec g1)) ρ)
      (ρ2 := .cons (MatchesG ρ g1) ρ) (Rewrite.elimDirectLeftRec g2) (fun i u => by
        cases i with
        | here => exact elimDirectLeftRec_sound g1 ρ u
        | there _ => exact Iff.rfl) w
    exact hEnv.trans (elimDirectLeftRec_sound g2 _ w)
  | _, .label _ g, ρ, w => by
    simp only [Rewrite.elimDirectLeftRec, matchesG_label]
    exact elimDirectLeftRec_sound g ρ w
  | _, .foldL _ _ b, ρ, w => by
    simp only [Rewrite.elimDirectLeftRec, matchesG_foldL]
    exact ⟨fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (elimDirectLeftRec_sound b ρ x).mp (hAll x hx)⟩,
           fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (elimDirectLeftRec_sound b ρ x).mpr (hAll x hx)⟩⟩
  | _, .foldL1 _ s b, ρ, w => by
    simp only [Rewrite.elimDirectLeftRec, matchesG_foldL1]
    exact exists_congr fun w1 => exists_congr fun w2 =>
      and_congr Iff.rfl (and_congr (elimDirectLeftRec_sound s ρ w1)
        ⟨fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (elimDirectLeftRec_sound b ρ x).mp (hAll x hx)⟩,
         fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (elimDirectLeftRec_sound b ρ x).mpr (hAll x hx)⟩⟩)
  | _, .fixRec binds idx, ρ, w => by
    simp only [Rewrite.elimDirectLeftRec]
    exact (elimDirectLeftRecFix_sound (Rewrite.elimDirectLeftRecRecBinds binds) idx ρ w).trans
      (matchesG_fixRec_congr (elimDirectLeftRecRecBinds_sound binds) ρ idx w)

theorem elimDirectLeftRecRecBinds_sound [Action arr] {fullCtx : List Type} :
    {recs : List Type} → (binds : RecBinds arr Tok Payload fullCtx recs) →
    ∀ {β} (i : Idx recs β) (ρ : LangEnv Tok fullCtx) w,
      MatchesG ρ (lookupRecBind i (Rewrite.elimDirectLeftRecRecBinds binds)) w ↔
      MatchesG ρ (lookupRecBind i binds) w
  | _, .nil, _, i, _, _ => by cases i
  | _, .cons g rest, _, .here, ρ, w => elimDirectLeftRec_sound g ρ w
  | _, .cons _ rest, _, .there i', ρ, w => elimDirectLeftRecRecBinds_sound rest i' ρ w
end

-- ---------------------------------------------------------------------------
-- 2. Left-Factoring Soundness
-- ---------------------------------------------------------------------------

theorem peelLeadTokView?_sound [Action arr] {ctx : List Type} :
    {γ : Type} → (g : Grammar arr Tok Payload ctx γ) →
    (∀ {t : Tok} {f : arr (Payload t) γ}, Rewrite.peelLeadTokView? g = some (.bare t f) →
      ∀ (ρ : LangEnv Tok ctx) w, MatchesG ρ g w ↔ w = [t]) ∧
    (∀ {β : Type} {t : Tok} {act : arr (Payload t × β) γ} {tail : Grammar arr Tok Payload ctx β},
      Rewrite.peelLeadTokView? g = some (.withTail t act tail) →
      ∀ (ρ : LangEnv Tok ctx) w, MatchesG ρ g w ↔ ∃ w2, w = t :: w2 ∧ MatchesG ρ tail w2)
  | _, .tok t0 =>
    ⟨fun h ρ w => by
       simp only [Rewrite.peelLeadTokView?, Option.some.injEq, Rewrite.LeadTokView.bare.injEq] at h
       rcases h with ⟨rfl, _⟩; exact matchesG_tok,
     fun h => by simp [Rewrite.peelLeadTokView?] at h⟩
  | _, .map f g => by
    have ⟨ihB, ihT⟩ := peelLeadTokView?_sound g
    refine ⟨fun h ρ w => ?_, fun h ρ w => ?_⟩
    · simp only [Rewrite.peelLeadTokView?] at h
      cases hp : Rewrite.peelLeadTokView? g with
      | none => simp [hp] at h
      | some v =>
        cases v with
        | bare t0 f0 =>
          simp only [hp, Option.some.injEq, Rewrite.LeadTokView.bare.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact matchesG_map.trans (ihB hp ρ w)
        | withTail _ _ _ => simp [hp] at h
    · simp only [Rewrite.peelLeadTokView?] at h
      cases hp : Rewrite.peelLeadTokView? g with
      | none => simp [hp] at h
      | some v =>
        cases v with
        | bare _ _ => simp [hp] at h
        | withTail t0 act0 tail0 =>
          simp only [hp, Option.some.injEq, Rewrite.LeadTokView.withTail.injEq] at h
          rcases h with ⟨rfl, rfl, _, hEq⟩; cases hEq
          exact matchesG_map.trans (ihT hp ρ w)
  | _, .label _ g => by
    have ⟨ihB, ihT⟩ := peelLeadTokView?_sound g
    exact ⟨fun h ρ w => matchesG_label.trans (ihB h ρ w),
           fun h ρ w => matchesG_label.trans (ihT h ρ w)⟩
  | _, .seq g1 g2 => by
    have ⟨ihB, ihT⟩ := peelLeadTokView?_sound g1
    refine ⟨fun h => ?_, fun h ρ w => ?_⟩
    · simp only [Rewrite.peelLeadTokView?] at h
      cases hp : Rewrite.peelLeadTokView? g1 with
      | none => simp [hp] at h
      | some v => cases v <;> simp [hp] at h
    · simp only [Rewrite.peelLeadTokView?] at h
      cases hp : Rewrite.peelLeadTokView? g1 with
      | none => simp [hp] at h
      | some v =>
        cases v with
        | bare t0 f0 =>
          simp only [hp, Option.some.injEq, Rewrite.LeadTokView.withTail.injEq] at h
          rcases h with ⟨rfl, rfl, _, hEq⟩; cases hEq
          rw [matchesG_seq]
          constructor
          · rintro ⟨w1, w2, rfl, h1, h2⟩
            have hEq1 := (ihB hp ρ w1).mp h1; subst hEq1
            exact ⟨w2, rfl, h2⟩
          · rintro ⟨w2, rfl, h2⟩
            exact ⟨[t0], w2, rfl, (ihB hp ρ [t0]).mpr rfl, h2⟩
        | withTail t0 act0 tail0 =>
          simp only [hp, Option.some.injEq, Rewrite.LeadTokView.withTail.injEq] at h
          rcases h with ⟨rfl, rfl, _, hEq⟩; cases hEq
          rw [matchesG_seq]
          constructor
          · rintro ⟨w1, w2, rfl, h1, h2⟩
            rcases (ihT hp ρ w1).mp h1 with ⟨u1, rfl, hT0⟩
            exact ⟨u1 ++ w2, rfl, matchesG_seq.mpr ⟨u1, w2, rfl, hT0, h2⟩⟩
          · rintro ⟨v2, rfl, hSeq⟩
            rcases matchesG_seq.mp hSeq with ⟨u1, w2, rfl, hT0, h2⟩
            exact ⟨t0 :: u1, w2, rfl, (ihT hp ρ (t0 :: u1)).mpr ⟨u1, rfl, hT0⟩, h2⟩
  | _, .eps _ | _, .bot | _, .alt _ _ | _, .var _
  | _, .letIn _ _ | _, .foldL _ _ _ | _, .foldL1 _ _ _ | _, .fixRec _ _ =>
    ⟨fun h => by simp [Rewrite.peelLeadTokView?] at h, fun h => by simp [Rewrite.peelLeadTokView?] at h⟩

theorem peelLeadTok?_sound [Action arr] {ctx : List Type} {γ : Type}
    (g : Grammar arr Tok Payload ctx γ)
    {β : Type} {t : Tok} {act : arr (Payload t × β) γ} {tail : Grammar arr Tok Payload ctx β}
    (h : Rewrite.peelLeadTok? g = some ⟨t, act, tail⟩)
    (ρ : LangEnv Tok ctx) (w : List Tok) :
    MatchesG ρ g w ↔ ∃ w2, w = t :: w2 ∧ MatchesG ρ tail w2 := by
  unfold Rewrite.peelLeadTok? at h
  cases hp : Rewrite.peelLeadTokView? g with
  | none => simp [hp] at h
  | some v =>
    cases v with
    | bare t0 f0 =>
      simp only [hp, Option.some.injEq, Rewrite.PeelLeadTok.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _, hEq⟩; cases hEq
      rw [(peelLeadTokView?_sound g).1 hp ρ w]
      constructor
      · intro rfl; exact ⟨[], rfl, matchesG_eps.mpr rfl⟩
      · rintro ⟨w2, rfl, hE⟩; rw [matchesG_eps.mp hE]
    | withTail t0 act0 tail0 =>
      simp only [hp, Option.some.injEq, Rewrite.PeelLeadTok.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _, hEq⟩; cases hEq
      exact (peelLeadTokView?_sound g).2 hp ρ w

private def entryMatches {ctx : List Type} {α : Type}
    (ρ : LangEnv Tok ctx) : Rewrite.FactoredEntry arr Tok Payload ctx α → TokLang Tok
  | .single orig _ => MatchesG ρ orig
  | .factored t _ tail => fun w => ∃ w2, w = t :: w2 ∧ MatchesG ρ tail w2

private def entryValid [Action arr] {ctx : List Type} {α : Type} :
    Rewrite.FactoredEntry arr Tok Payload ctx α → Prop
  | .single orig (some ⟨t, _, tail⟩) =>
    ∀ (ρ : LangEnv Tok ctx) w, MatchesG ρ orig w ↔ ∃ w2, w = t :: w2 ∧ MatchesG ρ tail w2
  | _ => True

private theorem insertBranch_sound [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (g : Grammar arr Tok Payload ctx α)
    (entries : List (Rewrite.FactoredEntry arr Tok Payload ctx α))
    (hValid : ∀ e ∈ entries, entryValid e) :
    (∀ e ∈ Rewrite.insertBranch g entries, entryValid e) ∧
    (∀ (ρ : LangEnv Tok ctx) w,
      (∃ e ∈ Rewrite.insertBranch g entries, entryMatches ρ e w) ↔
      MatchesG ρ g w ∨ ∃ e ∈ entries, entryMatches ρ e w) := by
  unfold Rewrite.insertBranch
  cases hp : Rewrite.peelLeadTok? g with
  | none =>
    refine ⟨fun e hm => ?_, fun ρ w => ?_⟩
    · rcases List.mem_append.mp hm with h1 | h2
      · exact hValid e h1
      · simp only [List.mem_singleton] at h2; subst h2; trivial
    · constructor
      · rintro ⟨e, hm, hE⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact .inr ⟨e, h1, hE⟩
        · simp only [List.mem_singleton] at h2; subst h2; exact .inl hE
      · rintro (hG | ⟨e, hm, hE⟩)
        · exact ⟨.single g none, List.mem_append_right _ (List.Mem.head _), hG⟩
        · exact ⟨e, List.mem_append_left _ hm, hE⟩
  | some p =>
    rcases p with ⟨t2, act2, tail2⟩
    have hPeelG := peelLeadTok?_sound g hp
    dsimp only
    induction entries with
    | nil =>
      refine ⟨fun e hm => ?_, fun ρ w => ?_⟩
      · simp only [Rewrite.insertBranch.go, List.mem_singleton] at hm; subst hm
        exact hPeelG
      · simp [Rewrite.insertBranch.go, entryMatches]
    | cons e rest ih =>
      have hVHead := hValid e (List.Mem.head _)
      have hVRest : ∀ e' ∈ rest, entryValid e' := fun e' hm => hValid e' (List.Mem.tail _ hm)
      have ⟨hRestVal, hRestIff⟩ := ih hVRest
      cases e with
      | single orig opt =>
        cases opt with
        | none =>
          simp only [Rewrite.insertBranch.go]
          refine ⟨fun e' hm => ?_, fun ρ w => ?_⟩
          · cases hm with
            | head => trivial
            | tail _ hin => exact hRestVal e' hin
          · simp only [List.mem_cons, exists_eq_or_imp]
            rw [hRestIff ρ w]; grind
        | some p1 =>
          rcases p1 with ⟨t1, act1, tail1⟩
          simp only [Rewrite.insertBranch.go]
          by_cases hEq : t1 = t2
          · subst hEq
            simp only [↓reduceDIte]
            refine ⟨fun e' hm => ?_, fun ρ w => ?_⟩
            · cases hm with
              | head => trivial
              | tail _ hin => exact hVRest e' hin
            · simp only [List.mem_cons, exists_eq_or_imp, entryMatches, matchesG_alt, matchesG_map]
              rw [hVHead ρ w, hPeelG ρ w]
              constructor
              · rintro (⟨w2, rfl, h1 | h2⟩ | hR)
                · exact .inr (.inl ⟨w2, rfl, h1⟩)
                · exact .inl ⟨w2, rfl, h2⟩
                · exact .inr (.inr hR)
              · rintro (⟨w2, rfl, h2⟩ | ⟨w2, rfl, h1⟩ | hR)
                · exact .inl ⟨w2, rfl, .inr h2⟩
                · exact .inl ⟨w2, rfl, .inl h1⟩
                · exact .inr hR
          · simp only [hEq, ↓reduceDIte]
            refine ⟨fun e' hm => ?_, fun ρ w => ?_⟩
            · cases hm with
              | head => exact hVHead
              | tail _ hin => exact hRestVal e' hin
            · simp only [List.mem_cons, exists_eq_or_imp]
              rw [hRestIff ρ w]; grind
      | factored t1 act1 tail1 =>
        simp only [Rewrite.insertBranch.go]
        by_cases hEq : t1 = t2
        · subst hEq
          simp only [↓reduceDIte]
          refine ⟨fun e' hm => ?_, fun ρ w => ?_⟩
          · cases hm with
            | head => trivial
            | tail _ hin => exact hVRest e' hin
          · simp only [List.mem_cons, exists_eq_or_imp, entryMatches, matchesG_alt, matchesG_map]
            rw [hPeelG ρ w]
            constructor
            · rintro (⟨w2, rfl, h1 | h2⟩ | hR)
              · exact .inr (.inl ⟨w2, rfl, h1⟩)
              · exact .inl ⟨w2, rfl, h2⟩
              · exact .inr (.inr hR)
            · rintro (⟨w2, rfl, h2⟩ | ⟨w2, rfl, h1⟩ | hR)
              · exact .inl ⟨w2, rfl, .inr h2⟩
              · exact .inl ⟨w2, rfl, .inl h1⟩
              · exact .inr hR
        · simp only [hEq, ↓reduceDIte]
          refine ⟨fun e' hm => ?_, fun ρ w => ?_⟩
          · cases hm with
            | head => trivial
            | tail _ hin => exact hRestVal e' hin
          · simp only [List.mem_cons, exists_eq_or_imp]
            rw [hRestIff ρ w]; grind

private theorem groupBranches_sound [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (gs : List (Grammar arr Tok Payload ctx α))
    (acc : List (Rewrite.FactoredEntry arr Tok Payload ctx α))
    (hValid : ∀ e ∈ acc, entryValid e) (ρ : LangEnv Tok ctx) (w : List Tok) :
    (∃ e ∈ Rewrite.groupBranches gs acc, entryMatches ρ e w) ↔
    (∃ g ∈ gs, MatchesG ρ g w) ∨ (∃ e ∈ acc, entryMatches ρ e w) := by
  induction gs generalizing acc with
  | nil => simp [Rewrite.groupBranches]
  | cons g rest ih =>
    simp only [Rewrite.groupBranches]
    have ⟨hVal', hIns⟩ := insertBranch_sound g acc hValid
    rw [ih (Rewrite.insertBranch g acc) hVal', hIns ρ w]
    simp only [List.mem_cons, exists_eq_or_imp]
    grind

private theorem flattenAlts_sound {ctx : List Type} :
    {α : Type} → (g : Grammar arr Tok Payload ctx α) → ∀ (ρ : LangEnv Tok ctx) (w : List Tok),
    (∃ b ∈ Rewrite.flattenAlts g, MatchesG ρ b w) ↔ MatchesG ρ g w
  | _, .alt g1 g2, ρ, w => by
    have ih1 := flattenAlts_sound g1 ρ w
    have ih2 := flattenAlts_sound g2 ρ w
    simp only [Rewrite.flattenAlts, List.mem_append, matchesG_alt]
    rw [← ih1, ← ih2]
    grind
  | _, .map f g, ρ, w => by
    have ih := flattenAlts_sound g ρ w
    simp only [Rewrite.flattenAlts, List.mem_map, matchesG_map]
    rw [← ih]
    constructor
    · rintro ⟨_, ⟨b0, hM, rfl⟩, hMatch⟩
      exact ⟨b0, hM, matchesG_map.mp hMatch⟩
    · rintro ⟨b0, hM, hMatch⟩
      exact ⟨.map f b0, ⟨b0, hM, rfl⟩, matchesG_map.mpr hMatch⟩
  | _, .label _ g, ρ, w => by
    simp only [Rewrite.flattenAlts, matchesG_label]
    exact flattenAlts_sound g ρ w
  | _, .eps _, _, _ | _, .tok _, _, _ | _, .bot, _, _ | _, .seq _ _, _, _ | _, .var _, _, _
  | _, .letIn _ _, _, _ | _, .foldL _ _ _, _, _ | _, .foldL1 _ _ _, _, _ | _, .fixRec _ _, _, _ => by
    simp [Rewrite.flattenAlts]

mutual
theorem leftFactorAlt_sound [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (g : Grammar arr Tok Payload ctx α) (ρ : LangEnv Tok ctx) (w : List Tok) :
    MatchesG ρ (Rewrite.leftFactorAlt g) w ↔ MatchesG ρ g w := by
  unfold Rewrite.leftFactorAlt
  dsimp only
  let entries := Rewrite.groupBranches (Rewrite.flattenAlts g) []
  have hBud : Rewrite.listBudget entries ≤ Rewrite.tokCount g := by
    have h := Rewrite.groupBranches_budget (Rewrite.flattenAlts g) [] (fun _ hm => by cases hm)
    simp only [Rewrite.listBudget, Nat.zero_add, Rewrite.listTokCount_flattenAlts] at h
    exact h
  have hRen := renderFactoredEntries_sound (Rewrite.tokCount g) entries
    (fun e hm => Nat.le_trans (Rewrite.entryBudget_le_listBudget hm) hBud) ρ w
  have hGrp := groupBranches_sound (Rewrite.flattenAlts g) [] (fun _ hm => by cases hm) ρ w
  have hFlat := flattenAlts_sound g ρ w
  cases hList : Rewrite.renderFactoredEntries (Rewrite.tokCount g) entries
      (fun e hm => Nat.le_trans (Rewrite.entryBudget_le_listBudget hm) hBud) with
  | nil =>
    rw [hList] at hRen
    simp only [List.not_mem_nil, false_and, exists_false, false_iff] at hRen
    rw [matchesG_bot, false_iff]
    intro hG
    exact hRen (hGrp.mpr (.inl (hFlat.mpr hG)))
  | cons x xs =>
    rw [hList] at hRen
    rw [combineAlts_sound x xs ρ w]
    simp only [List.mem_cons, exists_eq_or_imp] at hRen
    rw [hRen, hGrp]
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    exact hFlat
termination_by (Rewrite.tokCount g, 1, 0)

theorem renderFactoredEntries_sound [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (bound : Nat) (es : List (Rewrite.FactoredEntry arr Tok Payload ctx α))
    (hAll : ∀ e ∈ es, Rewrite.entryBudget e ≤ bound)
    (ρ : LangEnv Tok ctx) (w : List Tok) :
    (∃ g ∈ Rewrite.renderFactoredEntries bound es hAll, MatchesG ρ g w) ↔
    (∃ e ∈ es, entryMatches ρ e w) := by
  cases es with
  | nil => simp [Rewrite.renderFactoredEntries]
  | cons e rest =>
    cases e with
    | single orig opt =>
      simp only [Rewrite.renderFactoredEntries, List.mem_cons, exists_eq_or_imp, entryMatches]
      exact or_congr Iff.rfl (renderFactoredEntries_sound bound rest (fun e' hm => hAll e' (List.Mem.tail _ hm)) ρ w)
    | factored t act tail =>
      have _hTailLt : Rewrite.tokCount tail < bound := by
        have hE := hAll (.factored t act tail) (List.Mem.head _)
        simp only [Rewrite.entryBudget] at hE; omega
      simp only [Rewrite.renderFactoredEntries, List.mem_cons, exists_eq_or_imp, entryMatches,
        matchesG_map, matchesG_seq, matchesG_tok]
      refine or_congr ?_ (renderFactoredEntries_sound bound rest (fun e' hm => hAll e' (List.Mem.tail _ hm)) ρ w)
      constructor
      · rintro ⟨w1, w2, rfl, rfl, hT⟩
        exact ⟨w2, rfl, (leftFactorAlt_sound tail ρ w2).mp hT⟩
      · rintro ⟨w2, rfl, hT⟩
        exact ⟨[t], w2, rfl, rfl, (leftFactorAlt_sound tail ρ w2).mpr hT⟩
termination_by (bound, 0, es.length)
end

mutual
/-- Exact token-language soundness of multi-token left-factoring (`leftFactor`). -/
theorem leftFactor_sound [DecidableEq Tok] [Action arr] {ctx : List Type} :
    {α : Type} → (g : Grammar arr Tok Payload ctx α) →
    ∀ (ρ : LangEnv Tok ctx) w, MatchesG ρ (Rewrite.leftFactor g) w ↔ MatchesG ρ g w
  | _, .eps _, _, _ => Iff.rfl
  | _, .tok _, _, _ => Iff.rfl
  | _, .bot, _, _ => Iff.rfl
  | _, .map _ g, ρ, w => by
    simp only [Rewrite.leftFactor, matchesG_map]
    exact leftFactor_sound g ρ w
  | _, .seq g1 g2, ρ, w => by
    simp only [Rewrite.leftFactor, matchesG_seq]
    exact exists_congr fun w1 => exists_congr fun w2 =>
      and_congr Iff.rfl (and_congr (leftFactor_sound g1 ρ w1) (leftFactor_sound g2 ρ w2))
  | _, .alt g1 g2, ρ, w => by
    simp only [Rewrite.leftFactor]
    rw [leftFactorAlt_sound (.alt (Rewrite.leftFactor g1) (Rewrite.leftFactor g2)) ρ w,
        matchesG_alt, matchesG_alt]
    exact or_congr (leftFactor_sound g1 ρ w) (leftFactor_sound g2 ρ w)
  | _, .var _, _, _ => Iff.rfl
  | _, .letIn g1 g2, ρ, w => by
    simp only [Rewrite.leftFactor, matchesG_letIn]
    have hEnv := matchesG_congr_env (ρ1 := .cons (MatchesG ρ (Rewrite.leftFactor g1)) ρ)
      (ρ2 := .cons (MatchesG ρ g1) ρ) (Rewrite.leftFactor g2) (fun i u => by
        cases i with
        | here => exact leftFactor_sound g1 ρ u
        | there _ => exact Iff.rfl) w
    exact hEnv.trans (leftFactor_sound g2 _ w)
  | _, .label _ g, ρ, w => by
    simp only [Rewrite.leftFactor, matchesG_label]
    exact leftFactor_sound g ρ w
  | _, .foldL _ _ b, ρ, w => by
    simp only [Rewrite.leftFactor, matchesG_foldL]
    exact ⟨fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (leftFactor_sound b ρ x).mp (hAll x hx)⟩,
           fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (leftFactor_sound b ρ x).mpr (hAll x hx)⟩⟩
  | _, .foldL1 _ s b, ρ, w => by
    simp only [Rewrite.leftFactor, matchesG_foldL1]
    exact exists_congr fun w1 => exists_congr fun w2 =>
      and_congr Iff.rfl (and_congr (leftFactor_sound s ρ w1)
        ⟨fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (leftFactor_sound b ρ x).mp (hAll x hx)⟩,
         fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (leftFactor_sound b ρ x).mpr (hAll x hx)⟩⟩)
  | _, .fixRec binds idx, ρ, w => by
    simp only [Rewrite.leftFactor]
    exact matchesG_fixRec_congr (leftFactorRecBinds_sound binds) ρ idx w

theorem leftFactorRecBinds_sound [DecidableEq Tok] [Action arr] {fullCtx : List Type} :
    {recs : List Type} → (binds : RecBinds arr Tok Payload fullCtx recs) →
    ∀ {β} (i : Idx recs β) (ρ : LangEnv Tok fullCtx) w,
      MatchesG ρ (lookupRecBind i (Rewrite.leftFactorRecBinds binds)) w ↔
      MatchesG ρ (lookupRecBind i binds) w
  | _, .nil, _, i, _, _ => by cases i
  | _, .cons g rest, _, .here, ρ, w => leftFactor_sound g ρ w
  | _, .cons _ rest, _, .there i', ρ, w => leftFactorRecBinds_sound rest i' ρ w
end

-- ---------------------------------------------------------------------------
-- 3. Nullable-Left Sequencing Unfolding Soundness
-- ---------------------------------------------------------------------------

theorem splitEps?_sound [Action arr] {ctx : List Type} :
    {α : Type} → (g : Grammar arr Tok Payload ctx α) →
    (∀ {v : arr Unit α}, Rewrite.splitEps? g = some (.pureEps v) →
      ∀ (ρ : LangEnv Tok ctx) w, MatchesG ρ g w ↔ w = []) ∧
    (∀ {g' : Grammar arr Tok Payload ctx α} {v : arr Unit α},
      Rewrite.splitEps? g = some (.altEps g' v) →
      ∀ (ρ : LangEnv Tok ctx) w, MatchesG ρ g w ↔ MatchesG ρ g' w ∨ w = [])
  | _, .eps _ =>
    ⟨fun _ _ _ => matchesG_eps, fun h => by simp [Rewrite.splitEps?] at h⟩
  | _, .alt a b => by
    refine ⟨fun h => ?_, fun h ρ w => ?_⟩
    · simp only [Rewrite.splitEps?] at h
      cases ha : Rewrite.extractEps? a <;> cases hb : Rewrite.extractEps? b <;> simp [ha, hb] at h
    · simp only [Rewrite.splitEps?] at h
      cases ha : Rewrite.extractEps? a with
      | some va =>
        cases hb : Rewrite.extractEps? b with
        | some vb => simp [ha, hb] at h
        | none =>
          simp only [ha, hb, Option.some.injEq, Rewrite.EpsSplit.altEps.injEq] at h
          rcases h with ⟨rfl, _⟩
          rw [matchesG_alt, extractEps?_sound a ha ρ w, or_comm]
      | none =>
        cases hb : Rewrite.extractEps? b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb, Option.some.injEq, Rewrite.EpsSplit.altEps.injEq] at h
          rcases h with ⟨rfl, _⟩
          rw [matchesG_alt, extractEps?_sound b hb ρ w]
  | _, .map f g => by
    have ⟨ihP, ihA⟩ := splitEps?_sound g
    refine ⟨fun h ρ w => ?_, fun h ρ w => ?_⟩
    · simp only [Rewrite.splitEps?] at h
      cases hs : Rewrite.splitEps? g with
      | none => simp [hs] at h
      | some sp =>
        cases sp with
        | pureEps _ => exact matchesG_map.trans (ihP hs ρ w)
        | altEps _ _ => simp [hs] at h
    · simp only [Rewrite.splitEps?] at h
      cases hs : Rewrite.splitEps? g with
      | none => simp [hs] at h
      | some sp =>
        cases sp with
        | pureEps _ => simp [hs] at h
        | altEps g0 v0 =>
          simp only [hs, Option.some.injEq, Rewrite.EpsSplit.altEps.injEq] at h
          rcases h with ⟨rfl, _⟩
          rw [matchesG_map, matchesG_map]
          exact ihA hs ρ w
  | _, .label _ g => by
    have ⟨ihP, ihA⟩ := splitEps?_sound g
    exact ⟨fun h ρ w => matchesG_label.trans (ihP h ρ w),
           fun h ρ w => matchesG_label.trans (ihA h ρ w)⟩
  | _, .tok _ | _, .bot | _, .seq _ _ | _, .var _
  | _, .letIn _ _ | _, .foldL _ _ _ | _, .foldL1 _ _ _ | _, .fixRec _ _ =>
    ⟨fun h => by simp [Rewrite.splitEps?] at h, fun h => by simp [Rewrite.splitEps?] at h⟩

theorem unfoldNullableSeqStep_sound [Action arr] {ctx : List Type} {α β : Type}
    (g1 : Grammar arr Tok Payload ctx α) (g2 : Grammar arr Tok Payload ctx β)
    (ρ : LangEnv Tok ctx) (w : List Tok) :
    MatchesG ρ (Rewrite.unfoldNullableSeqStep g1 g2) w ↔ MatchesG ρ (.seq g1 g2) w := by
  unfold Rewrite.unfoldNullableSeqStep
  cases hs : Rewrite.splitEps? g1 with
  | none => exact Iff.rfl
  | some sp =>
    cases sp with
    | pureEps v =>
      rw [matchesG_map, matchesG_seq]
      have h1 := (splitEps?_sound g1).1 hs ρ
      constructor
      · intro h2; exact ⟨[], w, rfl, (h1 []).mpr rfl, h2⟩
      · rintro ⟨w1, w2, rfl, hw1, h2⟩; rw [(h1 w1).mp hw1]; simpa using h2
    | altEps g1' v =>
      rw [matchesG_alt, matchesG_seq, matchesG_map, matchesG_seq]
      have h1 := (splitEps?_sound g1).2 hs ρ
      constructor
      · rintro (⟨w1, w2, rfl, h1', h2⟩ | h2)
        · exact ⟨w1, w2, rfl, (h1 w1).mpr (.inl h1'), h2⟩
        · exact ⟨[], w, rfl, (h1 []).mpr (.inr rfl), h2⟩
      · rintro ⟨w1, w2, rfl, hw1, h2⟩
        rcases (h1 w1).mp hw1 with h1' | rfl
        · exact .inl ⟨w1, w2, rfl, h1', h2⟩
        · exact .inr (by simpa using h2)

mutual
/-- Exact token-language soundness of nullable-left sequencing unfolding (`unfoldNullableSeq`). -/
theorem unfoldNullableSeq_sound [Action arr] {ctx : List Type} :
    {α : Type} → (g : Grammar arr Tok Payload ctx α) →
    ∀ (ρ : LangEnv Tok ctx) w, MatchesG ρ (Rewrite.unfoldNullableSeq g) w ↔ MatchesG ρ g w
  | _, .eps _, _, _ => Iff.rfl
  | _, .tok _, _, _ => Iff.rfl
  | _, .bot, _, _ => Iff.rfl
  | _, .map _ g, ρ, w => by
    simp only [Rewrite.unfoldNullableSeq, matchesG_map]
    exact unfoldNullableSeq_sound g ρ w
  | _, .seq g1 g2, ρ, w => by
    simp only [Rewrite.unfoldNullableSeq]
    rw [unfoldNullableSeqStep_sound (Rewrite.unfoldNullableSeq g1) (Rewrite.unfoldNullableSeq g2) ρ w,
        matchesG_seq, matchesG_seq]
    exact exists_congr fun w1 => exists_congr fun w2 =>
      and_congr Iff.rfl (and_congr (unfoldNullableSeq_sound g1 ρ w1) (unfoldNullableSeq_sound g2 ρ w2))
  | _, .alt g1 g2, ρ, w => by
    simp only [Rewrite.unfoldNullableSeq, matchesG_alt]
    exact or_congr (unfoldNullableSeq_sound g1 ρ w) (unfoldNullableSeq_sound g2 ρ w)
  | _, .var _, _, _ => Iff.rfl
  | _, .letIn g1 g2, ρ, w => by
    simp only [Rewrite.unfoldNullableSeq, matchesG_letIn]
    have hEnv := matchesG_congr_env (ρ1 := .cons (MatchesG ρ (Rewrite.unfoldNullableSeq g1)) ρ)
      (ρ2 := .cons (MatchesG ρ g1) ρ) (Rewrite.unfoldNullableSeq g2) (fun i u => by
        cases i with
        | here => exact unfoldNullableSeq_sound g1 ρ u
        | there _ => exact Iff.rfl) w
    exact hEnv.trans (unfoldNullableSeq_sound g2 _ w)
  | _, .label _ g, ρ, w => by
    simp only [Rewrite.unfoldNullableSeq, matchesG_label]
    exact unfoldNullableSeq_sound g ρ w
  | _, .foldL _ _ b, ρ, w => by
    simp only [Rewrite.unfoldNullableSeq, matchesG_foldL]
    exact ⟨fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (unfoldNullableSeq_sound b ρ x).mp (hAll x hx)⟩,
           fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (unfoldNullableSeq_sound b ρ x).mpr (hAll x hx)⟩⟩
  | _, .foldL1 _ s b, ρ, w => by
    simp only [Rewrite.unfoldNullableSeq, matchesG_foldL1]
    exact exists_congr fun w1 => exists_congr fun w2 =>
      and_congr Iff.rfl (and_congr (unfoldNullableSeq_sound s ρ w1)
        ⟨fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (unfoldNullableSeq_sound b ρ x).mp (hAll x hx)⟩,
         fun ⟨ws, hEq, hAll⟩ => ⟨ws, hEq, fun x hx => (unfoldNullableSeq_sound b ρ x).mpr (hAll x hx)⟩⟩)
  | _, .fixRec binds idx, ρ, w => by
    simp only [Rewrite.unfoldNullableSeq]
    exact matchesG_fixRec_congr (unfoldNullableSeqRecBinds_sound binds) ρ idx w

theorem unfoldNullableSeqRecBinds_sound [Action arr] {fullCtx : List Type} :
    {recs : List Type} → (binds : RecBinds arr Tok Payload fullCtx recs) →
    ∀ {β} (i : Idx recs β) (ρ : LangEnv Tok fullCtx) w,
      MatchesG ρ (lookupRecBind i (Rewrite.unfoldNullableSeqRecBinds binds)) w ↔
      MatchesG ρ (lookupRecBind i binds) w
  | _, .nil, _, i, _, _ => by cases i
  | _, .cons g rest, _, .here, ρ, w => unfoldNullableSeq_sound g ρ w
  | _, .cons _ rest, _, .there i', ρ, w => unfoldNullableSeqRecBinds_sound rest i' ρ w
end

-- ---------------------------------------------------------------------------
-- 4. Combined Rewrite Soundness & Full End-to-End Pipeline Theorem
-- ---------------------------------------------------------------------------

/--
**Combined Grammar Rewrite Soundness (`rewrite_sound`)**:
Applying direct left-recursion elimination, multi-token left-factoring, and
nullable-left sequencing unfolding preserves the exact denotational token
language for every grammar `g` and environment `ρ`:
```
MatchesG ρ (Rewrite.rewrite g) w ↔ MatchesG ρ g w
```
-/
theorem rewrite_sound [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (g : Grammar arr Tok Payload ctx α) (ρ : LangEnv Tok ctx) (w : List Tok) :
    MatchesG ρ (Rewrite.rewrite g) w ↔ MatchesG ρ g w := by
  unfold Rewrite.rewrite
  exact (unfoldNullableSeq_sound _ ρ w).trans
    ((leftFactor_sound _ ρ w).trans (elimDirectLeftRec_sound g ρ w))

/--
**End-to-End Verified Compilation with Automatic Rewrites (`compile_pipeline_rewrite_sound`)**:
For any raw closed grammar `g` (which may use direct left recursion, unfactored
common token prefixes, or nullable-left sequences): if `Rewrite.rewrite g`
typechecks to `cg`, then normalizing `cg` to DGNF and fusing with canonical
lexer `lex` accepts a byte stream `bs` if and only if `lex` tokenizes `bs`
into a token stream `ts` accepted by the **original** unrewritten grammar `g`.
-/
theorem compile_pipeline_rewrite_sound [DecidableEq Tok] [TokenName Tok] [Action arr]
    {S α : Type}
    (lex : CanonicalLexer arr S Tok Payload)
    (g : Grammar arr Tok Payload [] α)
    (cg : CheckedGrammar arr Tok Payload α)
    (hRaw : cg.raw = Rewrite.rewrite g)
    (bs : List UInt8) :
    MatchesFusedWithTrail (Fusion.fuse lex (DGNFNorm.normalize cg)) bs ↔
    ∃ ts : List Tok, LexMatches lex bs ts ∧ MatchesG .nil g ts := by
  rw [compile_pipeline_sound lex cg bs, hRaw]
  exact exists_congr fun ts => and_congr Iff.rfl (rewrite_sound g .nil ts)

end RewriteProofs
end Lasp
