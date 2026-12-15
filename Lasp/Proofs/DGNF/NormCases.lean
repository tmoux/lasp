import Lasp.Proofs.DGNF.NormPost
import Lasp.Proofs.DGNF.Elim

/-!
# Lasp.Proofs.DGNF.NormCases

Standalone per-constructor soundness lemmas for all 11 non-`fixRec` constructors
of `DGNFNorm.norm` (`.eps`, `.tok`, `.bot`, `.map`, `.seq`, `.alt`, `.var`,
`.letIn`, `.label`, `.foldL`, `.foldL1`).

All boilerplate state-extension, freshness, nullability, and suffix-appending
invariants are factored into `StateExt.mkFreshNTPost`, `mkFreshNTPost_leaf`,
`matchesDef_append_suffix`, and `freshLoop_of_nt_star_iff` in `NormPost.lean`.
-/

namespace Lasp

section NormCasesSection
variable {arr : Type → Type → Type} [Action arr] {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

-- 1. eps
theorem norm_eps_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (v : arr Unit α) (hSt : StateInv st ph nl) :
    NormPost st ph nl Γ env (.eps v) Tp.tEps
      (DGNFNorm.freshNT st ⟨none, [], [], some v⟩) :=
  mkFreshNTPost_leaf hSt ⟨none, [], [], some v⟩ rfl (fun _ => rfl) fun _ _ _ _ _ w => by
    rw [matchesG_eps]; simp [OpenNTDef.MatchesDef]

-- 2. tok
theorem norm_tok_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    (t : Tok) (hSt : StateInv st ph nl) :
    NormPost st ph nl Γ env (.tok t) (Tp.tTok t)
      (DGNFNorm.freshNT st ⟨none, [⟨t, .nil⟩], [], none⟩) :=
  mkFreshNTPost_leaf hSt ⟨none, [⟨t, .nil⟩], [], none⟩ rfl (fun h => by cases h) fun _ _ _ _ _ w => by
    rw [matchesG_tok]; simp [OpenNTDef.MatchesDef, MatchesSeqN]

-- 3. bot
theorem norm_bot_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (hSt : StateInv st ph nl) :
    NormPost st ph nl Γ env (.bot : Grammar arr Tok Payload ctx α) Tp.tBot
      (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))) :=
  mkFreshNTPost_leaf hSt OpenNTDef.empty rfl (fun h => by cases h) fun _ _ _ _ _ w => by
    rw [matchesG_bot]; simp [OpenNTDef.MatchesDef, OpenNTDef.empty]

-- 4. map
theorem norm_map_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α β : Type} (f : arr α β) (g : Grammar arr Tok Payload ctx α) (tp : Tp Tok)
    (s1 : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    {k1 : Nat} {ph1 nl1 : NTPred s1.st.ntSig}
    (h1 : NormPostData st ph nl Γ env g tp s1 k1 ph1 nl1) :
    let d1 := HList.lookup s1.val s1.st.nts
    let mappedTerms := d1.terms.map fun p => ⟨p.tok, NTSeq.append p.seq (.map f .nil)⟩
    let mappedVars := d1.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map f .nil)⟩
    let s2 := DGNFNorm.freshNT s1.st ⟨d1.label, mappedTerms, mappedVars, d1.eps.map (Action.actComp f)⟩
    NormPost st ph nl Γ env (.map f g) tp ⟨s2.st, Ren.comp s2.ren s1.ren, s2.val⟩ := by
  intro d1 mappedTerms mappedVars s2
  refine h1.toStateExt.mkFreshNTPost ⟨d1.label, mappedTerms, mappedVars, d1.eps.map (Action.actComp f)⟩
    (fun vp hM hN => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact extractPureMap_append_map vp0.seq f (h1.hSt'.ntPureNull s1.val vp0 hM0 hN))
    (fun vp hM => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact h1.hSt'.ntVarsArePh s1.val vp0 hM0)
    (fun hE => by rw [Option.isSome_map] at hE; exact h1.valNullBound.1 hE)
    (fun vp hM hN => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      have hB0 := h1.valNullBound.2 vp0 hM0 hN
      exact ⟨hB0.1, extractPureMap_append_map vp0.seq f hB0.2⟩)
    (fun hG => by simp [mappedVars, d1, h1.valGuarded hG])
    (fun Φ1 hV1 ρ hSat hEnvSem w => by
      rw [matchesG_map, ← (h1.sem Φ1 hV1).2 ρ hSat hEnvSem w,
          matchesOpen_NT_notPh_iff hV1 s1.val h1.valNotPh w]
      simp only [OpenNTDef.MatchesDef, mappedTerms, mappedVars, Option.isSome_map]
      refine or_congr Iff.rfl (or_congr ?_ ?_)
      · constructor
        · rintro ⟨_, hM, w1, rfl, hS⟩
          rcases List.mem_map.mp hM with ⟨tp0, hT0, rfl⟩
          rcases (matchesOpen_seq_append s1.st Φ1 tp0.seq (.map f .nil) w1).mp hS with ⟨u1, u2, rfl, hU1, hU2⟩
          rw [matchesOpen_seq_map_nil] at hU2; subst hU2
          exact ⟨tp0, hT0, u1, by simp, hU1⟩
        · rintro ⟨tp0, hT0, w1, rfl, hS⟩
          exact ⟨_, List.mem_map.mpr ⟨tp0, hT0, rfl⟩, w1, rfl,
            (matchesOpen_seq_append s1.st Φ1 tp0.seq (.map f .nil) w1).mpr ⟨w1, [], by simp, hS, rfl⟩⟩
      · constructor
        · rintro ⟨_, hM, w1, w2, rfl, hV, hS⟩
          rcases List.mem_map.mp hM with ⟨vp0, hV0, rfl⟩
          rcases (matchesOpen_seq_append s1.st Φ1 vp0.seq (.map f .nil) w2).mp hS with ⟨u1, u2, rfl, hU1, hU2⟩
          rw [matchesOpen_seq_map_nil] at hU2; subst hU2
          exact ⟨vp0, hV0, w1, u1, by simp, hV, hU1⟩
        · rintro ⟨vp0, hV0, w1, w2, rfl, hV, hS⟩
          exact ⟨_, List.mem_map.mpr ⟨vp0, hV0, rfl⟩, w1, w2, rfl, hV,
            (matchesOpen_seq_append s1.st Φ1 vp0.seq (.map f .nil) w2).mpr ⟨w2, [], by simp, hS, rfl⟩⟩)

-- 5a. seq (empty branch)
theorem norm_seq_empty_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α β : Type} {g1 : Grammar arr Tok Payload ctx α} {g2 : Grammar arr Tok Payload ctx β}
    {tp1 tp2 : Tp Tok}
    (hTy1 : HasType Γ g1 tp1) (hTy2 : HasType Γ g2 tp2)
    (hEmp : (Tp.isEmptyType tp1 || Tp.isEmptyType tp2) = true)
    (hSt : StateInv st ph nl) :
    NormPost st ph nl Γ env (.seq g1 g2) (Tp.tConcat tp1 tp2)
      (DGNFNorm.freshNT st (OpenNTDef.empty (r := α × β))) :=
  mkFreshNTPost_leaf hSt OpenNTDef.empty rfl (fun h => by cases h) fun _ _ ρ hSat _ w => by
    rw [matchesG_seq]
    simp only [OpenNTDef.MatchesDef, OpenNTDef.empty, Option.isSome_none,
      Bool.false_eq_true, false_and, List.not_mem_nil, exists_false, or_self, false_iff]
    rintro ⟨w1, w2, _, hM1, hM2⟩
    rcases Bool.or_eq_true_iff.mp hEmp with hE1 | hE2
    · exact isEmptyType_no_match hSat hTy1 hE1 w1 hM1
    · exact isEmptyType_no_match hSat hTy2 hE2 w2 hM2

-- 5b. seq (non-empty branch)
theorem norm_seq_nonempty_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α β : Type} {g1 : Grammar arr Tok Payload ctx α} {g2 : Grammar arr Tok Payload ctx β}
    {tp1 tp2 : Tp Tok}
    (hSep : Tp.separable tp1 tp2 = true)
    (s1 : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    {k1 : Nat} {ph1 nl1 : NTPred s1.st.ntSig}
    (h1 : NormPostData st ph nl Γ env g1 tp1 s1 k1 ph1 nl1)
    (s2 : NormStep arr Tok Payload s1.st.ntSig (fun sig => Idx sig β))
    {k2 : Nat} {ph2 nl2 : NTPred s2.st.ntSig}
    (h2 : NormPostData s1.st ph1 nl1 Γ (HList.map (EnvBind.rename s1.ren) env) g2 tp2 s2 k2 ph2 nl2) :
    let n1 : Idx s2.st.ntSig α := s2.ren s1.val
    let n2 : Idx s2.st.ntSig β := s2.val
    let d1 := HList.lookup n1 s2.st.nts
    let seqTerms := d1.terms.map fun p => ⟨p.tok, NTSeq.append p.seq (.cons n2 .nil)⟩
    let seqVars := d1.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.cons n2 .nil)⟩
    let s3 := DGNFNorm.freshNT s2.st ⟨d1.label, seqTerms, seqVars, none⟩
    NormPost st ph nl Γ env (.seq g1 g2) (Tp.tConcat tp1 tp2)
      ⟨s3.st, Ren.comp s3.ren (Ren.comp s2.ren s1.ren), s3.val⟩ := by
  intro n1 n2 d1 seqTerms seqVars s3
  have hNull1 : tp1.nullable = false := Tp.separable_not_left_nullable hSep
  have hN1Bound : NTNullBound s2.st nl2 n1 false := hNull1 ▸ h2.ntNullPres s1.val tp1.nullable h1.valNullBound
  refine (h1.toStateExt.comp h2.toStateExt).mkFreshNTPost ⟨d1.label, seqTerms, seqVars, none⟩
    (fun vp hM hN => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      cases (hN1Bound.2 vp0 hM0 hN).1)
    (fun vp hM => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact h2.hSt'.ntVarsArePh n1 vp0 hM0)
    (fun h => by cases h)
    (fun vp hM hN => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      cases (hN1Bound.2 vp0 hM0 hN).1)
    (fun hG => by
      have hG1 : tp1.guarded = true := by unfold Tp.tConcat at hG; split at hG <;> exact hG
      simp [seqVars, d1, n1, h2.ntVarsEmptyPres s1.val (h1.valGuarded hG1)])
    (fun Φ2 hV2 ρ hSat hEnvSem w => by
      have hSem2 := h2.sem Φ2 hV2
      have hSem1 := h1.sem (Φ2.pullback s2.ren) (oracleValid_pullback h2.phPres hV2)
      have hN1NotPh : ph2.get n1 = false := (h2.phPres s1.val).trans h1.valNotPh
      dsimp only [seqTerms, seqVars]
      rw [matchesDef_append_suffix s2.st Φ2 d1 (.cons n2 .nil) (MatchesG ρ g2)
            (fun u => (matchesOpen_seq_cons_nil s2.st Φ2 n2 u).trans
              (hSem2.2 ρ hSat (envSemInv_lift hSem1.1 hEnvSem) u))
            (ntNullBound_false_eps hN1Bound),
          matchesG_seq]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, false_or]
      exact exists_congr fun w1 => exists_congr fun w2 => and_congr Iff.rfl <| and_congr
        ((matchesOpen_NT_notPh_iff hV2 n1 hN1NotPh w1).symm.trans
          ((hSem2.1 s1.val w1).trans (hSem1.2 ρ hSat hEnvSem w1))) Iff.rfl)

-- 6. alt
theorem norm_alt_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} {g1 g2 : Grammar arr Tok Payload ctx α} {tp1 tp2 : Tp Tok}
    (s1 : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    {k1 : Nat} {ph1 nl1 : NTPred s1.st.ntSig}
    (h1 : NormPostData st ph nl Γ env g1 tp1 s1 k1 ph1 nl1)
    (s2 : NormStep arr Tok Payload s1.st.ntSig (fun sig => Idx sig α))
    {k2 : Nat} {ph2 nl2 : NTPred s2.st.ntSig}
    (h2 : NormPostData s1.st ph1 nl1 Γ (HList.map (EnvBind.rename s1.ren) env) g2 tp2 s2 k2 ph2 nl2) :
    let n1 : Idx s2.st.ntSig α := s2.ren s1.val
    let n2 : Idx s2.st.ntSig α := s2.val
    let d1 := HList.lookup n1 s2.st.nts
    let d2 := HList.lookup n2 s2.st.nts
    let s3 := DGNFNorm.freshNT s2.st
      ⟨none, d1.terms ++ d2.terms, d1.vars ++ d2.vars, d1.eps.orElse (fun _ => d2.eps)⟩
    NormPost st ph nl Γ env (.alt g1 g2) (Tp.tDisj tp1 tp2)
      ⟨s3.st, Ren.comp s3.ren (Ren.comp s2.ren s1.ren), s3.val⟩ := by
  intro n1 n2 d1 d2 s3
  have hN1Bound := h2.ntNullPres s1.val tp1.nullable h1.valNullBound
  refine (h1.toStateExt.comp h2.toStateExt).mkFreshNTPost
    ⟨none, d1.terms ++ d2.terms, d1.vars ++ d2.vars, d1.eps.orElse (fun _ => d2.eps)⟩
    (fun vp hM hN => (List.mem_append.mp hM).elim (h2.hSt'.ntPureNull n1 vp · hN) (h2.hSt'.ntPureNull n2 vp · hN))
    (fun vp hM => (List.mem_append.mp hM).elim (h2.hSt'.ntVarsArePh n1 vp) (h2.hSt'.ntVarsArePh n2 vp))
    (fun hE => by
      rcases (option_orElse_isSome _ _).mp hE with hE1 | hE2
      · simp [Tp.tDisj, hN1Bound.1 hE1]
      · simp [Tp.tDisj, h2.valNullBound.1 hE2])
    (fun vp hM hN => by
      rcases List.mem_append.mp hM with hM1 | hM2
      · have hB := hN1Bound.2 vp hM1 hN; exact ⟨by simp [Tp.tDisj, hB.1], hB.2⟩
      · have hB := h2.valNullBound.2 vp hM2 hN; exact ⟨by simp [Tp.tDisj, hB.1], hB.2⟩)
    (fun hG => by
      simp only [Tp.tDisj, Bool.and_eq_true] at hG
      simp [d1, d2, n1, n2, h2.ntVarsEmptyPres s1.val (h1.valGuarded hG.1), h2.valGuarded hG.2])
    (fun Φ2 hV2 ρ hSat hEnvSem w => by
      have hSem2 := h2.sem Φ2 hV2
      have hSem1 := h1.sem (Φ2.pullback s2.ren) (oracleValid_pullback h2.phPres hV2)
      have hN1NotPh : ph2.get n1 = false := (h2.phPres s1.val).trans h1.valNotPh
      have hN1Iff : MatchesOpen_NT s2.st Φ2 n1 w ↔ MatchesG ρ g1 w :=
        (hSem2.1 s1.val w).trans (hSem1.2 ρ hSat hEnvSem w)
      have hN2Iff : MatchesOpen_NT s2.st Φ2 n2 w ↔ MatchesG ρ g2 w :=
        hSem2.2 ρ hSat (envSemInv_lift hSem1.1 hEnvSem) w
      rw [matchesG_alt, ← hN1Iff, ← hN2Iff,
          matchesOpen_NT_notPh_iff hV2 n1 hN1NotPh w,
          matchesOpen_NT_notPh_iff hV2 n2 h2.valNotPh w]
      simp only [OpenNTDef.MatchesDef, option_orElse_isSome, List.mem_append]
      grind)

-- 7. var
theorem norm_var_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (idx : Idx ctx α)
    (hSt : StateInv st ph nl) (hEnvSyn : EnvSynInv st ph nl Γ env) :
    NormPost st ph nl Γ env (.var idx) (CtxTp.lookup idx Γ)
      (match HList.lookup idx env with
       | .envLet nid => ⟨st, Ren.id, nid⟩
       | .envFix alpha => DGNFNorm.freshNT st ⟨none, [], [⟨_, alpha, .nil⟩], none⟩) := by
  have hSyn := hEnvSyn idx
  cases hLk : HList.lookup idx env with
  | envLet nid =>
    rw [hLk] at hSyn
    refine ⟨0, ph, nl,
      { hShift := shiftRen_id, hSt' := hSt,
        phPres := fun _ => rfl, nullPres := fun _ => rfl, phFresh := fun nid _ => ⟨nid, rfl⟩,
        ntNullPres := fun _ _ hB => hB, ntVarsEmptyPres := fun _ hE => hE,
        valNotPh := hSyn.1, valNullBound := hSyn.2.1, valGuarded := hSyn.2.2,
        sem := fun Φ _ => ⟨fun _ _ => Iff.rfl, fun ρ _ hEnvSem w => by
          have hS := hEnvSem idx; rw [hLk] at hS; rw [matchesG_var]; exact hS w⟩ }⟩
  | envFix alpha =>
    rw [hLk] at hSyn
    refine (StateExt.refl hSt).mkFreshNTPost ⟨none, [], [⟨_, alpha, .nil⟩], none⟩
      (fun vp hM _ => by simp only [List.mem_singleton] at hM; subst hM; rfl)
      (fun vp hM => by simp only [List.mem_singleton] at hM; subst hM; exact hSyn.1)
      (fun h => by cases h)
      (fun vp hM hN => by
        simp only [List.mem_singleton] at hM; subst hM
        exact ⟨hSyn.2.1.symm.trans hN, rfl⟩)
      (fun hG => by rw [hSyn.2.2] at hG; cases hG)
      (fun Φ _ ρ _ hEnvSem w => by
        have hS := hEnvSem idx; rw [hLk] at hS
        rw [matchesG_var]
        have hAlp := matchesOpen_NT_empty_iff st Φ alpha (hSt.phEmpty alpha hSyn.1) hS
        simp only [OpenNTDef.MatchesDef, Option.isSome_none, Bool.false_eq_true,
          false_and, List.not_mem_nil, exists_false, List.mem_singleton, false_or]
        constructor
        · rintro ⟨_, rfl, w1, w2, rfl, hV, hSeq⟩
          change w2 = [] at hSeq; subst hSeq; simpa using (hAlp w1).mp hV
        · intro hw
          exact ⟨⟨_, alpha, .nil⟩, rfl, w, [], by simp, (hAlp w).mpr hw, rfl⟩)

-- 8. letIn
theorem norm_letIn_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α β : Type} {g : Grammar arr Tok Payload ctx α} {body : Grammar arr Tok Payload (α :: ctx) β}
    {tpG tpB : Tp Tok}
    (hTyG : HasType Γ g tpG)
    (s1 : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    {k1 : Nat} {ph1 nl1 : NTPred s1.st.ntSig}
    (h1 : NormPostData st ph nl Γ env g tpG s1 k1 ph1 nl1)
    (s2 : NormStep arr Tok Payload s1.st.ntSig (fun sig => Idx sig β))
    {k2 : Nat} {ph2 nl2 : NTPred s2.st.ntSig}
    (h2 : NormPostData s1.st ph1 nl1 (HList.cons (α := α) tpG Γ)
      (HList.cons (.envLet s1.val) (HList.map (EnvBind.rename s1.ren) env))
      body tpB s2 k2 ph2 nl2) :
    NormPost st ph nl Γ env (.letIn g body) tpB ⟨s2.st, Ren.comp s2.ren s1.ren, s2.val⟩ := by
  have ext := h1.toStateExt.comp h2.toStateExt
  refine ⟨k1 + k2, ph2, nl2,
    { hShift := ext.hShift, hSt' := ext.hSt',
      phPres := ext.phPres, nullPres := ext.nullPres, phFresh := ext.phFresh,
      ntNullPres := ext.ntNullPres, ntVarsEmptyPres := ext.ntVarsEmptyPres,
      valNotPh := h2.valNotPh, valNullBound := h2.valNullBound, valGuarded := h2.valGuarded,
      sem := fun Φ2 hV2 => by
        have hSem2 := h2.sem Φ2 hV2
        have hSem1 := h1.sem (Φ2.pullback s2.ren) (oracleValid_pullback h2.phPres hV2)
        refine ⟨ext.ntSemPres Φ2 hV2, fun ρ hSat hEnvSem w => ?_⟩
        have hEnvSem1 : EnvSemInv s1.st (Φ2.pullback s2.ren) (HList.cons (MatchesG ρ g) ρ)
            (HList.cons (.envLet s1.val) (HList.map (EnvBind.rename s1.ren) env)) := by
          intro γ idx
          cases idx with
          | here => exact fun w' => hSem1.2 ρ hSat hEnvSem w'
          | there idx' => exact envSemInv_lift hSem1.1 hEnvSem idx'
        rw [matchesG_letIn]
        exact hSem2.2 (HList.cons (MatchesG ρ g) ρ) ⟨hasType_sound hSat hTyG, hSat⟩ hEnvSem1 w }⟩

-- 9. label
theorem norm_label_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (lbl : String) {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok}
    (s1 : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    {k1 : Nat} {ph1 nl1 : NTPred s1.st.ntSig}
    (h1 : NormPostData st ph nl Γ env g tp s1 k1 ph1 nl1) :
    let d1 := HList.lookup s1.val s1.st.nts
    let s2 := DGNFNorm.freshNT s1.st { d1 with label := some lbl }
    NormPost st ph nl Γ env (.label lbl g) tp ⟨s2.st, Ren.comp s2.ren s1.ren, s2.val⟩ := by
  intro d1 s2
  refine h1.toStateExt.mkFreshNTPost { d1 with label := some lbl }
    (fun vp hM hN => h1.hSt'.ntPureNull s1.val vp hM hN)
    (fun vp hM => h1.hSt'.ntVarsArePh s1.val vp hM)
    h1.valNullBound.1 h1.valNullBound.2 h1.valGuarded
    (fun Φ1 hV1 ρ hSat hEnvSem w => by
      rw [matchesG_label, ← (h1.sem Φ1 hV1).2 ρ hSat hEnvSem w,
          matchesOpen_NT_notPh_iff hV1 s1.val h1.valNotPh w]
      rfl)

-- 10a. foldL (empty body)
theorem norm_foldL_empty_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {acc α : Type} (step : arr (acc × α) acc) (initVal : arr Unit acc)
    {body : Grammar arr Tok Payload ctx α} {tpB : Tp Tok}
    (hTyB : HasType Γ body tpB) (hEmp : Tp.isEmptyType tpB = true)
    (hSt : StateInv st ph nl) :
    NormPost st ph nl Γ env (.foldL step initVal body) (Tp.tStar tpB)
      (DGNFNorm.freshNT st ⟨none, [], [], some initVal⟩) :=
  mkFreshNTPost_leaf hSt ⟨none, [], [], some initVal⟩ rfl (fun _ => rfl) fun _ _ ρ hSat _ w => by
    rw [matchesG_foldL, starLang_iff_nil_or_cons]
    simp only [OpenNTDef.MatchesDef, Option.isSome_some, true_and, List.not_mem_nil,
      false_and, exists_false, or_false]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨w1, _, _, hB1, _⟩ =>
      False.elim (isEmptyType_no_match hSat hTyB hEmp w1 hB1)⟩

-- 10b. foldL (non-empty body)
theorem norm_foldL_nonempty_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {acc α : Type} (step : arr (acc × α) acc) (initVal : arr Unit acc)
    {body : Grammar arr Tok Payload ctx α} {tpB : Tp Tok}
    (hSep : Tp.separable tpB (Tp.tStar tpB) = true)
    (s1 : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    {k1 : Nat} {ph1 nl1 : NTPred s1.st.ntSig}
    (h1 : NormPostData st ph nl Γ env body tpB s1 k1 ph1 nl1) :
    let bd := HList.lookup s1.val s1.st.nts
    let pL := DGNFNorm.freshLoop s1.st ⟨bd.label, α, step, bd.terms, bd.vars⟩
    let stL : OpenState arr Tok Payload := ⟨s1.st.ntSig, acc :: s1.st.loopSig, pL.1, pL.2⟩
    let bd' := HList.lookup s1.val pL.1
    let lid : Idx (acc :: s1.st.loopSig) acc := .here
    let firstStep := Action.actComp step (Action.actPair (Action.actConst initVal) Action.actId)
    let wrapT := bd'.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.map firstStep (.loop lid .nil))⟩
    let wrapV := bd'.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map firstStep (.loop lid .nil))⟩
    let s2 := DGNFNorm.freshNT stL ⟨bd'.label, wrapT, wrapV, some initVal⟩
    NormPost st ph nl Γ env (.foldL step initVal body) (Tp.tStar tpB)
      ⟨s2.st, Ren.comp s2.ren s1.ren, s2.val⟩ := by
  intro bd pL stL bd' lid firstStep wrapT wrapV s2
  have hBdBound : NTNullBound s1.st nl1 s1.val false :=
    Tp.separable_not_left_nullable hSep ▸ h1.valNullBound
  let defLoop : OpenLoopDef s1.st.ntSig s1.st.loopSig arr Tok Payload acc :=
    ⟨bd.label, α, step, bd.terms, bd.vars⟩
  have extL := StateExt.freshLoop h1.hSt' defLoop
    (ntNullBound_false_vars hBdBound) (fun vp hM => h1.hSt'.ntVarsArePh s1.val vp hM)
  have hBd'Bound : NTNullBound stL nl1 s1.val false := extL.ntNullPres s1.val false hBdBound
  refine (h1.toStateExt.comp extL).mkFreshNTPost ⟨bd'.label, wrapT, wrapV, some initVal⟩
    (fun vp hM hN => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      cases (hBd'Bound.2 vp0 hM0 hN).1)
    (fun vp hM => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact extL.hSt'.ntVarsArePh s1.val vp0 hM0)
    (fun _ => rfl)
    (fun vp hM hN => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      cases (hBd'Bound.2 vp0 hM0 hN).1)
    (fun hG => by
      have hV : bd'.vars = [] := extL.ntVarsEmptyPres s1.val (h1.valGuarded hG)
      simp [wrapV, hV])
    (fun Φ1 hV1 ρ hSat hEnvSem w => by
      have hSem1 := h1.sem Φ1 hV1
      have hBodyIff := hSem1.2 ρ hSat hEnvSem
      have hLoopHere := freshLoop_of_nt_star_iff (st := s1.st) hV1 step s1.val h1.valNotPh hBdBound (MatchesG ρ body) hBodyIff
      dsimp only [wrapT, wrapV]
      rw [matchesDef_append_suffix stL Φ1 bd' (.map firstStep (.loop lid .nil)) (StarLang (MatchesG ρ body))
            (fun u => (matchesOpen_seq_map_loop_nil stL Φ1 firstStep lid u).trans (hLoopHere u))
            (ntNullBound_false_eps hBd'Bound),
          matchesG_foldL, starLang_iff_nil_or_cons]
      simp only [Option.isSome_some, true_and]
      exact or_congr Iff.rfl <| exists_congr fun w1 => exists_congr fun w2 =>
        and_congr Iff.rfl <| and_congr
          ((matchesOpen_NT_notPh_iff (st := stL) hV1 s1.val h1.valNotPh w1).symm.trans
            ((extL.ntSemPres Φ1 hV1 s1.val w1).trans (hBodyIff w1))) Iff.rfl)

-- 11a. foldL1 (empty seed)
theorem norm_foldL1_emptySeed_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {acc α : Type} (step : arr (acc × α) acc)
    {seed : Grammar arr Tok Payload ctx acc} {body : Grammar arr Tok Payload ctx α}
    {tpS tpB : Tp Tok}
    (hTyS : HasType Γ seed tpS) (hEmpS : Tp.isEmptyType tpS = true)
    (hSt : StateInv st ph nl) :
    NormPost st ph nl Γ env (.foldL1 step seed body) (Tp.tConcat tpS (Tp.tStar tpB))
      (DGNFNorm.freshNT st (OpenNTDef.empty (r := acc))) :=
  mkFreshNTPost_leaf hSt OpenNTDef.empty rfl (fun h => by cases h) fun _ _ ρ hSat _ w => by
    rw [matchesG_foldL1]
    simp only [OpenNTDef.MatchesDef, OpenNTDef.empty, Option.isSome_none,
      Bool.false_eq_true, false_and, List.not_mem_nil, exists_false, or_self, false_iff]
    rintro ⟨w1, _, _, hS, _⟩
    exact isEmptyType_no_match hSat hTyS hEmpS w1 hS

-- 11b. foldL1 (empty body)
theorem norm_foldL1_emptyBody_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {acc α : Type} (step : arr (acc × α) acc)
    {seed : Grammar arr Tok Payload ctx acc} {body : Grammar arr Tok Payload ctx α}
    {tpS tpB : Tp Tok}
    (hTyB : HasType Γ body tpB) (hEmpB : Tp.isEmptyType tpB = true)
    (s1 : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig acc))
    {k1 : Nat} {ph1 nl1 : NTPred s1.st.ntSig}
    (h1 : NormPostData st ph nl Γ env seed tpS s1 k1 ph1 nl1) :
    NormPost st ph nl Γ env (.foldL1 step seed body) (Tp.tConcat tpS (Tp.tStar tpB)) s1 :=
  ⟨k1, ph1, nl1,
    { hShift := h1.hShift, hSt' := h1.hSt',
      phPres := h1.phPres, nullPres := h1.nullPres, phFresh := h1.phFresh,
      ntNullPres := h1.ntNullPres, ntVarsEmptyPres := h1.ntVarsEmptyPres,
      valNotPh := h1.valNotPh,
      valNullBound := ntNullBound_mono_bool (fun h => by simp [Tp.tConcat, Tp.tStar, Tp.isEmptyType, h]) h1.valNullBound,
      valGuarded := fun hG => h1.valGuarded (by unfold Tp.tConcat at hG; split at hG <;> exact hG),
      sem := fun Φ' hV' =>
        ⟨(h1.sem Φ' hV').1, fun ρ hSat hEnvSem w => by
          rw [(h1.sem Φ' hV').2 ρ hSat hEnvSem w, matchesG_foldL1]
          constructor
          · intro hS; exact ⟨w, [], by simp, hS, starLang_iff_nil_or_cons.mpr (.inl rfl)⟩
          · rintro ⟨w1, w2, rfl, hS, hStar⟩
            rcases starLang_iff_nil_or_cons.mp hStar with rfl | ⟨u1, _, _, hB1, _⟩
            · simpa using hS
            · exact False.elim (isEmptyType_no_match hSat hTyB hEmpB u1 hB1)⟩ }⟩

-- 11c. foldL1 (non-empty seed and body)
theorem norm_foldL1_nonempty_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {acc α : Type} (step : arr (acc × α) acc)
    {seed : Grammar arr Tok Payload ctx acc} {body : Grammar arr Tok Payload ctx α}
    {tpS tpB : Tp Tok}
    (hSepB : Tp.separable tpB (Tp.tStar tpB) = true)
    (hSepS : Tp.separable tpS (Tp.tStar tpB) = true)
    (s1 : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig acc))
    {k1 : Nat} {ph1 nl1 : NTPred s1.st.ntSig}
    (h1 : NormPostData st ph nl Γ env seed tpS s1 k1 ph1 nl1)
    (s2 : NormStep arr Tok Payload s1.st.ntSig (fun sig => Idx sig α))
    {k2 : Nat} {ph2 nl2 : NTPred s2.st.ntSig}
    (h2 : NormPostData s1.st ph1 nl1 Γ (HList.map (EnvBind.rename s1.ren) env) body tpB s2 k2 ph2 nl2) :
    let seedId : Idx s2.st.ntSig acc := s2.ren s1.val
    let bodyId : Idx s2.st.ntSig α := s2.val
    let bd := HList.lookup bodyId s2.st.nts
    let pL := DGNFNorm.freshLoop s2.st ⟨bd.label, α, step, bd.terms, bd.vars⟩
    let stL : OpenState arr Tok Payload := ⟨s2.st.ntSig, acc :: s2.st.loopSig, pL.1, pL.2⟩
    let sd' := HList.lookup seedId pL.1
    let lid : Idx (acc :: s2.st.loopSig) acc := .here
    let wrapT := sd'.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.loop lid .nil)⟩
    let wrapV := sd'.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.loop lid .nil)⟩
    let s3 := DGNFNorm.freshNT stL ⟨sd'.label, wrapT, wrapV, none⟩
    NormPost st ph nl Γ env (.foldL1 step seed body) (Tp.tConcat tpS (Tp.tStar tpB))
      ⟨s3.st, Ren.comp s3.ren (Ren.comp s2.ren s1.ren), s3.val⟩ := by
  intro seedId bodyId bd pL stL sd' lid wrapT wrapV s3
  have hBdBound : NTNullBound s2.st nl2 bodyId false :=
    Tp.separable_not_left_nullable hSepB ▸ h2.valNullBound
  have hSdBound : NTNullBound s2.st nl2 seedId false :=
    Tp.separable_not_left_nullable hSepS ▸ h2.ntNullPres s1.val tpS.nullable h1.valNullBound
  let defLoop : OpenLoopDef s2.st.ntSig s2.st.loopSig arr Tok Payload acc :=
    ⟨bd.label, α, step, bd.terms, bd.vars⟩
  have extL := StateExt.freshLoop h2.hSt' defLoop
    (ntNullBound_false_vars hBdBound) (fun vp hM => h2.hSt'.ntVarsArePh bodyId vp hM)
  have hSd'Bound : NTNullBound stL nl2 seedId false := extL.ntNullPres seedId false hSdBound
  refine ((h1.toStateExt.comp h2.toStateExt).comp extL).mkFreshNTPost ⟨sd'.label, wrapT, wrapV, none⟩
    (fun vp hM hN => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      cases (hSd'Bound.2 vp0 hM0 hN).1)
    (fun vp hM => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact extL.hSt'.ntVarsArePh seedId vp0 hM0)
    (fun h => by cases h)
    (fun vp hM hN => by
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      cases (hSd'Bound.2 vp0 hM0 hN).1)
    (fun hG => by
      have hGS : tpS.guarded = true := by unfold Tp.tConcat at hG; split at hG <;> exact hG
      have hV : sd'.vars = [] := extL.ntVarsEmptyPres seedId (h2.ntVarsEmptyPres s1.val (h1.valGuarded hGS))
      simp [wrapV, hV])
    (fun Φ2 hV2 ρ hSat hEnvSem w => by
      have hSem2 := h2.sem Φ2 hV2
      have hSem1 := h1.sem (Φ2.pullback s2.ren) (oracleValid_pullback h2.phPres hV2)
      have hBodyIff := hSem2.2 ρ hSat (envSemInv_lift hSem1.1 hEnvSem)
      have hSeedNotPh : ph2.get seedId = false := (h2.phPres s1.val).trans h1.valNotPh
      have hLoopHere := freshLoop_of_nt_star_iff (st := s2.st) hV2 step bodyId h2.valNotPh hBdBound (MatchesG ρ body) hBodyIff
      dsimp only [wrapT, wrapV]
      rw [matchesDef_append_suffix stL Φ2 sd' (.loop lid .nil) (StarLang (MatchesG ρ body))
            (fun u => (matchesOpen_seq_loop_nil stL Φ2 lid u).trans (hLoopHere u))
            (ntNullBound_false_eps hSd'Bound),
          matchesG_foldL1]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, false_or]
      exact exists_congr fun w1 => exists_congr fun w2 => and_congr Iff.rfl <| and_congr
        ((matchesOpen_NT_notPh_iff (st := stL) hV2 seedId hSeedNotPh w1).symm.trans
          ((extL.ntSemPres Φ2 hV2 seedId w1).trans
            ((hSem2.1 s1.val w1).trans (hSem1.2 ρ hSat hEnvSem w1)))) Iff.rfl)

end NormCasesSection
end Lasp
