import Lasp.Proofs.DGNF.NormPost
import Lasp.Proofs.DGNF.Elim

/-!
# Lasp.Proofs.DGNF.NormCases

Standalone per-constructor soundness lemmas for all 11 non-`fixRec` constructors
of `DGNFNorm.norm` (`.eps`, `.tok`, `.bot`, `.map`, `.seq`, `.alt`, `.var`,
`.letIn`, `.label`, `.foldL`, `.foldL1`).

Each lemma accepts its recursive `NormStep` results as abstract parameters,
eliminating `NormStep` projection unfolding noise and allowing independent
elaboration.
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
      (DGNFNorm.freshNT st ⟨none, [], [], some v⟩) := by
  let defE : OpenNTDef st.ntSig st.loopSig arr Tok Payload α := ⟨none, [], [], some v⟩
  refine ⟨1, ph.weaken false, nl.weaken false,
    { hShift := shiftRen_weaken
      hSt' := freshNT_stateInv st ph nl hSt defE false false
        (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      phPres := fun _ => rfl
      nullPres := fun _ => rfl
      phFresh := fun nid hP => by cases nid with | here => cases hP | there old => exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB => freshNT_ntNullBound_pres st nl defE false nid b hB
      ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defE nid hE
      valNotPh := rfl
      valNullBound := ⟨fun _ => rfl, fun _ h => by cases h⟩
      valGuarded := fun _ => rfl
      sem := fun Φ' hV' =>
        ⟨fun nid w => freshNT_NT_iff_any st defE Φ' nid w,
         fun ρ _ _ w => (freshNT_here_iff st defE Φ' (hV' .here rfl) w).trans (by
           rw [matchesG_eps]; simp [defE, OpenNTDef.MatchesDef])⟩ }⟩

-- 2. tok
theorem norm_tok_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    (t : Tok) (hSt : StateInv st ph nl) :
    NormPost st ph nl Γ env (.tok t) (Tp.tTok t)
      (DGNFNorm.freshNT st ⟨none, [⟨t, .nil⟩], [], none⟩) := by
  let defT : OpenNTDef st.ntSig st.loopSig arr Tok Payload (Payload t) := ⟨none, [⟨t, .nil⟩], [], none⟩
  refine ⟨1, ph.weaken false, nl.weaken false,
    { hShift := shiftRen_weaken
      hSt' := freshNT_stateInv st ph nl hSt defT false false
        (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      phPres := fun _ => rfl
      nullPres := fun _ => rfl
      phFresh := fun nid hP => by cases nid with | here => cases hP | there old => exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB => freshNT_ntNullBound_pres st nl defT false nid b hB
      ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defT nid hE
      valNotPh := rfl
      valNullBound := ⟨fun h => by simp [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at h, fun _ h => by cases h⟩
      valGuarded := fun _ => rfl
      sem := fun Φ' hV' =>
        ⟨fun nid w => freshNT_NT_iff_any st defT Φ' nid w,
         fun ρ _ _ w => (freshNT_here_iff st defT Φ' (hV' .here rfl) w).trans (by
           rw [matchesG_tok]; simp [defT, OpenNTDef.MatchesDef, MatchesSeqN])⟩ }⟩

-- 3. bot
theorem norm_bot_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (hSt : StateInv st ph nl) :
    NormPost st ph nl Γ env (.bot : Grammar arr Tok Payload ctx α) Tp.tBot
      (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))) := by
  let defB : OpenNTDef st.ntSig st.loopSig arr Tok Payload α := OpenNTDef.empty
  refine ⟨1, ph.weaken false, nl.weaken false,
    { hShift := shiftRen_weaken
      hSt' := freshNT_stateInv st ph nl hSt defB false false
        (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      phPres := fun _ => rfl
      nullPres := fun _ => rfl
      phFresh := fun nid hP => by cases nid with | here => cases hP | there old => exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB => freshNT_ntNullBound_pres st nl defB false nid b hB
      ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defB nid hE
      valNotPh := rfl
      valNullBound := ⟨fun h => by simp [OpenNTDef.empty, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at h, fun _ h => by cases h⟩
      valGuarded := fun _ => rfl
      sem := fun Φ' hV' =>
        ⟨fun nid w => freshNT_NT_iff_any st defB Φ' nid w,
         fun ρ _ _ w => (freshNT_here_iff st defB Φ' (hV' .here rfl) w).trans (by
           rw [matchesG_bot]; simp [defB, OpenNTDef.MatchesDef, OpenNTDef.empty])⟩ }⟩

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
  let def2 : OpenNTDef s1.st.ntSig s1.st.loopSig arr Tok Payload β :=
    ⟨d1.label, mappedTerms, mappedVars, d1.eps.map (Action.actComp f)⟩
  have hDefPure : ∀ vp ∈ def2.vars, nl1.get vp.varId = true → vp.seq.extractPureMap.isSome = true := by
    intro vp hM hN
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    exact extractPureMap_append_map vp0.seq f (h1.hSt'.ntPureNull s1.val vp0 hM0 hN)
  refine ⟨k1 + 1, ph1.weaken false, nl1.weaken false,
    { hShift := shiftRen_comp h1.hShift shiftRen_weaken
      hSt' := freshNT_stateInv s1.st ph1 nl1 h1.hSt' def2 false false
        (fun h => by cases h) (fun h => by cases h) hDefPure
        (fun vp hM => by
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          exact h1.hSt'.ntVarsArePh s1.val vp0 hM0)
      phPres := fun nid => h1.phPres nid
      nullPres := fun nid => h1.nullPres nid
      phFresh := fun nid hP => by
        cases nid with
        | here => cases hP
        | there nid1 =>
          rcases h1.phFresh nid1 hP with ⟨old, rfl⟩
          exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB =>
        freshNT_ntNullBound_pres s1.st nl1 def2 false (s1.ren nid) b (h1.ntNullPres nid b hB)
      ntVarsEmptyPres := fun nid hE =>
        freshNT_ntVarsEmpty_pres s1.st def2 (s1.ren nid) (h1.ntVarsEmptyPres nid hE)
      valNotPh := rfl
      valNullBound := by
        refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
        · simp only [s2, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, Option.isSome_map] at hE
          exact h1.valNullBound.1 hE
        · simp only [s2, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
          rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
          rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
          have hB0 := h1.valNullBound.2 vp0 hM0 hN
          exact ⟨hB0.1, (extractPureMap_rename Ren.weaken Ren.id _).trans (extractPureMap_append_map vp0.seq f hB0.2)⟩
      valGuarded := fun hG => by
        simp [s2, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, mappedVars, d1, h1.valGuarded hG]
      sem := fun Φ' hV' => by
        let Φ1 : Oracle Tok s1.st.ntSig := Φ'.pullback Ren.weaken
        have hV1 : OracleValid ph1 Φ1 := fun nid hF => hV' (.there nid) hF
        have hSem1 := h1.sem Φ1 hV1
        refine ⟨fun nid w => (freshNT_NT_iff_any s1.st def2 Φ' (s1.ren nid) w).trans (hSem1.1 nid w),
                fun ρ hSat hEnvSem w => (freshNT_here_iff s1.st def2 Φ' (hV' .here rfl) w).trans ?_⟩
        rw [matchesG_map, ← hSem1.2 ρ hSat hEnvSem w]
        rw [matchesOpen_NT_iff s1.st Φ1 s1.val w]
        have hNoO : ¬ (∃ L, Φ1.get s1.val = some L ∧ L w) := by
          rintro ⟨L, hO, _⟩; rw [hV1 s1.val h1.valNotPh] at hO; cases hO
        simp only [hNoO, false_or, OpenNTDef.MatchesDef, def2, mappedTerms, mappedVars, Option.isSome_map]
        refine or_congr Iff.rfl (or_congr ?_ ?_)
        · constructor
          · rintro ⟨_, hM, w1, rfl, hS⟩
            rcases List.mem_map.mp hM with ⟨tp0, hT0, rfl⟩
            rcases (matchesOpen_seq_append s1.st Φ1 tp0.seq (.map f .nil) w1).mp hS with ⟨u1, u2, rfl, hU1, hU2⟩
            rw [matchesOpen_seq_map_nil] at hU2; subst hU2
            exact ⟨tp0, hT0, u1, by simp, hU1⟩
          · rintro ⟨tp0, hT0, w1, rfl, hS⟩
            refine ⟨⟨tp0.tok, NTSeq.append tp0.seq (.map f .nil)⟩,
              List.mem_map.mpr ⟨tp0, hT0, rfl⟩, w1, rfl,
              (matchesOpen_seq_append s1.st Φ1 tp0.seq (.map f .nil) w1).mpr ⟨w1, [], by simp, hS, rfl⟩⟩
        · constructor
          · rintro ⟨_, hM, w1, w2, rfl, hV, hS⟩
            rcases List.mem_map.mp hM with ⟨vp0, hV0, rfl⟩
            rcases (matchesOpen_seq_append s1.st Φ1 vp0.seq (.map f .nil) w2).mp hS with ⟨u1, u2, rfl, hU1, hU2⟩
            rw [matchesOpen_seq_map_nil] at hU2; subst hU2
            exact ⟨vp0, hV0, w1, u1, by simp, hV, hU1⟩
          · rintro ⟨vp0, hV0, w1, w2, rfl, hV, hS⟩
            refine ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq (.map f .nil)⟩,
              List.mem_map.mpr ⟨vp0, hV0, rfl⟩, w1, w2, rfl, hV,
              (matchesOpen_seq_append s1.st Φ1 vp0.seq (.map f .nil) w2).mpr ⟨w2, [], by simp, hS, rfl⟩⟩ }⟩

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
      (DGNFNorm.freshNT st (OpenNTDef.empty (r := α × β))) := by
  let defB : OpenNTDef st.ntSig st.loopSig arr Tok Payload (α × β) := OpenNTDef.empty
  refine ⟨1, ph.weaken false, nl.weaken false,
    { hShift := shiftRen_weaken
      hSt' := freshNT_stateInv st ph nl hSt defB false false
        (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      phPres := fun _ => rfl
      nullPres := fun _ => rfl
      phFresh := fun nid hP => by cases nid with | here => cases hP | there old => exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB => freshNT_ntNullBound_pres st nl defB false nid b hB
      ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defB nid hE
      valNotPh := rfl
      valNullBound := ⟨fun h => by simp [OpenNTDef.empty, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at h, fun _ h => by cases h⟩
      valGuarded := fun _ => rfl
      sem := fun Φ' hV' =>
        ⟨fun nid w => freshNT_NT_iff_any st defB Φ' nid w,
         fun ρ hSat _ w => (freshNT_here_iff st defB Φ' (hV' .here rfl) w).trans (by
           rw [matchesG_seq]
           simp only [defB, OpenNTDef.MatchesDef, OpenNTDef.empty, Option.isSome_none,
             Bool.false_eq_true, false_and, List.not_mem_nil, exists_false, or_self, false_iff]
           rintro ⟨w1, w2, _, hM1, hM2⟩
           rcases Bool.or_eq_true_iff.mp hEmp with hE1 | hE2
           · exact isEmptyType_no_match hSat hTy1 hE1 w1 hM1
           · exact isEmptyType_no_match hSat hTy2 hE2 w2 hM2)⟩ }⟩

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
  have hN1Bound : NTNullBound s2.st nl2 n1 false := by
    have hB := h2.ntNullPres s1.val tp1.nullable h1.valNullBound
    rw [hNull1] at hB; exact hB
  let def3 : OpenNTDef s2.st.ntSig s2.st.loopSig arr Tok Payload (α × β) :=
    ⟨d1.label, seqTerms, seqVars, none⟩
  have hDefPure : ∀ vp ∈ def3.vars, nl2.get vp.varId = true → vp.seq.extractPureMap.isSome = true := by
    intro vp hM hN
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    have hF := (hN1Bound.2 vp0 hM0 hN).1
    cases hF
  refine ⟨(k1 + k2) + 1, ph2.weaken false, nl2.weaken false,
    { hShift := shiftRen_comp (shiftRen_comp h1.hShift h2.hShift) shiftRen_weaken
      hSt' := freshNT_stateInv s2.st ph2 nl2 h2.hSt' def3 false false
        (fun h => by cases h) (fun h => by cases h) hDefPure
        (fun vp hM => by
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          exact h2.hSt'.ntVarsArePh n1 vp0 hM0)
      phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
      nullPres := fun nid => (h2.nullPres (s1.ren nid)).trans (h1.nullPres nid)
      phFresh := fun nid hP => by
        cases nid with
        | here => cases hP
        | there nid2 =>
          rcases h2.phFresh nid2 hP with ⟨old1, rfl⟩
          have hP1 : ph1.get old1 = true := (h2.phPres old1).symm.trans hP
          rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
          exact ⟨old0, rfl⟩
      ntNullPres := fun nid b hB =>
        freshNT_ntNullBound_pres s2.st nl2 def3 false (s2.ren (s1.ren nid)) b
          (h2.ntNullPres (s1.ren nid) b (h1.ntNullPres nid b hB))
      ntVarsEmptyPres := fun nid hE =>
        freshNT_ntVarsEmpty_pres s2.st def3 (s2.ren (s1.ren nid))
          (h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE))
      valNotPh := rfl
      valNullBound := by
        refine ⟨fun hE => by simp [s3, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hE,
                fun vp hM hN => ?_⟩
        simp only [s3, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
        rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
        rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
        have hF := (hN1Bound.2 vp0 hM0 hN).1
        cases hF
      valGuarded := fun hG => by
        have hG1 : tp1.guarded = true := by unfold Tp.tConcat at hG; split at hG <;> exact hG
        have hD1 : d1.vars = [] := h2.ntVarsEmptyPres s1.val (h1.valGuarded hG1)
        simp [s3, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, seqVars, hD1]
      sem := fun Φ' hV' => by
        let Φ2 : Oracle Tok s2.st.ntSig := Φ'.pullback Ren.weaken
        have hV2 : OracleValid ph2 Φ2 := fun nid hF => hV' (.there nid) hF
        have hSem2 := h2.sem Φ2 hV2
        let Φ1 : Oracle Tok s1.st.ntSig := Φ2.pullback s2.ren
        have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
        have hSem1 := h1.sem Φ1 hV1
        refine ⟨fun nid w =>
                  (freshNT_NT_iff_any s2.st def3 Φ' (s2.ren (s1.ren nid)) w).trans
                    ((hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w)),
                fun ρ hSat hEnvSem w => (freshNT_here_iff s2.st def3 Φ' (hV' .here rfl) w).trans ?_⟩
        have hEnvSem1 : EnvSemInv s1.st Φ1 ρ (HList.map (EnvBind.rename s1.ren) env) :=
          envSemInv_lift hSem1.1 hEnvSem
        have hN1Iff : ∀ w1, MatchesOpen_NT s2.st Φ2 n1 w1 ↔ MatchesG ρ g1 w1 :=
          fun w1 => (hSem2.1 s1.val w1).trans (hSem1.2 ρ hSat hEnvSem w1)
        have hN2Iff : ∀ w2, MatchesOpen_NT s2.st Φ2 n2 w2 ↔ MatchesG ρ g2 w2 :=
          fun w2 => hSem2.2 ρ hSat hEnvSem1 w2
        have hN1NotPh : ph2.get n1 = false := (h2.phPres s1.val).trans h1.valNotPh
        have hNoEps : d1.eps.isSome = false := by
          cases hE : d1.eps.isSome with
          | false => rfl
          | true => have hF := hN1Bound.1 hE; cases hF
        have hN1NoO : ∀ w1, ¬ (∃ L, Φ2.get n1 = some L ∧ L w1) := by
          intro w1 ⟨L, hO, _⟩; rw [hV2 n1 hN1NotPh] at hO; cases hO
        rw [matchesG_seq]
        simp only [OpenNTDef.MatchesDef, def3, seqTerms, seqVars, Option.isSome_none,
          Bool.false_eq_true, false_and, false_or]
        constructor
        · rintro (⟨_, hM, u, rfl, hS⟩ | ⟨_, hM, u1, u2, rfl, hV, hS⟩)
          · rcases List.mem_map.mp hM with ⟨tp0, hT0, rfl⟩
            rcases (matchesOpen_seq_append s2.st Φ2 tp0.seq (.cons n2 .nil) u).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
            rw [matchesOpen_seq_cons_nil] at hX2
            refine ⟨tp0.tok :: x1, x2, rfl, (hN1Iff _).mp ?_, (hN2Iff _).mp hX2⟩
            exact (matchesOpen_NT_iff s2.st Φ2 n1 _).mpr (.inr (.inr (.inl ⟨tp0, hT0, x1, rfl, hX1⟩)))
          · rcases List.mem_map.mp hM with ⟨vp0, hV0, rfl⟩
            rcases (matchesOpen_seq_append s2.st Φ2 vp0.seq (.cons n2 .nil) u2).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
            rw [matchesOpen_seq_cons_nil] at hX2
            refine ⟨u1 ++ x1, x2, by simp [List.append_assoc], (hN1Iff _).mp ?_, (hN2Iff _).mp hX2⟩
            exact (matchesOpen_NT_iff s2.st Φ2 n1 _).mpr (.inr (.inr (.inr ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩)))
        · rintro ⟨w1, w2, rfl, hG1, hG2⟩
          have hM1 := (matchesOpen_NT_iff s2.st Φ2 n1 w1).mp ((hN1Iff w1).mpr hG1)
          have hM2 := (hN2Iff w2).mpr hG2
          rcases hM1 with hO | hD
          · exact False.elim (hN1NoO w1 hO)
          · rcases hD with ⟨hE, _⟩ | ⟨tp0, hT0, x1, rfl, hX1⟩ | ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩
            · rw [hNoEps] at hE; cases hE
            · exact .inl ⟨⟨tp0.tok, NTSeq.append tp0.seq (.cons n2 .nil)⟩,
                List.mem_map.mpr ⟨tp0, hT0, rfl⟩, x1 ++ w2, rfl,
                (matchesOpen_seq_append s2.st Φ2 tp0.seq (.cons n2 .nil) (x1 ++ w2)).mpr
                  ⟨x1, w2, rfl, hX1, (matchesOpen_seq_cons_nil s2.st Φ2 n2 w2).mpr hM2⟩⟩
            · exact .inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq (.cons n2 .nil)⟩,
                List.mem_map.mpr ⟨vp0, hV0, rfl⟩, u1, x1 ++ w2, by simp [List.append_assoc], hV,
                (matchesOpen_seq_append s2.st Φ2 vp0.seq (.cons n2 .nil) (x1 ++ w2)).mpr
                  ⟨x1, w2, rfl, hX1, (matchesOpen_seq_cons_nil s2.st Φ2 n2 w2).mpr hM2⟩⟩ }⟩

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
  let def3 : OpenNTDef s2.st.ntSig s2.st.loopSig arr Tok Payload α :=
    ⟨none, d1.terms ++ d2.terms, d1.vars ++ d2.vars, d1.eps.orElse (fun _ => d2.eps)⟩
  have hN1Bound : NTNullBound s2.st nl2 n1 tp1.nullable :=
    h2.ntNullPres s1.val tp1.nullable h1.valNullBound
  have hDefPure : ∀ vp ∈ def3.vars, nl2.get vp.varId = true → vp.seq.extractPureMap.isSome = true := by
    intro vp hM hN
    rcases List.mem_append.mp hM with hM1 | hM2
    · exact h2.hSt'.ntPureNull n1 vp hM1 hN
    · exact h2.hSt'.ntPureNull n2 vp hM2 hN
  refine ⟨(k1 + k2) + 1, ph2.weaken false, nl2.weaken false,
    { hShift := shiftRen_comp (shiftRen_comp h1.hShift h2.hShift) shiftRen_weaken
      hSt' := freshNT_stateInv s2.st ph2 nl2 h2.hSt' def3 false false
        (fun h => by cases h) (fun h => by cases h) hDefPure
        (fun vp hM => by
          rcases List.mem_append.mp hM with hM1 | hM2
          · exact h2.hSt'.ntVarsArePh n1 vp hM1
          · exact h2.hSt'.ntVarsArePh n2 vp hM2)
      phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
      nullPres := fun nid => (h2.nullPres (s1.ren nid)).trans (h1.nullPres nid)
      phFresh := fun nid hP => by
        cases nid with
        | here => cases hP
        | there nid2 =>
          rcases h2.phFresh nid2 hP with ⟨old1, rfl⟩
          have hP1 : ph1.get old1 = true := (h2.phPres old1).symm.trans hP
          rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
          exact ⟨old0, rfl⟩
      ntNullPres := fun nid b hB =>
        freshNT_ntNullBound_pres s2.st nl2 def3 false (s2.ren (s1.ren nid)) b
          (h2.ntNullPres (s1.ren nid) b (h1.ntNullPres nid b hB))
      ntVarsEmptyPres := fun nid hE =>
        freshNT_ntVarsEmpty_pres s2.st def3 (s2.ren (s1.ren nid))
          (h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE))
      valNotPh := rfl
      valNullBound := by
        refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
        · simp only [s3, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hE
          rcases (option_orElse_isSome _ _).mp hE with hE1 | hE2
          · simp [Tp.tDisj, hN1Bound.1 hE1]
          · simp [Tp.tDisj, h2.valNullBound.1 hE2]
        · simp only [s3, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          rcases List.mem_append.mp hM0 with hM1 | hM2
          · have hB := hN1Bound.2 vp0 hM1 hN
            exact ⟨by simp [Tp.tDisj, hB.1], (extractPureMap_rename Ren.weaken Ren.id _).trans hB.2⟩
          · have hB := h2.valNullBound.2 vp0 hM2 hN
            exact ⟨by simp [Tp.tDisj, hB.1], (extractPureMap_rename Ren.weaken Ren.id _).trans hB.2⟩
      valGuarded := fun hG => by
        simp only [Tp.tDisj, Bool.and_eq_true] at hG
        have hD1 : d1.vars = [] := h2.ntVarsEmptyPres s1.val (h1.valGuarded hG.1)
        have hD2 : d2.vars = [] := h2.valGuarded hG.2
        simp [s3, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, hD1, hD2]
      sem := fun Φ' hV' => by
        let Φ2 : Oracle Tok s2.st.ntSig := Φ'.pullback Ren.weaken
        have hV2 : OracleValid ph2 Φ2 := fun nid hF => hV' (.there nid) hF
        have hSem2 := h2.sem Φ2 hV2
        let Φ1 : Oracle Tok s1.st.ntSig := Φ2.pullback s2.ren
        have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
        have hSem1 := h1.sem Φ1 hV1
        refine ⟨fun nid w =>
                  (freshNT_NT_iff_any s2.st def3 Φ' (s2.ren (s1.ren nid)) w).trans
                    ((hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w)),
                fun ρ hSat hEnvSem w => (freshNT_here_iff s2.st def3 Φ' (hV' .here rfl) w).trans ?_⟩
        have hEnvSem1 : EnvSemInv s1.st Φ1 ρ (HList.map (EnvBind.rename s1.ren) env) :=
          envSemInv_lift hSem1.1 hEnvSem
        have hN1Iff : MatchesOpen_NT s2.st Φ2 n1 w ↔ MatchesG ρ g1 w :=
          (hSem2.1 s1.val w).trans (hSem1.2 ρ hSat hEnvSem w)
        have hN2Iff : MatchesOpen_NT s2.st Φ2 n2 w ↔ MatchesG ρ g2 w :=
          hSem2.2 ρ hSat hEnvSem1 w
        have hN1NotPh : ph2.get n1 = false := (h2.phPres s1.val).trans h1.valNotPh
        have hNoO1 : ¬ (∃ L, Φ2.get n1 = some L ∧ L w) := by
          rintro ⟨L, hO, _⟩; rw [hV2 n1 hN1NotPh] at hO; cases hO
        have hNoO2 : ¬ (∃ L, Φ2.get n2 = some L ∧ L w) := by
          rintro ⟨L, hO, _⟩; rw [hV2 n2 h2.valNotPh] at hO; cases hO
        rw [matchesG_alt, ← hN1Iff, ← hN2Iff,
            matchesOpen_NT_iff s2.st Φ2 n1 w, matchesOpen_NT_iff s2.st Φ2 n2 w]
        simp only [hNoO1, hNoO2, false_or, OpenNTDef.MatchesDef, def3,
          option_orElse_isSome, List.mem_append]
        constructor
        · rintro (⟨hE1 | hE2, rfl⟩ | ⟨tp, hT1 | hT2, w1, rfl, hS⟩ | ⟨vp, hV1 | hV2, w1, w2, rfl, hV, hS⟩)
          · exact .inl (.inl ⟨hE1, rfl⟩)
          · exact .inr (.inl ⟨hE2, rfl⟩)
          · exact .inl (.inr (.inl ⟨tp, hT1, w1, rfl, hS⟩))
          · exact .inr (.inr (.inl ⟨tp, hT2, w1, rfl, hS⟩))
          · exact .inl (.inr (.inr ⟨vp, hV1, w1, w2, rfl, hV, hS⟩))
          · exact .inr (.inr (.inr ⟨vp, hV2, w1, w2, rfl, hV, hS⟩))
        · rintro ((⟨hE, rfl⟩ | ⟨tp, hT, w1, rfl, hS⟩ | ⟨vp, hV, w1, w2, rfl, hM, hS⟩) |
                  (⟨hE, rfl⟩ | ⟨tp, hT, w1, rfl, hS⟩ | ⟨vp, hV, w1, w2, rfl, hM, hS⟩))
          · exact .inl ⟨.inl hE, rfl⟩
          · exact .inr (.inl ⟨tp, .inl hT, w1, rfl, hS⟩)
          · exact .inr (.inr ⟨vp, .inl hV, w1, w2, rfl, hM, hS⟩)
          · exact .inl ⟨.inr hE, rfl⟩
          · exact .inr (.inl ⟨tp, .inr hT, w1, rfl, hS⟩)
          · exact .inr (.inr ⟨vp, .inr hV, w1, w2, rfl, hM, hS⟩) }⟩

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
      { hShift := shiftRen_id
        hSt' := hSt
        phPres := fun _ => rfl
        nullPres := fun _ => rfl
        phFresh := fun nid _ => ⟨nid, rfl⟩
        ntNullPres := fun _ _ hB => hB
        ntVarsEmptyPres := fun _ hE => hE
        valNotPh := hSyn.1
        valNullBound := hSyn.2.1
        valGuarded := hSyn.2.2
        sem := fun Φ _ =>
          ⟨fun _ _ => Iff.rfl,
           fun ρ _ hEnvSem w => by
             have hS := hEnvSem idx
             rw [hLk] at hS
             rw [matchesG_var]
             exact hS w⟩ }⟩
  | envFix alpha =>
    rw [hLk] at hSyn
    let defV : OpenNTDef st.ntSig st.loopSig arr Tok Payload α := ⟨none, [], [⟨_, alpha, .nil⟩], none⟩
    refine ⟨1, ph.weaken false, nl.weaken false,
      { hShift := shiftRen_weaken
        hSt' := freshNT_stateInv st ph nl hSt defV false false
          (fun h => by cases h) (fun h => by cases h)
          (fun vp hM _ => by
            simp only [defV, List.mem_singleton] at hM; subst hM; rfl)
          (fun vp hM => by
            simp only [defV, List.mem_singleton] at hM; subst hM; exact hSyn.1)
        phPres := fun _ => rfl
        nullPres := fun _ => rfl
        phFresh := fun nid hP => by cases nid with | here => cases hP | there old => exact ⟨old, rfl⟩
        ntNullPres := fun nid b hB => freshNT_ntNullBound_pres st nl defV false nid b hB
        ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defV nid hE
        valNotPh := rfl
        valNullBound := by
          refine ⟨fun h => by simp [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at h, fun vp hM hN => ?_⟩
          simp only [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          simp only [List.mem_singleton] at hM0
          subst hM0
          exact ⟨hSyn.2.1.symm.trans hN, rfl⟩
        valGuarded := fun hG => by rw [hSyn.2.2] at hG; cases hG
        sem := fun Φ' hV' => by
          let Φ : Oracle Tok st.ntSig := Φ'.pullback Ren.weaken
          refine ⟨fun nid w => freshNT_NT_iff_any st defV Φ' nid w,
                  fun ρ _ hEnvSem w => (freshNT_here_iff st defV Φ' (hV' .here rfl) w).trans ?_⟩
          have hS := hEnvSem idx
          rw [hLk] at hS
          rw [matchesG_var]
          simp only [defV, OpenNTDef.MatchesDef, Option.isSome_none, Bool.false_eq_true,
            false_and, List.not_mem_nil, exists_false, List.mem_singleton, false_or]
          have hAlp := matchesOpen_NT_empty_iff st Φ alpha (hSt.phEmpty alpha hSyn.1) hS
          constructor
          · rintro ⟨vp, rfl, w1, w2, rfl, hV, hSeq⟩
            change w2 = [] at hSeq; subst hSeq
            simpa using (hAlp w1).mp hV
          · intro hw
            exact ⟨⟨_, alpha, .nil⟩, rfl, w, [], by simp, (hAlp w).mpr hw, rfl⟩ }⟩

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
  refine ⟨k1 + k2, ph2, nl2,
    { hShift := shiftRen_comp h1.hShift h2.hShift
      hSt' := h2.hSt'
      phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
      nullPres := fun nid => (h2.nullPres (s1.ren nid)).trans (h1.nullPres nid)
      phFresh := fun nid hP => by
        rcases h2.phFresh nid hP with ⟨old1, rfl⟩
        have hP1 : ph1.get old1 = true := (h2.phPres old1).symm.trans hP
        rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
        exact ⟨old0, rfl⟩
      ntNullPres := fun nid b hB => h2.ntNullPres (s1.ren nid) b (h1.ntNullPres nid b hB)
      ntVarsEmptyPres := fun nid hE => h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE)
      valNotPh := h2.valNotPh
      valNullBound := h2.valNullBound
      valGuarded := h2.valGuarded
      sem := fun Φ2 hV2 => by
        have hSem2 := h2.sem Φ2 hV2
        let Φ1 : Oracle Tok s1.st.ntSig := Φ2.pullback s2.ren
        have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
        have hSem1 := h1.sem Φ1 hV1
        refine ⟨fun nid w => (hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w),
                fun ρ hSat hEnvSem w => ?_⟩
        let ρ1 : LangEnv Tok (α :: ctx) := HList.cons (MatchesG ρ g) ρ
        have hSat1 : EnvSatisfies ρ1 (HList.cons (α := α) tpG Γ) := by
          unfold EnvSatisfies
          exact ⟨hasType_sound hSat hTyG, hSat⟩
        have hEnvSem1 : EnvSemInv s1.st Φ1 ρ1
            (HList.cons (.envLet s1.val) (HList.map (EnvBind.rename s1.ren) env)) := by
          intro γ idx
          cases idx with
          | here => exact fun w' => hSem1.2 ρ hSat hEnvSem w'
          | there idx' => exact envSemInv_lift hSem1.1 hEnvSem idx'
        rw [matchesG_letIn]
        exact hSem2.2 ρ1 hSat1 hEnvSem1 w }⟩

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
  let def2 : OpenNTDef s1.st.ntSig s1.st.loopSig arr Tok Payload α := { d1 with label := some lbl }
  refine ⟨k1 + 1, ph1.weaken false, nl1.weaken false,
    { hShift := shiftRen_comp h1.hShift shiftRen_weaken
      hSt' := freshNT_stateInv s1.st ph1 nl1 h1.hSt' def2 false false
        (fun h => by cases h) (fun h => by cases h) (fun vp hM hN => h1.hSt'.ntPureNull s1.val vp hM hN)
        (fun vp hM => h1.hSt'.ntVarsArePh s1.val vp hM)
      phPres := fun nid => h1.phPres nid
      nullPres := fun nid => h1.nullPres nid
      phFresh := fun nid hP => by
        cases nid with
        | here => cases hP
        | there nid1 =>
          rcases h1.phFresh nid1 hP with ⟨old, rfl⟩
          exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB =>
        freshNT_ntNullBound_pres s1.st nl1 def2 false (s1.ren nid) b (h1.ntNullPres nid b hB)
      ntVarsEmptyPres := fun nid hE =>
        freshNT_ntVarsEmpty_pres s1.st def2 (s1.ren nid) (h1.ntVarsEmptyPres nid hE)
      valNotPh := rfl
      valNullBound := by
        refine ⟨fun hE => h1.valNullBound.1 hE, fun vp hM hN => ?_⟩
        simp only [s2, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
        rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
        have hB := h1.valNullBound.2 vp0 hM0 hN
        exact ⟨hB.1, (extractPureMap_rename Ren.weaken Ren.id _).trans hB.2⟩
      valGuarded := fun hG => by
        simp [s2, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, d1, h1.valGuarded hG]
      sem := fun Φ' hV' => by
        let Φ1 : Oracle Tok s1.st.ntSig := Φ'.pullback Ren.weaken
        have hV1 : OracleValid ph1 Φ1 := fun nid hF => hV' (.there nid) hF
        have hSem1 := h1.sem Φ1 hV1
        refine ⟨fun nid w => (freshNT_NT_iff_any s1.st def2 Φ' (s1.ren nid) w).trans (hSem1.1 nid w),
                fun ρ hSat hEnvSem w => (freshNT_here_iff s1.st def2 Φ' (hV' .here rfl) w).trans ?_⟩
        rw [matchesG_label, ← hSem1.2 ρ hSat hEnvSem w]
        rw [matchesOpen_NT_iff s1.st Φ1 s1.val w]
        have hNoO : ¬ (∃ L, Φ1.get s1.val = some L ∧ L w) := by
          rintro ⟨L, hO, _⟩; rw [hV1 s1.val h1.valNotPh] at hO; cases hO
        simp only [hNoO, false_or]
        rfl }⟩

-- 10a. foldL (empty body)
theorem norm_foldL_empty_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {acc α : Type} (step : arr (acc × α) acc) (initVal : arr Unit acc)
    {body : Grammar arr Tok Payload ctx α} {tpB : Tp Tok}
    (hTyB : HasType Γ body tpB) (hEmp : Tp.isEmptyType tpB = true)
    (hSt : StateInv st ph nl) :
    NormPost st ph nl Γ env (.foldL step initVal body) (Tp.tStar tpB)
      (DGNFNorm.freshNT st ⟨none, [], [], some initVal⟩) := by
  let defE : OpenNTDef st.ntSig st.loopSig arr Tok Payload acc := ⟨none, [], [], some initVal⟩
  refine ⟨1, ph.weaken false, nl.weaken false,
    { hShift := shiftRen_weaken
      hSt' := freshNT_stateInv st ph nl hSt defE false false
        (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      phPres := fun _ => rfl
      nullPres := fun _ => rfl
      phFresh := fun nid hP => by cases nid with | here => cases hP | there old => exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB => freshNT_ntNullBound_pres st nl defE false nid b hB
      ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defE nid hE
      valNotPh := rfl
      valNullBound := ⟨fun _ => rfl, fun _ h => by cases h⟩
      valGuarded := fun _ => rfl
      sem := fun Φ' hV' =>
        ⟨fun nid w => freshNT_NT_iff_any st defE Φ' nid w,
         fun ρ hSat _ w => (freshNT_here_iff st defE Φ' (hV' .here rfl) w).trans (by
           rw [matchesG_foldL]
           simp only [defE, OpenNTDef.MatchesDef, Option.isSome_some, true_and]
           rw [starLang_iff_nil_or_cons]
           constructor
           · rintro (rfl | ⟨_, hM, _⟩ | ⟨_, hM, _⟩)
             · exact .inl rfl
             · cases hM
             · cases hM
           · rintro (rfl | ⟨w1, _, _, hB1, _⟩)
             · exact .inl rfl
             · exact False.elim (isEmptyType_no_match hSat hTyB hEmp w1 hB1))⟩ }⟩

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
  have hNullB : tpB.nullable = false := Tp.separable_not_left_nullable hSep
  have hBdBound : NTNullBound s1.st nl1 s1.val false := by
    have hB := h1.valNullBound; rw [hNullB] at hB; exact hB
  let defLoop : OpenLoopDef s1.st.ntSig s1.st.loopSig arr Tok Payload acc :=
    ⟨bd.label, α, step, bd.terms, bd.vars⟩
  have hDefLoopNoNull : ∀ vp ∈ defLoop.vars, nl1.get vp.varId = false := by
    intro vp hM
    cases hN : nl1.get vp.varId with
    | false => rfl
    | true => exact False.elim (by have hF := (hBdBound.2 vp hM hN).1; cases hF)
  have hStL : StateInv stL ph1 nl1 :=
    freshLoop_stateInv s1.st ph1 nl1 h1.hSt' defLoop hDefLoopNoNull
      (fun vp hM => h1.hSt'.ntVarsArePh s1.val vp hM)
  have hBd'Bound : NTNullBound stL nl1 s1.val false :=
    freshLoop_ntNullBound_pres s1.st nl1 defLoop s1.val false hBdBound
  let def2 : OpenNTDef stL.ntSig stL.loopSig arr Tok Payload acc :=
    ⟨bd'.label, wrapT, wrapV, some initVal⟩
  have hDef2Pure : ∀ vp ∈ def2.vars, nl1.get vp.varId = true → vp.seq.extractPureMap.isSome = true := by
    intro vp hM hN
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    have hF := (hBd'Bound.2 vp0 hM0 hN).1; cases hF
  refine ⟨k1 + 1, ph1.weaken false, nl1.weaken false,
    { hShift := shiftRen_comp h1.hShift shiftRen_weaken
      hSt' := freshNT_stateInv stL ph1 nl1 hStL def2 false false
        (fun h => by cases h) (fun h => by cases h) hDef2Pure
        (fun vp hM => by
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          exact hStL.ntVarsArePh s1.val vp0 hM0)
      phPres := fun nid => h1.phPres nid
      nullPres := fun nid => h1.nullPres nid
      phFresh := fun nid hP => by
        cases nid with
        | here => cases hP
        | there nid1 =>
          rcases h1.phFresh nid1 hP with ⟨old, rfl⟩
          exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB =>
        freshNT_ntNullBound_pres stL nl1 def2 false (s1.ren nid) b
          (freshLoop_ntNullBound_pres s1.st nl1 defLoop (s1.ren nid) b (h1.ntNullPres nid b hB))
      ntVarsEmptyPres := fun nid hE =>
        freshNT_ntVarsEmpty_pres stL def2 (s1.ren nid)
          (freshLoop_ntVarsEmpty_pres s1.st defLoop (s1.ren nid) (h1.ntVarsEmptyPres nid hE))
      valNotPh := rfl
      valNullBound := by
        refine ⟨fun _ => rfl, fun vp hM hN => ?_⟩
        simp only [s2, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
        rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
        rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
        have hF := (hBd'Bound.2 vp0 hM0 hN).1; cases hF
      valGuarded := fun hG => by
        have hBd' : bd'.vars = [] := freshLoop_ntVarsEmpty_pres s1.st defLoop s1.val (h1.valGuarded hG)
        simp [s2, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, wrapV, hBd']
      sem := fun Φ' hV' => by
        let Φ1 : Oracle Tok s1.st.ntSig := Φ'.pullback Ren.weaken
        have hV1 : OracleValid ph1 Φ1 := fun nid hF => hV' (.there nid) hF
        have hSem1 := h1.sem Φ1 hV1
        refine ⟨fun nid w =>
                  (freshNT_NT_iff_any stL def2 Φ' (s1.ren nid) w).trans
                    ((freshLoop_NT_iff s1.st Φ1 defLoop (s1.ren nid) w).trans (hSem1.1 nid w)),
                fun ρ hSat hEnvSem w => (freshNT_here_iff stL def2 Φ' (hV' .here rfl) w).trans ?_⟩
        have hNoEps : bd.eps.isSome = false := by
          cases hE : bd.eps.isSome with | false => rfl | true => exact False.elim (by have hF := hBdBound.1 hE; cases hF)
        have hNoO : ∀ u, ¬ (∃ L, Φ1.get s1.val = some L ∧ L u) := by
          intro u ⟨L, hO, _⟩; rw [hV1 s1.val h1.valNotPh] at hO; cases hO
        have hStepEq : ∀ u, defLoop.MatchesStep (MatchesOpen_NT s1.st Φ1) (MatchesOpen_Loop s1.st Φ1) u ↔
            MatchesG ρ body u := by
          intro u
          rw [← hSem1.2 ρ hSat hEnvSem u, matchesOpen_NT_iff s1.st Φ1 s1.val u]
          simp only [hNoO u, false_or, OpenNTDef.MatchesDef, OpenLoopDef.MatchesStep, defLoop]
          change _ ↔ (bd.eps.isSome = true ∧ u = []) ∨ _
          simp only [hNoEps, Bool.false_eq_true, false_and, false_or]
          exact Iff.rfl
        have hLoopHere : ∀ u, MatchesOpen_Loop stL Φ1 lid u ↔ StarLang (MatchesG ρ body) u := by
          intro u
          exact (freshLoop_here_iff s1.st Φ1 defLoop u).trans
            ⟨fun ⟨ws, hw, hAll⟩ => ⟨ws, hw, fun x hx => (hStepEq x).mp (hAll x hx)⟩,
             fun ⟨ws, hw, hAll⟩ => ⟨ws, hw, fun x hx => (hStepEq x).mpr (hAll x hx)⟩⟩
        have hBd'Eq : ∀ u, (bd'.MatchesDef (MatchesOpen_NT stL Φ1) (MatchesOpen_Loop stL Φ1) u) ↔
            MatchesG ρ body u := by
          intro u
          have h1' : MatchesOpen_NT stL Φ1 s1.val u ↔ MatchesG ρ body u :=
            (freshLoop_NT_iff s1.st Φ1 defLoop s1.val u).trans (hSem1.2 ρ hSat hEnvSem u)
          rw [matchesOpen_NT_iff stL Φ1 s1.val u] at h1'
          simpa [hNoO u] using h1'
        have hNoEps' : bd'.eps.isSome = false := by
          cases hE : bd'.eps.isSome with | false => rfl | true => exact False.elim (by have hF := hBd'Bound.1 hE; cases hF)
        rw [matchesG_foldL, starLang_iff_nil_or_cons]
        simp only [OpenNTDef.MatchesDef, def2, wrapT, wrapV, Option.isSome_some, true_and]
        refine or_congr Iff.rfl ?_
        constructor
        · rintro (⟨_, hM, u, rfl, hS⟩ | ⟨_, hM, u1, u2, rfl, hV, hS⟩)
          · rcases List.mem_map.mp hM with ⟨tp0, hT0, rfl⟩
            rcases (matchesOpen_seq_append stL Φ1 tp0.seq (.map firstStep (.loop lid .nil)) u).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
            rw [matchesOpen_seq_map_loop_nil] at hX2
            refine ⟨tp0.tok :: x1, x2, rfl, (hBd'Eq _).mp (.inr (.inl ⟨tp0, hT0, x1, rfl, hX1⟩)), (hLoopHere x2).mp hX2⟩
          · rcases List.mem_map.mp hM with ⟨vp0, hV0, rfl⟩
            rcases (matchesOpen_seq_append stL Φ1 vp0.seq (.map firstStep (.loop lid .nil)) u2).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
            rw [matchesOpen_seq_map_loop_nil] at hX2
            refine ⟨u1 ++ x1, x2, by simp [List.append_assoc],
              (hBd'Eq _).mp (.inr (.inr ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩)), (hLoopHere x2).mp hX2⟩
        · rintro ⟨w1, w2, rfl, hG1, hStar⟩
          have hL2 := (hLoopHere w2).mpr hStar
          rcases (hBd'Eq w1).mpr hG1 with ⟨hE, _⟩ | ⟨tp0, hT0, x1, rfl, hX1⟩ | ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩
          · rw [hNoEps'] at hE; cases hE
          · exact .inl ⟨⟨tp0.tok, NTSeq.append tp0.seq (.map firstStep (.loop lid .nil))⟩,
              List.mem_map.mpr ⟨tp0, hT0, rfl⟩, x1 ++ w2, rfl,
              (matchesOpen_seq_append stL Φ1 tp0.seq (.map firstStep (.loop lid .nil)) (x1 ++ w2)).mpr
                ⟨x1, w2, rfl, hX1, (matchesOpen_seq_map_loop_nil stL Φ1 firstStep lid w2).mpr hL2⟩⟩
          · exact .inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq (.map firstStep (.loop lid .nil))⟩,
              List.mem_map.mpr ⟨vp0, hV0, rfl⟩, u1, x1 ++ w2, by simp [List.append_assoc], hV,
              (matchesOpen_seq_append stL Φ1 vp0.seq (.map firstStep (.loop lid .nil)) (x1 ++ w2)).mpr
                ⟨x1, w2, rfl, hX1, (matchesOpen_seq_map_loop_nil stL Φ1 firstStep lid w2).mpr hL2⟩⟩ }⟩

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
      (DGNFNorm.freshNT st (OpenNTDef.empty (r := acc))) := by
  let defB : OpenNTDef st.ntSig st.loopSig arr Tok Payload acc := OpenNTDef.empty
  refine ⟨1, ph.weaken false, nl.weaken false,
    { hShift := shiftRen_weaken
      hSt' := freshNT_stateInv st ph nl hSt defB false false
        (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      phPres := fun _ => rfl
      nullPres := fun _ => rfl
      phFresh := fun nid hP => by cases nid with | here => cases hP | there old => exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB => freshNT_ntNullBound_pres st nl defB false nid b hB
      ntVarsEmptyPres := fun nid hE => freshNT_ntVarsEmpty_pres st defB nid hE
      valNotPh := rfl
      valNullBound := ⟨fun h => by simp [OpenNTDef.empty, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at h, fun _ h => by cases h⟩
      valGuarded := fun _ => rfl
      sem := fun Φ' hV' =>
        ⟨fun nid w => freshNT_NT_iff_any st defB Φ' nid w,
         fun ρ hSat _ w => (freshNT_here_iff st defB Φ' (hV' .here rfl) w).trans (by
           rw [matchesG_foldL1]
           simp only [defB, OpenNTDef.MatchesDef, OpenNTDef.empty, Option.isSome_none,
             Bool.false_eq_true, false_and, List.not_mem_nil, exists_false, or_self, false_iff]
           rintro ⟨w1, _, _, hS, _⟩
           exact isEmptyType_no_match hSat hTyS hEmpS w1 hS)⟩ }⟩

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
    NormPost st ph nl Γ env (.foldL1 step seed body) (Tp.tConcat tpS (Tp.tStar tpB)) s1 := by
  refine ⟨k1, ph1, nl1,
    { hShift := h1.hShift
      hSt' := h1.hSt'
      phPres := h1.phPres
      nullPres := h1.nullPres
      phFresh := h1.phFresh
      ntNullPres := h1.ntNullPres
      ntVarsEmptyPres := h1.ntVarsEmptyPres
      valNotPh := h1.valNotPh
      valNullBound := ntNullBound_mono_bool (fun h => by simp [Tp.tConcat, Tp.tStar, Tp.isEmptyType, h]) h1.valNullBound
      valGuarded := fun hG => by
        have hGS : tpS.guarded = true := by unfold Tp.tConcat at hG; split at hG <;> exact hG
        exact h1.valGuarded hGS
      sem := fun Φ' hV' => by
        have hSem1 := h1.sem Φ' hV'
        refine ⟨hSem1.1, fun ρ hSat hEnvSem w => ?_⟩
        rw [hSem1.2 ρ hSat hEnvSem w, matchesG_foldL1]
        constructor
        · intro hS; exact ⟨w, [], by simp, hS, starLang_iff_nil_or_cons.mpr (.inl rfl)⟩
        · rintro ⟨w1, w2, rfl, hS, hStar⟩
          rcases starLang_iff_nil_or_cons.mp hStar with rfl | ⟨u1, _, _, hB1, _⟩
          · simpa using hS
          · exact False.elim (isEmptyType_no_match hSat hTyB hEmpB u1 hB1) }⟩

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
  have hNullB : tpB.nullable = false := Tp.separable_not_left_nullable hSepB
  have hNullS : tpS.nullable = false := Tp.separable_not_left_nullable hSepS
  have hBdBound : NTNullBound s2.st nl2 bodyId false := by
    have hB := h2.valNullBound; rw [hNullB] at hB; exact hB
  have hSdBound : NTNullBound s2.st nl2 seedId false := by
    have hB := h2.ntNullPres s1.val tpS.nullable h1.valNullBound; rw [hNullS] at hB; exact hB
  let defLoop : OpenLoopDef s2.st.ntSig s2.st.loopSig arr Tok Payload acc :=
    ⟨bd.label, α, step, bd.terms, bd.vars⟩
  have hDefLoopNoNull : ∀ vp ∈ defLoop.vars, nl2.get vp.varId = false := by
    intro vp hM
    cases hN : nl2.get vp.varId with
    | false => rfl
    | true => exact False.elim (by have hF := (hBdBound.2 vp hM hN).1; cases hF)
  have hStL : StateInv stL ph2 nl2 :=
    freshLoop_stateInv s2.st ph2 nl2 h2.hSt' defLoop hDefLoopNoNull
      (fun vp hM => h2.hSt'.ntVarsArePh bodyId vp hM)
  have hSd'Bound : NTNullBound stL nl2 seedId false :=
    freshLoop_ntNullBound_pres s2.st nl2 defLoop seedId false hSdBound
  let def3 : OpenNTDef stL.ntSig stL.loopSig arr Tok Payload acc :=
    ⟨sd'.label, wrapT, wrapV, none⟩
  have hDef3Pure : ∀ vp ∈ def3.vars, nl2.get vp.varId = true → vp.seq.extractPureMap.isSome = true := by
    intro vp hM hN
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    have hF := (hSd'Bound.2 vp0 hM0 hN).1; cases hF
  refine ⟨(k1 + k2) + 1, ph2.weaken false, nl2.weaken false,
    { hShift := shiftRen_comp (shiftRen_comp h1.hShift h2.hShift) shiftRen_weaken
      hSt' := freshNT_stateInv stL ph2 nl2 hStL def3 false false
        (fun h => by cases h) (fun h => by cases h) hDef3Pure
        (fun vp hM => by
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          exact hStL.ntVarsArePh seedId vp0 hM0)
      phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
      nullPres := fun nid => (h2.nullPres (s1.ren nid)).trans (h1.nullPres nid)
      phFresh := fun nid hP => by
        cases nid with
        | here => cases hP
        | there nid2 =>
          rcases h2.phFresh nid2 hP with ⟨old1, rfl⟩
          have hP1 : ph1.get old1 = true := (h2.phPres old1).symm.trans hP
          rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
          exact ⟨old0, rfl⟩
      ntNullPres := fun nid b hB =>
        freshNT_ntNullBound_pres stL nl2 def3 false (s2.ren (s1.ren nid)) b
          (freshLoop_ntNullBound_pres s2.st nl2 defLoop (s2.ren (s1.ren nid)) b
            (h2.ntNullPres (s1.ren nid) b (h1.ntNullPres nid b hB)))
      ntVarsEmptyPres := fun nid hE =>
        freshNT_ntVarsEmpty_pres stL def3 (s2.ren (s1.ren nid))
          (freshLoop_ntVarsEmpty_pres s2.st defLoop (s2.ren (s1.ren nid))
            (h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE)))
      valNotPh := rfl
      valNullBound := by
        refine ⟨fun h => by simp [s3, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at h,
                fun vp hM hN => ?_⟩
        simp only [s3, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
        rcases List.mem_map.mp hM with ⟨vp1, hM1, rfl⟩
        rcases List.mem_map.mp hM1 with ⟨vp0, hM0, rfl⟩
        have hF := (hSd'Bound.2 vp0 hM0 hN).1; cases hF
      valGuarded := fun hG => by
        have hGS : tpS.guarded = true := by unfold Tp.tConcat at hG; split at hG <;> exact hG
        have hSd' : sd'.vars = [] :=
          freshLoop_ntVarsEmpty_pres s2.st defLoop seedId (h2.ntVarsEmptyPres s1.val (h1.valGuarded hGS))
        simp [s3, DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, wrapV, hSd']
      sem := fun Φ' hV' => by
        let Φ2 : Oracle Tok s2.st.ntSig := Φ'.pullback Ren.weaken
        have hV2 : OracleValid ph2 Φ2 := fun nid hF => hV' (.there nid) hF
        have hSem2 := h2.sem Φ2 hV2
        let Φ1 : Oracle Tok s1.st.ntSig := Φ2.pullback s2.ren
        have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
        have hSem1 := h1.sem Φ1 hV1
        refine ⟨fun nid w =>
                  (freshNT_NT_iff_any stL def3 Φ' (s2.ren (s1.ren nid)) w).trans
                    ((freshLoop_NT_iff s2.st Φ2 defLoop (s2.ren (s1.ren nid)) w).trans
                      ((hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w))),
                fun ρ hSat hEnvSem w => (freshNT_here_iff stL def3 Φ' (hV' .here rfl) w).trans ?_⟩
        have hEnvSem1 : EnvSemInv s1.st Φ1 ρ (HList.map (EnvBind.rename s1.ren) env) :=
          envSemInv_lift hSem1.1 hEnvSem
        have hNoEpsB : bd.eps.isSome = false := by
          cases hE : bd.eps.isSome with | false => rfl | true => exact False.elim (by have hF := hBdBound.1 hE; cases hF)
        have hNoOB : ∀ u, ¬ (∃ L, Φ2.get bodyId = some L ∧ L u) := by
          intro u ⟨L, hO, _⟩; rw [hV2 bodyId h2.valNotPh] at hO; cases hO
        have hNoOS : ∀ u, ¬ (∃ L, Φ2.get seedId = some L ∧ L u) := by
          intro u ⟨L, hO, _⟩
          rw [hV2 seedId ((h2.phPres s1.val).trans h1.valNotPh)] at hO; cases hO
        have hStepEq : ∀ u, defLoop.MatchesStep (MatchesOpen_NT s2.st Φ2) (MatchesOpen_Loop s2.st Φ2) u ↔
            MatchesG ρ body u := by
          intro u
          rw [← hSem2.2 ρ hSat hEnvSem1 u, matchesOpen_NT_iff s2.st Φ2 bodyId u]
          simp only [hNoOB u, false_or, OpenNTDef.MatchesDef, OpenLoopDef.MatchesStep, defLoop]
          change _ ↔ (bd.eps.isSome = true ∧ u = []) ∨ _
          simp only [hNoEpsB, Bool.false_eq_true, false_and, false_or]
          exact Iff.rfl
        have hLoopHere : ∀ u, MatchesOpen_Loop stL Φ2 lid u ↔ StarLang (MatchesG ρ body) u := by
          intro u
          exact (freshLoop_here_iff s2.st Φ2 defLoop u).trans
            ⟨fun ⟨ws, hw, hAll⟩ => ⟨ws, hw, fun x hx => (hStepEq x).mp (hAll x hx)⟩,
             fun ⟨ws, hw, hAll⟩ => ⟨ws, hw, fun x hx => (hStepEq x).mpr (hAll x hx)⟩⟩
        have hSd'Eq : ∀ u, sd'.MatchesDef (MatchesOpen_NT stL Φ2) (MatchesOpen_Loop stL Φ2) u ↔
            MatchesG ρ seed u := by
          intro u
          have h1' : MatchesOpen_NT stL Φ2 seedId u ↔ MatchesG ρ seed u :=
            (freshLoop_NT_iff s2.st Φ2 defLoop seedId u).trans
              ((hSem2.1 s1.val u).trans (hSem1.2 ρ hSat hEnvSem u))
          rw [matchesOpen_NT_iff stL Φ2 seedId u] at h1'
          simpa [hNoOS u] using h1'
        have hNoEpsS' : sd'.eps.isSome = false := by
          cases hE : sd'.eps.isSome with | false => rfl | true => exact False.elim (by have hF := hSd'Bound.1 hE; cases hF)
        rw [matchesG_foldL1]
        simp only [OpenNTDef.MatchesDef, def3, wrapT, wrapV, Option.isSome_none,
          Bool.false_eq_true, false_and, false_or]
        constructor
        · rintro (⟨_, hM, u, rfl, hS⟩ | ⟨_, hM, u1, u2, rfl, hV, hS⟩)
          · rcases List.mem_map.mp hM with ⟨tp0, hT0, rfl⟩
            rcases (matchesOpen_seq_append stL Φ2 tp0.seq (.loop lid .nil) u).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
            rw [matchesOpen_seq_loop_nil] at hX2
            refine ⟨tp0.tok :: x1, x2, rfl, (hSd'Eq _).mp (.inr (.inl ⟨tp0, hT0, x1, rfl, hX1⟩)), (hLoopHere x2).mp hX2⟩
          · rcases List.mem_map.mp hM with ⟨vp0, hV0, rfl⟩
            rcases (matchesOpen_seq_append stL Φ2 vp0.seq (.loop lid .nil) u2).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
            rw [matchesOpen_seq_loop_nil] at hX2
            refine ⟨u1 ++ x1, x2, by simp [List.append_assoc],
              (hSd'Eq _).mp (.inr (.inr ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩)), (hLoopHere x2).mp hX2⟩
        · rintro ⟨w1, w2, rfl, hG1, hStar⟩
          have hL2 := (hLoopHere w2).mpr hStar
          rcases (hSd'Eq w1).mpr hG1 with ⟨hE, _⟩ | ⟨tp0, hT0, x1, rfl, hX1⟩ | ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩
          · rw [hNoEpsS'] at hE; cases hE
          · exact .inl ⟨⟨tp0.tok, NTSeq.append tp0.seq (.loop lid .nil)⟩,
              List.mem_map.mpr ⟨tp0, hT0, rfl⟩, x1 ++ w2, rfl,
              (matchesOpen_seq_append stL Φ2 tp0.seq (.loop lid .nil) (x1 ++ w2)).mpr
                ⟨x1, w2, rfl, hX1, (matchesOpen_seq_loop_nil stL Φ2 lid w2).mpr hL2⟩⟩
          · exact .inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq (.loop lid .nil)⟩,
              List.mem_map.mpr ⟨vp0, hV0, rfl⟩, u1, x1 ++ w2, by simp [List.append_assoc], hV,
              (matchesOpen_seq_append stL Φ2 vp0.seq (.loop lid .nil) (x1 ++ w2)).mpr
                ⟨x1, w2, rfl, hX1, (matchesOpen_seq_loop_nil stL Φ2 lid w2).mpr hL2⟩⟩ }⟩

end NormCasesSection
end Lasp
