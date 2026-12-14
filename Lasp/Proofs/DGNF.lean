import Lasp.Proofs.Fusion
import Lasp.Proofs.DGNF.OpenSem
import Lasp.Proofs.DGNF.Elim
import Lasp.Proofs.DGNF.RecFix
import Lasp.Proofs.DGNF.NormPost
import Lasp.Proofs.DGNF.NormCases
import Lasp.Proofs.DGNF.NormFixRec
import Lasp.Proofs.DGNF.Validate

/-!
# Lasp.Proofs.DGNF

End-to-end machine-checked formal verification for DGNF normalization and compilation:
- `norm_no_leftover_vars`: no placeholder variables survive normalization (`flap` Lemma 3.4 / Theorem 3.3);
- `normalize_dgnf_nodup`, `normalize_dgnf_guarded_eps`, `normalize_validate_nil`:
  syntactic DGNF determinism & guarded ε-productions (`flap` Theorem 3.7);
- `normalize_sound`: exact token-language preservation (`flap` Theorem 3.8);
- `compile_pipeline_sound`: end-to-end byte-level lexer–parser fusion soundness.
-/

namespace Lasp

-- ---------------------------------------------------------------------------
-- 1. Compositional `norm_sound` / `normRecBinds_sound` dispatcher
-- ---------------------------------------------------------------------------

section NormDispatcher
variable {arr : Type → Type → Type} [Action arr] {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

mutual
theorem norm_sound :
    {ctx : List Type} → {Γ : CtxTp Tok ctx} →
    {α : Type} → {g : Grammar arr Tok Payload ctx α} →
    {a : AnnGrammar arr Tok Payload ctx α} →
    AnnChecked Γ g a →
    (st : OpenState arr Tok Payload) → (ph nl : NTPred st.ntSig) →
    (env : NormEnv st.ntSig ctx) →
    StateInv st ph nl → EnvSynInv st ph nl Γ env →
    NormPost st ph nl Γ env g a.tp (DGNFNorm.norm st env a)
  | _, Γ, _, _, _, .eps (v := v), st, ph, nl, env, hSt, _ =>
    norm_eps_sound st ph nl Γ env v hSt
  | _, Γ, _, _, _, .tok (t := t), st, ph, nl, env, hSt, _ =>
    norm_tok_sound st ph nl Γ env t hSt
  | _, Γ, _, _, _, .bot, st, ph, nl, env, hSt, _ =>
    norm_bot_sound st ph nl Γ env hSt
  | _, Γ, _, _, _, .map (f := f) (a := a) hG, st, ph, nl, env, hSt, hEnvSyn => by
    rcases norm_sound hG st ph nl env hSt hEnvSyn with ⟨_, _, _, h1⟩
    exact norm_map_sound st ph nl Γ env f _ a.tp (DGNFNorm.norm st env a) h1
  | _, Γ, _, _, _, .seq (a1 := a1) (a2 := a2) h1 h2 hSep, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    cases hEmp : Tp.isEmptyType a1.tp || Tp.isEmptyType a2.tp with
    | true =>
      simp only [↓reduceIte]
      exact norm_seq_empty_sound st ph nl Γ env (annChecked_hasType h1) (annChecked_hasType h2) hEmp hSt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let s1 := DGNFNorm.norm st env a1
      rcases norm_sound h1 st ph nl env hSt hEnvSyn with ⟨_, ph1, nl1, hp1⟩
      let env1 := HList.map (EnvBind.rename s1.ren) env
      rcases norm_sound h2 s1.st ph1 nl1 env1 hp1.hSt' (envSynInv_lift hEnvSyn hp1) with ⟨_, _, _, hp2⟩
      exact norm_seq_nonempty_sound st ph nl Γ env hSep s1 hp1 (DGNFNorm.norm s1.st env1 a2) hp2
  | _, Γ, _, _, _, .alt (a1 := a1) (a2 := a2) h1 h2 _, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let s1 := DGNFNorm.norm st env a1
    rcases norm_sound h1 st ph nl env hSt hEnvSyn with ⟨_, ph1, nl1, hp1⟩
    let env1 := HList.map (EnvBind.rename s1.ren) env
    rcases norm_sound h2 s1.st ph1 nl1 env1 hp1.hSt' (envSynInv_lift hEnvSyn hp1) with ⟨_, _, _, hp2⟩
    exact norm_alt_sound st ph nl Γ env s1 hp1 (DGNFNorm.norm s1.st env1 a2) hp2
  | _, Γ, _, _, _, .var (i := idx), st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    have h := norm_var_sound st ph nl Γ env idx hSt hEnvSyn
    cases hLk : HList.lookup idx env <;> simpa [hLk] using h
  | _, Γ, _, _, _, .letIn (ag := ag) (ab := ab) hG hB, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let s1 := DGNFNorm.norm st env ag
    rcases norm_sound hG st ph nl env hSt hEnvSyn with ⟨_, ph1, nl1, hp1⟩
    let env1 : NormEnv s1.st.ntSig (_ :: _) := .cons (.envLet s1.val) (HList.map (EnvBind.rename s1.ren) env)
    have hEnvSyn1 : EnvSynInv s1.st ph1 nl1 (.cons ag.tp Γ) env1 := by
      intro β idx
      cases idx with
      | here => exact ⟨hp1.valNotPh, hp1.valNullBound, hp1.valGuarded⟩
      | there idx' => exact envSynInv_lift hEnvSyn hp1 idx'
    rcases norm_sound hB s1.st ph1 nl1 env1 hp1.hSt' hEnvSyn1 with ⟨_, _, _, hp2⟩
    exact norm_letIn_sound st ph nl Γ env (annChecked_hasType hG) s1 hp1 (DGNFNorm.norm s1.st env1 ab) hp2
  | _, Γ, _, _, _, .label (lbl := lbl) (a := a) hG, st, ph, nl, env, hSt, hEnvSyn => by
    rcases norm_sound hG st ph nl env hSt hEnvSyn with ⟨_, _, _, hp1⟩
    exact norm_label_sound st ph nl Γ env lbl (DGNFNorm.norm st env a) hp1
  | _, Γ, _, _, _, .foldL (step := step) (init := initVal) (ab := ab) hB hSep, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    cases hEmp : Tp.isEmptyType ab.tp with
    | true =>
      simp only [↓reduceIte]
      exact norm_foldL_empty_sound st ph nl Γ env step initVal (annChecked_hasType hB) hEmp hSt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases norm_sound hB st ph nl env hSt hEnvSyn with ⟨_, _, _, hp1⟩
      exact norm_foldL_nonempty_sound st ph nl Γ env step initVal hSep (DGNFNorm.norm st env ab) hp1
  | _, Γ, _, _, _, .foldL1 (step := step) (as_ := as_) (ab := ab) hS hB hSepB hSepS, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    cases hEmpS : Tp.isEmptyType as_.tp with
    | true =>
      simp only [↓reduceIte]
      exact norm_foldL1_emptySeed_sound st ph nl Γ env step (annChecked_hasType hS) hEmpS hSt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hEmpB : Tp.isEmptyType ab.tp with
      | true =>
        simp only [↓reduceIte]
        rcases norm_sound hS st ph nl env hSt hEnvSyn with ⟨_, _, _, hp1⟩
        exact norm_foldL1_emptyBody_sound st ph nl Γ env step (annChecked_hasType hB) hEmpB (DGNFNorm.norm st env as_) hp1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let s1 := DGNFNorm.norm st env as_
        rcases norm_sound hS st ph nl env hSt hEnvSyn with ⟨_, ph1, nl1, hp1⟩
        let env1 := HList.map (EnvBind.rename s1.ren) env
        rcases norm_sound hB s1.st ph1 nl1 env1 hp1.hSt' (envSynInv_lift hEnvSyn hp1) with ⟨_, _, _, hp2⟩
        exact norm_foldL1_nonempty_sound st ph nl Γ env step hSepB hSepS s1 hp1 (DGNFNorm.norm s1.st env1 ab) hp2
  | _, Γ, _, _, _, .fixRec (recs := recs) (annBinds := annBinds) (tps := tps) (tps' := tps') hRec hEq hGuard,
      st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let sP := DGNFNorm.allocPlaceholders st recs
    let phP := allocPh st ph recs
    let nlP := allocNull st nl tps'
    let recEnv : NormEnv sP.st.ntSig (recs ++ _) :=
      HList.append (DGNFNorm.toFixEnv sP.val) (HList.map (EnvBind.rename sP.ren) env)
    have hStP : StateInv sP.st phP nlP := allocPlaceholders_stateInv hSt tps'
    have hRecEnvSyn : EnvSynInv sP.st phP nlP (HList.append (unmarkGuarded tps) Γ) recEnv := by
      intro β x
      cases hSp : idxSplit x with
      | inl i =>
        rw [lookup_append_inl x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_toFixEnv]
        refine ⟨allocPh_val st ph recs i, ?_, ?_⟩
        · change (allocNull st nl tps').get (HList.lookup i sP.val) =
            (HList.lookup x (HList.append (unmarkGuarded tps) Γ)).nullable
          rw [lookup_append_inl x hSp (unmarkGuarded tps) Γ, allocNull_val st nl tps' i]
          exact (ctxTpEq_lookup_null hEq i).symm
        · change (HList.lookup x (HList.append (unmarkGuarded tps) Γ)).guarded = false
          rw [lookup_append_inl x hSp (unmarkGuarded tps) Γ]
          exact unmarkGuarded_lookup_guarded tps i
      | inr j =>
        rw [lookup_append_inr x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_hlist_map]
        have hJ := hEnvSyn j
        cases hLk : HList.lookup j env with
        | envFix alpha =>
          rw [hLk] at hJ
          change phP.get (sP.ren alpha) = true ∧
            nlP.get (sP.ren alpha) = (HList.lookup x (HList.append (unmarkGuarded tps) Γ)).nullable ∧
            (HList.lookup x (HList.append (unmarkGuarded tps) Γ)).guarded = false
          rw [lookup_append_inr x hSp (unmarkGuarded tps) Γ]
          exact ⟨(allocPh_ren st ph recs alpha).trans hJ.1,
                 (allocNull_ren st nl tps' alpha).trans hJ.2.1,
                 hJ.2.2⟩
        | envLet nid =>
          rw [hLk] at hJ
          change phP.get (sP.ren nid) = false ∧
            NTNullBound sP.st nlP (sP.ren nid) (HList.lookup x (HList.append (unmarkGuarded tps) Γ)).nullable ∧
            ((HList.lookup x (HList.append (unmarkGuarded tps) Γ)).guarded = true →
              (HList.lookup (sP.ren nid) sP.st.nts).vars = [])
          rw [lookup_append_inr x hSp (unmarkGuarded tps) Γ]
          exact ⟨(allocPh_ren st ph recs nid).trans hJ.1,
                 allocPlaceholders_ntNullPres tps' nid _ hJ.2.1,
                 fun hG => allocPlaceholders_ntVarsEmptyPres recs nid (hJ.2.2 hG)⟩
    rcases normRecBinds_sound hRec sP.st phP nlP recEnv hStP hRecEnvSyn with ⟨_, _, _, hB⟩
    exact norm_fixRec_sound st ph nl Γ env (annRecChecked_hasType hRec) hEq hGuard
      (DGNFNorm.normRecBinds sP.st recEnv annBinds) hB

theorem normRecBinds_sound :
    {fullCtx : List Type} → {Γ : CtxTp Tok fullCtx} →
    {recs : List Type} → {binds : RecBinds arr Tok Payload fullCtx recs} →
    {annBinds : AnnRecBinds arr Tok Payload fullCtx recs} →
    {tps : CtxTp Tok recs} →
    AnnRecChecked Γ binds annBinds tps →
    (st : OpenState arr Tok Payload) → (ph nl : NTPred st.ntSig) →
    (env : NormEnv st.ntSig fullCtx) →
    StateInv st ph nl → EnvSynInv st ph nl Γ env →
    NormRecPost st ph nl Γ env binds tps (DGNFNorm.normRecBinds st env annBinds)
  | _, _, _, _, _, _, .nil, st, ph, nl, _, hSt, _ =>
    ⟨0, ph, nl,
      { hShift := shiftRen_id
        hSt' := hSt
        phPres := fun _ => rfl
        nullPres := fun _ => rfl
        phFresh := fun nid _ => ⟨nid, rfl⟩
        ntNullPres := fun _ _ hB => hB
        ntVarsEmptyPres := fun _ hE => hE
        valNotPh := fun i => by cases i
        valNullBound := fun i => by cases i
        valGuarded := fun i => by cases i
        sem := fun _ _ => ⟨fun _ _ => Iff.rfl, fun _ _ _ {_} i => by cases i⟩ }⟩
  | _, Γ, _, _, _, _, .cons (a := a) (arest := arest) hG hRest, st, ph, nl, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.normRecBinds]
    let s1 := DGNFNorm.norm st env a
    rcases norm_sound hG st ph nl env hSt hEnvSyn with ⟨k1, ph1, nl1, h1⟩
    let env1 := HList.map (EnvBind.rename s1.ren) env
    let s2 := DGNFNorm.normRecBinds s1.st env1 arest
    rcases normRecBinds_sound hRest s1.st ph1 nl1 env1 h1.hSt' (envSynInv_lift hEnvSyn h1) with ⟨k2, ph2, nl2, h2⟩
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
        valNotPh := fun i => by
          cases i with
          | here => exact (h2.phPres s1.val).trans h1.valNotPh
          | there i' => exact h2.valNotPh i'
        valNullBound := fun i => by
          cases i with
          | here => exact h2.ntNullPres s1.val a.tp.nullable h1.valNullBound
          | there i' => exact h2.valNullBound i'
        valGuarded := fun i hG => by
          cases i with
          | here => exact h2.ntVarsEmptyPres s1.val (h1.valGuarded hG)
          | there i' => exact h2.valGuarded i' hG
        sem := fun Φ2 hV2 => by
          have hSem2 := h2.sem Φ2 hV2
          let Φ1 : Oracle Tok s1.st.ntSig := Φ2.pullback s2.ren
          have hV1 : OracleValid ph1 Φ1 := oracleValid_pullback h2.phPres hV2
          have hSem1 := h1.sem Φ1 hV1
          refine ⟨fun nid w => (hSem2.1 (s1.ren nid) w).trans (hSem1.1 nid w),
                  fun ρ hSat hEnvSem {β} i w => ?_⟩
          cases i with
          | here =>
            exact (hSem2.1 s1.val w).trans (hSem1.2 ρ hSat hEnvSem w)
          | there i' =>
            exact hSem2.2 ρ hSat (envSemInv_lift hSem1.1 hEnvSem) i' w }⟩
end

end NormDispatcher

-- ---------------------------------------------------------------------------
-- 2. Closing (`closeNTs`/`closeLoops`), `normalize_sound`, `compile_pipeline_sound`
-- ---------------------------------------------------------------------------

section CloseAndEndToEnd
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

theorem closeNTs_lookup {ntSig loopSig : List Type} :
    {sig : List Type} →
    (openNTs : HList (OpenNTDef ntSig loopSig arr Tok Payload) sig) →
    {r : Type} → (nid : Idx sig r) →
    HList.lookup nid (DGNFNorm.closeNTs openNTs) =
      ⟨(HList.lookup nid openNTs).label, (HList.lookup nid openNTs).terms, (HList.lookup nid openNTs).eps⟩
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ ds, _, .there i' => closeNTs_lookup ds i'

theorem closeLoops_lookup {ntSig loopSig : List Type} :
    {sig : List Type} →
    (openLoops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) sig) →
    {acc : Type} → (lid : Idx sig acc) →
    HList.lookup lid (DGNFNorm.closeLoops openLoops) =
      ⟨(HList.lookup lid openLoops).label, (HList.lookup lid openLoops).elem,
       (HList.lookup lid openLoops).step, (HList.lookup lid openLoops).terms⟩
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ ds, _, .there i' => closeLoops_lookup ds i'

mutual
theorem closed_NT_to_open
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α} :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesDGNF_NT ⟨st.ntSig, st.loopSig, start, DGNFNorm.closeNTs st.nts, DGNFNorm.closeLoops st.loops⟩ nid w →
    MatchesOpen_NT st (Oracle.empty Tok st.ntSig) nid w
  | _, nid, _, .eps hE => by
    rw [matchesOpen_NT_iff]
    refine .inr (.inl ⟨?_, rfl⟩)
    dsimp only at hE
    rw [closeNTs_lookup st.nts nid] at hE
    dsimp only at hE
    rw [hE]; rfl
  | _, nid, _, .term (tp := tp) hM hS => by
    rw [matchesOpen_NT_iff]
    rw [closeNTs_lookup st.nts nid] at hM
    exact .inr (.inr (.inl ⟨tp, hM, _, rfl, closed_Seq_to_open hS⟩))

theorem closed_Loop_to_open
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α} :
    {acc : Type} → {lid : Idx st.loopSig acc} → {w : List Tok} →
    MatchesDGNF_Loop ⟨st.ntSig, st.loopSig, start, DGNFNorm.closeNTs st.nts, DGNFNorm.closeLoops st.loops⟩ lid w →
    MatchesOpen_Loop st (Oracle.empty Tok st.ntSig) lid w
  | _, lid, _, .nil => (matchesOpen_Loop_iff _ _ lid []).mpr (.inl rfl)
  | _, lid, _, .step (tp := tp) hM hS hR =>
    have ihS := closed_Seq_to_open hS
    have ihR := closed_Loop_to_open hR
    by
      rw [matchesOpen_Loop_iff]
      refine .inr ⟨tp.tok :: _, _, rfl, ?_, ihR⟩
      have hLk := closeLoops_lookup st.loops lid
      have hGo : ∀ (d : ClosedLoopDef st.ntSig st.loopSig arr Tok Payload _),
          d = ⟨(HList.lookup lid st.loops).label, (HList.lookup lid st.loops).elem,
               (HList.lookup lid st.loops).step, (HList.lookup lid st.loops).terms⟩ →
          ∀ (tp' : TermProd st.ntSig st.loopSig arr Tok Payload d.elem),
            tp' ∈ d.terms → ∀ w1, MatchesOpen_Seq st (Oracle.empty Tok st.ntSig) tp'.seq w1 →
            (HList.lookup lid st.loops).MatchesStep
              (MatchesOpen_NT st (Oracle.empty Tok st.ntSig))
              (MatchesOpen_Loop st (Oracle.empty Tok st.ntSig)) (tp'.tok :: w1) := by
        intro d hd tp' hM' w1 hS'
        subst hd
        exact .inl ⟨tp', hM', w1, rfl, hS'⟩
      exact hGo _ hLk tp hM _ ihS

theorem closed_Seq_to_open
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α} :
    {x y : Type} → {s : NTSeq st.ntSig st.loopSig arr x y} → {w : List Tok} →
    MatchesDGNF_Seq ⟨st.ntSig, st.loopSig, start, DGNFNorm.closeNTs st.nts, DGNFNorm.closeLoops st.loops⟩ s w →
    MatchesOpen_Seq st (Oracle.empty Tok st.ntSig) s w
  | _, _, _, _, .nil => rfl
  | _, _, .map _ rest, _, .map h => closed_Seq_to_open (s := rest) h
  | _, _, _, _, .cons hN hR =>
      ⟨_, _, rfl, closed_NT_to_open hN, closed_Seq_to_open hR⟩
  | _, _, _, _, .loop hL hR =>
      ⟨_, _, rfl, closed_Loop_to_open hL, closed_Seq_to_open hR⟩
end

private theorem matchesSeqN_to_dgnf
    (g : DGNF arr Tok Payload α) :
    {x y : Type} → (s : NTSeq g.ntSig g.loopSig arr x y) → ∀ {w},
    MatchesSeqN (MatchesDGNF_NT g) (MatchesDGNF_Loop g) s w → MatchesDGNF_Seq g s w
  | _, _, .nil, _, h => by cases h; exact .nil
  | _, _, .cons _ rest, _, h => by
    rcases h with ⟨w1, w2, rfl, hN, hR⟩
    exact .cons hN (matchesSeqN_to_dgnf g rest hR)
  | _, _, .loop _ rest, _, h => by
    rcases h with ⟨w1, w2, rfl, hL, hR⟩
    exact .loop hL (matchesSeqN_to_dgnf g rest hR)
  | _, _, .map _ rest, _, h => .map (matchesSeqN_to_dgnf g rest h)

theorem open_to_closed
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    (hNTVars : ∀ {r} (nid : Idx st.ntSig r), (HList.lookup nid st.nts).vars = [])
    (hLoopVars : ∀ {acc} (lid : Idx st.loopSig acc), (HList.lookup lid st.loops).vars = []) :
    let g : DGNF arr Tok Payload α :=
      ⟨st.ntSig, st.loopSig, start, DGNFNorm.closeNTs st.nts, DGNFNorm.closeLoops st.loops⟩
    (∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT st (Oracle.empty Tok st.ntSig) nid w → MatchesDGNF_NT g nid w) ∧
    (∀ {acc} (lid : Idx st.loopSig acc) w,
      MatchesOpen_Loop st (Oracle.empty Tok st.ntSig) lid w → MatchesDGNF_Loop g lid w) := by
  intro g
  apply matchesOpen_ind st (Oracle.empty Tok st.ntSig) (MatchesDGNF_NT g) (MatchesDGNF_Loop g)
  · intro _ _ _ _ hO; cases hO
  · intro r nid w hD
    rcases hD with ⟨hE, rfl⟩ | ⟨tp, hM, w1, rfl, hS⟩ | ⟨vp, hM, _⟩
    · cases he : (HList.lookup nid st.nts).eps with
      | none => rw [he] at hE; cases hE
      | some e =>
        exact .eps (by change (HList.lookup nid (DGNFNorm.closeNTs st.nts)).eps = some e
                       rw [closeNTs_lookup st.nts nid]; exact he)
    · exact .term (by change tp ∈ (HList.lookup nid (DGNFNorm.closeNTs st.nts)).terms
                      rw [closeNTs_lookup st.nts nid]; exact hM)
        (matchesSeqN_to_dgnf g tp.seq hS)
    · rw [hNTVars nid] at hM; cases hM
  · intro _ _; exact .nil
  · intro acc lid w1 w2 hS hR
    rcases hS with ⟨tp, hM, u, rfl, hSeq⟩ | ⟨vp, hM, _⟩
    · have hLk := closeLoops_lookup st.loops lid
      have hBuild : ∀ (d : ClosedLoopDef st.ntSig st.loopSig arr Tok Payload acc),
          HList.lookup lid g.loops = d →
          (∃ tp' : TermProd st.ntSig st.loopSig arr Tok Payload d.elem,
            tp' ∈ d.terms ∧ tp'.tok = tp.tok ∧ MatchesDGNF_Seq g tp'.seq u) →
          MatchesDGNF_Loop g lid ((tp.tok :: u) ++ w2) := by
        intro d hd ⟨tp', hM', hT', hS'⟩
        subst hd; rw [← hT']; exact .step hM' hS' hR
      apply hBuild _ rfl
      change ∃ tp' : TermProd _ _ _ _ _ (HList.lookup lid (DGNFNorm.closeLoops st.loops)).elem, _
      rw [hLk]
      exact ⟨tp, hM, rfl, matchesSeqN_to_dgnf g tp.seq hSeq⟩
    · rw [hLoopVars lid] at hM; cases hM

/--
**No Leftover Placeholders (`norm_no_leftover_vars`, `flap` Lemma 3.4 / Theorem 3.3)**:
Normalizing any closed `CheckedGrammar` eliminates every placeholder variable production
from every nonterminal and loop definition, justifying the totality of `DGNFNorm.normalize`.
-/
theorem norm_no_leftover_vars [DecidableEq Tok] [Action arr]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    let res := DGNFNorm.norm ⟨[], [], .nil, .nil⟩ .nil cg.ann
    (∀ {r} (nid : Idx res.st.ntSig r), (HList.lookup nid res.st.nts).vars = []) ∧
    (∀ {acc} (lid : Idx res.st.loopSig acc), (HList.lookup lid res.st.loops).vars = []) := by
  intro res
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  have hInitSt : StateInv initSt (NTPred.empty []) (NTPred.empty []) :=
    { phEmpty := fun i => by cases i
      nullImpliesPh := fun i => by cases i
      ntPureNull := fun i => by cases i
      loopNoNull := fun l => by cases l
      ntVarsArePh := fun i => by cases i
      loopVarsArePh := fun l => by cases l }
  have hInitEnv : EnvSynInv initSt (NTPred.empty []) (NTPred.empty []) .nil .nil :=
    fun i => by cases i
  rcases norm_sound cg.hAnn initSt (NTPred.empty []) (NTPred.empty []) .nil hInitSt hInitEnv with
    ⟨_, ph', _, hPost⟩
  have hNoPh : ∀ {r} (nid : Idx res.st.ntSig r), ph'.get nid = false := by
    intro r nid
    cases hP : ph'.get nid with
    | false => rfl
    | true => rcases hPost.phFresh nid hP with ⟨old, _⟩; cases old
  refine ⟨fun nid => ?_, fun lid => ?_⟩
  · cases hV : (HList.lookup nid res.st.nts).vars with
    | nil => rfl
    | cons vp _ =>
      have hPh := hPost.hSt'.ntVarsArePh nid vp (by rw [hV]; exact List.Mem.head _)
      rw [hNoPh vp.varId] at hPh; cases hPh
  · cases hV : (HList.lookup lid res.st.loops).vars with
    | nil => rfl
    | cons vp _ =>
      have hPh := hPost.hSt'.loopVarsArePh lid vp (by rw [hV]; exact List.Mem.head _)
      rw [hNoPh vp.varId] at hPh; cases hPh

/--
**End-to-End DGNF Normalization Semantic Preservation (`normalize_sound`)**:
For any closed, typechecked grammar `cg` (including mutually recursive `fixRec`, `letIn`,
`foldL`, `foldL1`), the total normalizer `DGNFNorm.normalize cg` produces a closed DGNF
grammar accepting the exact same token language as `cg.raw`:
```
MatchesDGNF (DGNFNorm.normalize cg) w ↔ MatchesG .nil cg.raw w
```
-/
theorem normalize_sound [DecidableEq Tok] [Action arr]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) (w : List Tok) :
    MatchesDGNF (DGNFNorm.normalize cg) w ↔ MatchesG .nil cg.raw w := by
  unfold DGNFNorm.normalize
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := DGNFNorm.norm initSt .nil cg.ann
  have hInitSt : StateInv initSt (NTPred.empty []) (NTPred.empty []) :=
    { phEmpty := fun i => by cases i
      nullImpliesPh := fun i => by cases i
      ntPureNull := fun i => by cases i
      loopNoNull := fun l => by cases l
      ntVarsArePh := fun i => by cases i
      loopVarsArePh := fun l => by cases l }
  have hInitEnv : EnvSynInv initSt (NTPred.empty []) (NTPred.empty []) .nil .nil :=
    fun i => by cases i
  rcases norm_sound cg.hAnn initSt (NTPred.empty []) (NTPred.empty []) .nil hInitSt hInitEnv with
    ⟨_, ph', _, hPost⟩
  have hNoVars := norm_no_leftover_vars cg
  have hEmptyValid : OracleValid ph' (Oracle.empty Tok res.st.ntSig) := fun _ _ => rfl
  have hSem := (hPost.sem (Oracle.empty Tok res.st.ntSig) hEmptyValid).2 .nil trivial (fun i => by cases i) w
  have hClosedIff :
      MatchesDGNF ⟨res.st.ntSig, res.st.loopSig, res.val,
                   DGNFNorm.closeNTs res.st.nts, DGNFNorm.closeLoops res.st.loops⟩ w ↔
      MatchesOpen_NT res.st (Oracle.empty Tok res.st.ntSig) res.val w :=
    ⟨closed_NT_to_open, (open_to_closed hNoVars.1 hNoVars.2).1 res.val w⟩
  exact hClosedIff.trans hSem

/--
**Full End-to-End Compilation Pipeline Soundness (`compile_pipeline_sound`)**:
Composing total `normalize_sound` (`CheckedGrammar → DGNF`) with `fuse_sound`
(`DGNF + CanonicalLexer → FusedGrammar`): for any typechecked grammar `cg` fused with
a canonical lexer `lex`, the fused byte-level parser accepts a byte stream `bs` if and
only if `lex` tokenizes `bs` into a token stream `ts` accepted by `cg.raw`.
-/
theorem compile_pipeline_sound [DecidableEq Tok] [TokenName Tok] [Action arr]
    {S α : Type}
    (lex : CanonicalLexer arr S Tok Payload)
    (cg : CheckedGrammar arr Tok Payload α)
    (bs : List UInt8) :
    MatchesFusedWithTrail (Fusion.fuse lex (DGNFNorm.normalize cg)) bs ↔
    ∃ ts : List Tok, LexMatches lex bs ts ∧ MatchesG .nil cg.raw ts := by
  rw [fuse_sound lex (DGNFNorm.normalize cg) bs]
  constructor
  · rintro ⟨ts, hLex, hDGNF⟩
    exact ⟨ts, hLex, (normalize_sound cg ts).mp hDGNF⟩
  · rintro ⟨ts, hLex, hG⟩
    exact ⟨ts, hLex, (normalize_sound cg ts).mpr hG⟩

end CloseAndEndToEnd
end Lasp
