import Lasp.Proofs.Fusion
import Lasp.Proofs.DGNF.AnnChecked
import Lasp.Proofs.DGNF.OpenSem
import Lasp.Proofs.DGNF.Elim
import Lasp.Proofs.DGNF.RecFix
import Lasp.Proofs.DGNF.NormPost
import Lasp.Proofs.DGNF.NormCases
import Lasp.Proofs.DGNF.NormFixRec

/-!
# Lasp.Proofs.DGNF

End-to-end machine-checked semantic preservation for DGNF normalization
(`normalize_sound`) and the full compilation pipeline (`compile_pipeline_sound`),
assembled from the parallel proof submodules under `Lasp/Proofs/DGNF/`.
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
      | here => exact ⟨hp1.valNotPh, hp1.valNullBound⟩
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
        refine ⟨allocPh_val st ph recs i, ?_⟩
        change (allocNull st nl tps').get (HList.lookup i sP.val) =
          (HList.lookup x (HList.append (unmarkGuarded tps) Γ)).nullable
        rw [lookup_append_inl x hSp (unmarkGuarded tps) Γ, allocNull_val st nl tps' i]
        exact (ctxTpEq_lookup_null hEq i).symm
      | inr j =>
        rw [lookup_append_inr x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_hlist_map]
        have hJ := hEnvSyn j
        cases hLk : HList.lookup j env with
        | envFix alpha =>
          rw [hLk] at hJ
          change phP.get (sP.ren alpha) = true ∧
            nlP.get (sP.ren alpha) = (HList.lookup x (HList.append (unmarkGuarded tps) Γ)).nullable
          rw [lookup_append_inr x hSp (unmarkGuarded tps) Γ]
          exact ⟨(allocPh_ren st ph recs alpha).trans hJ.1, (allocNull_ren st nl tps' alpha).trans hJ.2⟩
        | envLet nid =>
          rw [hLk] at hJ
          change phP.get (sP.ren nid) = false ∧
            NTNullBound sP.st nlP (sP.ren nid) (HList.lookup x (HList.append (unmarkGuarded tps) Γ)).nullable
          rw [lookup_append_inr x hSp (unmarkGuarded tps) Γ]
          exact ⟨(allocPh_ren st ph recs nid).trans hJ.1, allocPlaceholders_ntNullPres tps' nid _ hJ.2⟩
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
        valNotPh := fun i => by cases i
        valNullBound := fun i => by cases i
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
        valNotPh := fun i => by
          cases i with
          | here => exact (h2.phPres s1.val).trans h1.valNotPh
          | there i' => exact h2.valNotPh i'
        valNullBound := fun i => by
          cases i with
          | here => exact h2.ntNullPres s1.val a.tp.nullable h1.valNullBound
          | there i' => exact h2.valNullBound i'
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
    {openNTs : HList (OpenNTDef ntSig loopSig arr Tok Payload) sig} →
    {closedNTs : HList (ClosedNTDef ntSig loopSig arr Tok Payload) sig} →
    DGNFNorm.closeNTs openNTs = .ok closedNTs →
    {r : Type} → (nid : Idx sig r) →
    (HList.lookup nid openNTs).vars = [] ∧
    HList.lookup nid closedNTs =
      ⟨(HList.lookup nid openNTs).label, (HList.lookup nid openNTs).terms, (HList.lookup nid openNTs).eps⟩
  | _ :: _, .cons d ds, closedNTs, hOk, _, nid => by
    simp only [DGNFNorm.closeNTs] at hOk
    cases hV : d.vars.isEmpty with
    | false => simp [hV] at hOk
    | true =>
      simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hR : DGNFNorm.closeNTs ds with
      | error _ => simp [hR, bind, Except.bind] at hOk
      | ok rest =>
        simp only [hR, bind, Except.bind, Except.ok.injEq] at hOk
        subst hOk
        cases nid with
        | here => exact ⟨List.isEmpty_iff.mp hV, rfl⟩
        | there i' => exact closeNTs_lookup hR i'

theorem closeLoops_lookup {ntSig loopSig : List Type} :
    {sig : List Type} →
    {openLoops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) sig} →
    {closedLoops : HList (ClosedLoopDef ntSig loopSig arr Tok Payload) sig} →
    DGNFNorm.closeLoops openLoops = .ok closedLoops →
    {acc : Type} → (lid : Idx sig acc) →
    (HList.lookup lid openLoops).vars = [] ∧
    HList.lookup lid closedLoops =
      ⟨(HList.lookup lid openLoops).label, (HList.lookup lid openLoops).elem,
       (HList.lookup lid openLoops).step, (HList.lookup lid openLoops).terms⟩
  | _ :: _, .cons d ds, closedLoops, hOk, _, lid => by
    simp only [DGNFNorm.closeLoops] at hOk
    cases hV : d.vars.isEmpty with
    | false => simp [hV] at hOk
    | true =>
      simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hR : DGNFNorm.closeLoops ds with
      | error _ => simp [hR, bind, Except.bind] at hOk
      | ok rest =>
        simp only [hR, bind, Except.bind, Except.ok.injEq] at hOk
        subst hOk
        cases lid with
        | here => exact ⟨List.isEmpty_iff.mp hV, rfl⟩
        | there i' => exact closeLoops_lookup hR i'

mutual
theorem closed_NT_to_open
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    {r : Type} → {nid : Idx st.ntSig r} → {w : List Tok} →
    MatchesDGNF_NT ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩ nid w →
    MatchesOpen_NT st (Oracle.empty Tok st.ntSig) nid w
  | _, nid, _, .eps hE => by
    rw [matchesOpen_NT_iff]
    refine .inr (.inl ⟨?_, rfl⟩)
    dsimp only at hE
    rw [(closeNTs_lookup hNTs nid).2] at hE
    dsimp only at hE
    rw [hE]; rfl
  | _, nid, _, .term (tp := tp) hM hS => by
    rw [matchesOpen_NT_iff]
    rw [(closeNTs_lookup hNTs nid).2] at hM
    exact .inr (.inr (.inl ⟨tp, hM, _, rfl, closed_Seq_to_open hNTs hLoops hS⟩))

theorem closed_Loop_to_open
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    {acc : Type} → {lid : Idx st.loopSig acc} → {w : List Tok} →
    MatchesDGNF_Loop ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩ lid w →
    MatchesOpen_Loop st (Oracle.empty Tok st.ntSig) lid w
  | _, lid, _, .nil => (matchesOpen_Loop_iff _ _ lid []).mpr (.inl rfl)
  | _, lid, _, .step (tp := tp) hM hS hR =>
    have ihS := closed_Seq_to_open hNTs hLoops hS
    have ihR := closed_Loop_to_open hNTs hLoops hR
    by
      rw [matchesOpen_Loop_iff]
      refine .inr ⟨tp.tok :: _, _, rfl, ?_, ihR⟩
      have hLk := (closeLoops_lookup hLoops lid).2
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
    {st : OpenState arr Tok Payload} {α : Type} {start : Idx st.ntSig α}
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    {x y : Type} → {s : NTSeq st.ntSig st.loopSig arr x y} → {w : List Tok} →
    MatchesDGNF_Seq ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩ s w →
    MatchesOpen_Seq st (Oracle.empty Tok st.ntSig) s w
  | _, _, _, _, .nil => rfl
  | _, _, .map _ rest, _, .map h => closed_Seq_to_open hNTs hLoops (s := rest) h
  | _, _, _, _, .cons hN hR =>
      ⟨_, _, rfl, closed_NT_to_open hNTs hLoops hN, closed_Seq_to_open hNTs hLoops hR⟩
  | _, _, _, _, .loop hL hR =>
      ⟨_, _, rfl, closed_Loop_to_open hNTs hLoops hL, closed_Seq_to_open hNTs hLoops hR⟩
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
    {closedNTs : HList (ClosedNTDef st.ntSig st.loopSig arr Tok Payload) st.ntSig}
    {closedLoops : HList (ClosedLoopDef st.ntSig st.loopSig arr Tok Payload) st.loopSig}
    (hNTs : DGNFNorm.closeNTs st.nts = .ok closedNTs)
    (hLoops : DGNFNorm.closeLoops st.loops = .ok closedLoops) :
    let g : DGNF arr Tok Payload α := ⟨st.ntSig, st.loopSig, start, closedNTs, closedLoops⟩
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
        exact .eps (by change (HList.lookup nid closedNTs).eps = some e; rw [(closeNTs_lookup hNTs nid).2]; exact he)
    · exact .term (by change tp ∈ (HList.lookup nid closedNTs).terms; rw [(closeNTs_lookup hNTs nid).2]; exact hM)
        (matchesSeqN_to_dgnf g tp.seq hS)
    · rw [(closeNTs_lookup hNTs nid).1] at hM; cases hM
  · intro _ _; exact .nil
  · intro acc lid w1 w2 hS hR
    rcases hS with ⟨tp, hM, u, rfl, hSeq⟩ | ⟨vp, hM, _⟩
    · have hLk := (closeLoops_lookup hLoops lid).2
      have hBuild : ∀ (d : ClosedLoopDef st.ntSig st.loopSig arr Tok Payload acc),
          HList.lookup lid g.loops = d →
          (∃ tp' : TermProd st.ntSig st.loopSig arr Tok Payload d.elem,
            tp' ∈ d.terms ∧ tp'.tok = tp.tok ∧ MatchesDGNF_Seq g tp'.seq u) →
          MatchesDGNF_Loop g lid ((tp.tok :: u) ++ w2) := by
        intro d hd ⟨tp', hM', hT', hS'⟩
        subst hd; rw [← hT']; exact .step hM' hS' hR
      apply hBuild _ rfl
      change ∃ tp' : TermProd _ _ _ _ _ (HList.lookup lid closedLoops).elem, _
      rw [hLk]
      exact ⟨tp, hM, rfl, matchesSeqN_to_dgnf g tp.seq hSeq⟩
    · rw [(closeLoops_lookup hLoops lid).1] at hM; cases hM

/--
**End-to-End DGNF Normalization Semantic Preservation (`normalize_sound`)**:
For any closed grammar `g` (including mutually recursive `fixRec`, `letIn`, `foldL`, `foldL1`)
accepted by `Typecheck.typecheck` and normalized by `DGNFNorm.normalize` into `dgnf`,
the normalized DGNF grammar accepts the exact same token language as `g`:
```
MatchesDGNF dgnf w ↔ MatchesG .nil g w
```
-/
theorem normalize_sound [DecidableEq Tok] [TokenName Tok] [Action arr]
    {α : Type} {g : Grammar arr Tok Payload [] α}
    {cg : CheckedGrammar arr Tok Payload α}
    {dgnf : DGNF arr Tok Payload α}
    (hTC : Typecheck.typecheck g = .ok cg)
    (hNorm : DGNFNorm.normalize cg = .ok dgnf)
    (w : List Tok) :
    MatchesDGNF dgnf w ↔ MatchesG .nil g w := by
  rcases typecheck_annChecked hTC with ⟨_, hAnn⟩
  unfold DGNFNorm.normalize at hNorm
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := DGNFNorm.norm initSt .nil cg.ann
  change (do
    let closedNTs ← DGNFNorm.closeNTs res.st.nts
    let closedLoops ← DGNFNorm.closeLoops res.st.loops
    Except.ok ({ ntSig := res.st.ntSig, loopSig := res.st.loopSig, start := res.val,
                 nts := closedNTs, loops := closedLoops } : DGNF arr Tok Payload α)) = .ok dgnf at hNorm
  cases hNTs : DGNFNorm.closeNTs res.st.nts with
  | error _ => simp [hNTs, bind, Except.bind] at hNorm
  | ok closedNTs =>
    simp only [hNTs, bind, Except.bind] at hNorm
    cases hLoops : DGNFNorm.closeLoops res.st.loops with
    | error _ => simp [hLoops] at hNorm
    | ok closedLoops =>
      simp only [hLoops, Except.ok.injEq] at hNorm
      subst hNorm
      have hInitSt : StateInv initSt (NTPred.empty []) (NTPred.empty []) :=
        { phEmpty := fun i => by cases i
          nullImpliesPh := fun i => by cases i
          ntPureNull := fun i => by cases i
          loopNoNull := fun i => by cases i }
      have hInitEnv : EnvSynInv initSt (NTPred.empty []) (NTPred.empty []) .nil .nil :=
        fun i => by cases i
      rcases norm_sound hAnn initSt (NTPred.empty []) (NTPred.empty []) .nil hInitSt hInitEnv with
        ⟨_, ph', _, hPost⟩
      have hEmptyValid : OracleValid ph' (Oracle.empty Tok res.st.ntSig) := fun _ _ => rfl
      have hSem := (hPost.sem (Oracle.empty Tok res.st.ntSig) hEmptyValid).2 .nil trivial (fun i => by cases i) w
      have hClosedIff : MatchesDGNF ⟨res.st.ntSig, res.st.loopSig, res.val, closedNTs, closedLoops⟩ w ↔
          MatchesOpen_NT res.st (Oracle.empty Tok res.st.ntSig) res.val w :=
        ⟨closed_NT_to_open hNTs hLoops, (open_to_closed hNTs hLoops).1 res.val w⟩
      exact hClosedIff.trans hSem

/--
**Full End-to-End Compilation Pipeline Soundness (`compile_pipeline_sound`)**:
Composing `normalize_sound` (`Grammar → DGNF`) with `fuse_sound` (`DGNF + CanonicalLexer → FusedGrammar`):
for any typechecked grammar `g`, normalized to `dgnf`, and fused with a canonical lexer `lex`,
the fused byte-level parser accepts a byte stream `bs` if and only if `lex` tokenizes `bs`
into a token stream `ts` accepted by the source grammar `g`.
-/
theorem compile_pipeline_sound [DecidableEq Tok] [TokenName Tok] [Action arr]
    {S α : Type} {g : Grammar arr Tok Payload [] α}
    {cg : CheckedGrammar arr Tok Payload α}
    {dgnf : DGNF arr Tok Payload α}
    (lex : CanonicalLexer arr S Tok Payload)
    (hTC : Typecheck.typecheck g = .ok cg)
    (hNorm : DGNFNorm.normalize cg = .ok dgnf)
    (bs : List UInt8) :
    MatchesFusedWithTrail (Fusion.fuse lex dgnf) bs ↔
    ∃ ts : List Tok, LexMatches lex bs ts ∧ MatchesG .nil g ts := by
  rw [fuse_sound lex dgnf bs]
  constructor
  · rintro ⟨ts, hLex, hDGNF⟩
    exact ⟨ts, hLex, (normalize_sound hTC hNorm ts).mp hDGNF⟩
  · rintro ⟨ts, hLex, hG⟩
    exact ⟨ts, hLex, (normalize_sound hTC hNorm ts).mpr hG⟩

end CloseAndEndToEnd
end Lasp
