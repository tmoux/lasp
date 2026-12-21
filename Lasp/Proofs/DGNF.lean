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

End-to-end machine-checked formal verification for full unrestricted LL(1) DGNF normalization
and compilation:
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
    (st : OpenState arr Tok Payload) → (ph : NTPred st.ntSig) →
    (env : NormEnv st.ntSig ctx) →
    StateInv st ph → EnvSynInv st ph Γ env →
    NormPost st ph Γ env g (DGNFNorm.norm st env a)
  | _, Γ, _, _, _, .eps (v := v), st, ph, env, hSt, _ =>
    norm_eps_sound st ph Γ env v hSt
  | _, Γ, _, _, _, .tok (t := t), st, ph, env, hSt, _ =>
    norm_tok_sound st ph Γ env t hSt
  | _, Γ, _, _, _, .bot, st, ph, env, hSt, _ =>
    norm_bot_sound st ph Γ env hSt
  | _, Γ, _, _, _, .map (f := f) (a := a) hG, st, ph, env, hSt, hEnvSyn => by
    rcases norm_sound hG st ph env hSt hEnvSyn with ⟨_, _, h1⟩
    exact norm_map_sound st ph Γ env f _ (DGNFNorm.norm st env a) h1
  | _, Γ, _, _, _, .seq (a1 := a1) (a2 := a2) h1 h2 _, st, ph, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    cases hEmp : Tp.isEmptyType a1.tp || Tp.isEmptyType a2.tp with
    | true =>
      simp only [↓reduceIte]
      exact norm_seq_empty_sound st ph Γ env (annChecked_hasType h1) (annChecked_hasType h2) hEmp hSt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let s1 := DGNFNorm.norm st env a1
      rcases norm_sound h1 st ph env hSt hEnvSyn with ⟨_, ph1, hp1⟩
      let env1 := HList.map (EnvBind.rename s1.ren) env
      rcases norm_sound h2 s1.st ph1 env1 hp1.hSt' (envSynInv_lift hEnvSyn hp1) with ⟨_, _, hp2⟩
      exact norm_seq_nonempty_sound st ph Γ env s1 hp1 (DGNFNorm.norm s1.st env1 a2) hp2
  | _, Γ, _, _, _, .alt (a1 := a1) (a2 := a2) h1 h2 _, st, ph, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let s1 := DGNFNorm.norm st env a1
    rcases norm_sound h1 st ph env hSt hEnvSyn with ⟨_, ph1, hp1⟩
    let env1 := HList.map (EnvBind.rename s1.ren) env
    rcases norm_sound h2 s1.st ph1 env1 hp1.hSt' (envSynInv_lift hEnvSyn hp1) with ⟨_, _, hp2⟩
    exact norm_alt_sound st ph Γ env s1 hp1 (DGNFNorm.norm s1.st env1 a2) hp2
  | _, Γ, _, _, _, .var (i := idx), st, ph, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    have h := norm_var_sound st ph Γ env idx hSt hEnvSyn
    cases hLk : HList.lookup idx env <;> simpa [hLk] using h
  | _, Γ, _, _, _, .letIn (ag := ag) (ab := ab) hG hB, st, ph, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let s1 := DGNFNorm.norm st env ag
    rcases norm_sound hG st ph env hSt hEnvSyn with ⟨_, ph1, hp1⟩
    let env1 : NormEnv s1.st.ntSig (_ :: _) := .cons (.envLet s1.val) (HList.map (EnvBind.rename s1.ren) env)
    have hEnvSyn1 : EnvSynInv s1.st ph1 (.cons ag.tp Γ) env1 := by
      intro β idx
      cases idx with
      | here => exact hp1.valNotPh
      | there idx' => exact envSynInv_lift hEnvSyn hp1 idx'
    rcases norm_sound hB s1.st ph1 env1 hp1.hSt' hEnvSyn1 with ⟨_, _, hp2⟩
    exact norm_letIn_sound st ph Γ env (annChecked_hasType hG) s1 hp1 (DGNFNorm.norm s1.st env1 ab) hp2
  | _, Γ, _, _, _, .label (lbl := lbl) (a := a) hG, st, ph, env, hSt, hEnvSyn => by
    rcases norm_sound hG st ph env hSt hEnvSyn with ⟨_, _, hp1⟩
    exact norm_label_sound st ph Γ env lbl (DGNFNorm.norm st env a) hp1
  | _, Γ, _, _, _, .foldL (step := step) (init := initVal) (ab := ab) hB hSep, st, ph, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    cases hEmp : Tp.isEmptyType ab.tp with
    | true =>
      simp only [↓reduceIte]
      exact norm_foldL_empty_sound st ph Γ env step initVal (annChecked_hasType hB) hEmp hSt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases norm_sound hB st ph env hSt hEnvSyn with ⟨_, _, hp1⟩
      exact norm_foldL_nonempty_sound st ph Γ env step initVal (annChecked_hasType hB) hSep
        (DGNFNorm.norm st env ab) hp1
  | _, Γ, _, _, _, .foldL1 (step := step) (as_ := as_) (ab := ab) hS hB hSepB hSepS, st, ph, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    cases hEmpS : Tp.isEmptyType as_.tp with
    | true =>
      simp only [↓reduceIte]
      exact norm_foldL1_emptySeed_sound st ph Γ env step (annChecked_hasType hS) hEmpS hSt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hEmpB : Tp.isEmptyType ab.tp with
      | true =>
        simp only [↓reduceIte]
        rcases norm_sound hS st ph env hSt hEnvSyn with ⟨_, _, hp1⟩
        exact norm_foldL1_emptyBody_sound st ph Γ env step (annChecked_hasType hB) hEmpB (DGNFNorm.norm st env as_) hp1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let s1 := DGNFNorm.norm st env as_
        rcases norm_sound hS st ph env hSt hEnvSyn with ⟨_, ph1, hp1⟩
        let env1 := HList.map (EnvBind.rename s1.ren) env
        rcases norm_sound hB s1.st ph1 env1 hp1.hSt' (envSynInv_lift hEnvSyn hp1) with ⟨_, _, hp2⟩
        exact norm_foldL1_nonempty_sound st ph Γ env step (annChecked_hasType hS) (annChecked_hasType hB)
          hSepB hSepS s1 hp1 (DGNFNorm.norm s1.st env1 ab) hp2
  | _, Γ, _, _, _, .fixRec (recs := recs) (annBinds := annBinds) (tps := tps) (tps' := tps') hRec hEq hGuard,
      st, ph, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.norm]
    let sP := DGNFNorm.allocPlaceholders st recs
    let phP := allocPh st ph recs
    let recEnv : NormEnv sP.st.ntSig (recs ++ _) :=
      HList.append (DGNFNorm.toFixEnv sP.val) (HList.map (EnvBind.rename sP.ren) env)
    have hStP : StateInv sP.st phP := allocPlaceholders_stateInv hSt recs
    have hRecEnvSyn : EnvSynInv sP.st phP (HList.append (unmarkGuarded tps) Γ) recEnv := by
      intro β x
      cases hSp : idxSplit x with
      | inl i =>
        rw [lookup_append_inl x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_toFixEnv]
        exact allocPh_val st ph recs i
      | inr j =>
        rw [lookup_append_inr x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_hlist_map]
        have hJ := hEnvSyn j
        cases hLk : HList.lookup j env with
        | envFix alpha =>
          rw [hLk] at hJ
          exact (allocPh_ren st ph recs alpha).trans hJ
        | envLet nid =>
          rw [hLk] at hJ
          exact (allocPh_ren st ph recs nid).trans hJ
    rcases normRecBinds_sound hRec sP.st phP recEnv hStP hRecEnvSyn with ⟨_, _, hB⟩
    exact norm_fixRec_sound st ph Γ env (annRecChecked_hasType hRec) hEq hGuard
      (DGNFNorm.normRecBinds sP.st recEnv annBinds) hB

theorem normRecBinds_sound :
    {fullCtx : List Type} → {Γ : CtxTp Tok fullCtx} →
    {recs : List Type} → {binds : RecBinds arr Tok Payload fullCtx recs} →
    {annBinds : AnnRecBinds arr Tok Payload fullCtx recs} →
    {tps : CtxTp Tok recs} →
    AnnRecChecked Γ binds annBinds tps →
    (st : OpenState arr Tok Payload) → (ph : NTPred st.ntSig) →
    (env : NormEnv st.ntSig fullCtx) →
    StateInv st ph → EnvSynInv st ph Γ env →
    NormRecPost st ph Γ env binds (DGNFNorm.normRecBinds st env annBinds)
  | _, _, _, _, _, _, .nil, st, ph, _, hSt, _ =>
    ⟨0, ph,
      { hShift := shiftRen_id
        hSt' := hSt
        phPres := fun _ => rfl
        valNotPh := fun i => by cases i
        sem := fun _ _ => ⟨fun _ _ => Iff.rfl, fun _ _ _ {_} i => by cases i⟩ }⟩
  | _, Γ, _, _, _, _, .cons (a := a) (arest := arest) hG hRest, st, ph, env, hSt, hEnvSyn => by
    simp only [DGNFNorm.normRecBinds]
    let s1 := DGNFNorm.norm st env a
    rcases norm_sound hG st ph env hSt hEnvSyn with ⟨k1, ph1, h1⟩
    let env1 := HList.map (EnvBind.rename s1.ren) env
    let s2 := DGNFNorm.normRecBinds s1.st env1 arest
    rcases normRecBinds_sound hRest s1.st ph1 env1 h1.hSt' (envSynInv_lift hEnvSyn h1) with ⟨k2, ph2, h2⟩
    refine ⟨k1 + k2, ph2,
      { hShift := shiftRen_comp h1.hShift h2.hShift
        hSt' := h2.hSt'
        phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
        valNotPh := fun i => by
          cases i with
          | here => exact (h2.phPres s1.val).trans h1.valNotPh
          | there i' => exact h2.valNotPh i'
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

-- ---------------------------------------------------------------------------
-- 3. Semantic Preservation of `DGNF.compact` (`inlinePureEps` + `pruneUnreachable`)
-- ---------------------------------------------------------------------------

private def inlineNTs [Action arr] (g : DGNF arr Tok Payload α) :
    HList (ClosedNTDef g.ntSig g.loopSig arr Tok Payload) g.ntSig :=
  HList.map (fun d => { d with terms := d.terms.map fun tp => ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ }) g.nts

private def inlineLoops [Action arr] (g : DGNF arr Tok Payload α) :
    HList (ClosedLoopDef g.ntSig g.loopSig arr Tok Payload) g.loopSig :=
  HList.map (fun d => { d with terms := d.terms.map fun tp => ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ }) g.loops

private theorem inlineNTs_lookup [Action arr] (g : DGNF arr Tok Payload α)
    {r : Type} (nid : Idx g.ntSig r) :
    HList.lookup nid (inlineNTs g) =
      { (HList.lookup nid g.nts) with
        terms := (HList.lookup nid g.nts).terms.map fun tp => ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ } :=
  lookup_hlist_map _ nid g.nts

private theorem inlineLoops_lookup [Action arr] (g : DGNF arr Tok Payload α)
    {acc : Type} (lid : Idx g.loopSig acc) :
    HList.lookup lid (inlineLoops g) =
      { (HList.lookup lid g.loops) with
        terms := (HList.lookup lid g.loops).terms.map fun tp => ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ } :=
  lookup_hlist_map _ lid g.loops

mutual
private theorem inlinePureEps_NT_mp [Action arr] (g : DGNF arr Tok Payload α) :
    {r : Type} → {nid : Idx g.ntSig r} → {w : List Tok} →
    MatchesDGNF_NT ⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩ nid w →
    MatchesDGNF_NT g nid w
  | _, nid, _, .eps hE => by
    dsimp only at hE
    rw [inlineNTs_lookup] at hE
    exact .eps hE
  | _, nid, _, .term (tp := tp') hM hS =>
    have ihS := fun {s} (hEq : DGNF.inlinePureEpsSeq g.nts s = tp'.seq) => inlinePureEps_Seq_mp g hS hEq
    by
      dsimp only at hM
      rw [inlineNTs_lookup] at hM
      rcases List.mem_map.mp hM with ⟨tp, hTp, hTpEq⟩
      cases hTpEq
      exact .term (tp := tp) hTp (ihS rfl)

private theorem inlinePureEps_Loop_mp [Action arr] (g : DGNF arr Tok Payload α) :
    {acc : Type} → {lid : Idx g.loopSig acc} → {w : List Tok} →
    MatchesDGNF_Loop ⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩ lid w →
    MatchesDGNF_Loop g lid w
  | _, _, _, .nil => .nil
  | acc, lid, _, .step (tp := tp') (w1 := w1) hM hS hR =>
    have ihS := fun {s} (hEq : DGNF.inlinePureEpsSeq g.nts s = tp'.seq) => inlinePureEps_Seq_mp g hS hEq
    have ihR := inlinePureEps_Loop_mp g hR
    by
      have hLk := inlineLoops_lookup g lid
      have hGo : ∀ (d : ClosedLoopDef g.ntSig g.loopSig arr Tok Payload acc),
          d = { (HList.lookup lid g.loops) with
                terms := (HList.lookup lid g.loops).terms.map fun (tp : TermProd g.ntSig g.loopSig arr Tok Payload (HList.lookup lid g.loops).elem) =>
                  ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ } →
          ∀ (tp0 : TermProd g.ntSig g.loopSig arr Tok Payload d.elem),
            tp0 ∈ d.terms →
            (∀ {s : NTSeq g.ntSig g.loopSig arr (Payload tp0.tok) d.elem},
              DGNF.inlinePureEpsSeq g.nts s = tp0.seq → MatchesDGNF_Seq g s w1) →
            ∃ tp ∈ (HList.lookup lid g.loops).terms, tp.tok = tp0.tok ∧ MatchesDGNF_Seq g tp.seq w1 := by
        intro d hd tp0 hM0 ih0
        subst hd
        rcases List.mem_map.mp hM0 with ⟨tp, hTp, hTpEq⟩
        cases hTpEq
        exact ⟨tp, hTp, rfl, ih0 rfl⟩
      rcases hGo _ hLk tp' hM ihS with ⟨tp, hTp, hTokEq, hSeqG⟩
      rw [← hTokEq]
      exact .step hTp hSeqG ihR

private theorem inlinePureEps_Seq_mp [Action arr] (g : DGNF arr Tok Payload α) :
    {x y : Type} → {s' : NTSeq g.ntSig g.loopSig arr x y} → {w : List Tok} →
    MatchesDGNF_Seq ⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩ s' w →
    {s : NTSeq g.ntSig g.loopSig arr x y} →
    DGNF.inlinePureEpsSeq g.nts s = s' →
    MatchesDGNF_Seq g s w
  | _, _, _, _, .nil, s, hEq => by
    cases s with
    | nil => exact .nil
    | map _ _ => simp [DGNF.inlinePureEpsSeq] at hEq
    | loop _ _ => simp [DGNF.inlinePureEpsSeq] at hEq
    | cons nid _ =>
      simp only [DGNF.inlinePureEpsSeq] at hEq
      cases hT : (HList.lookup nid g.nts).terms with
      | nil => cases hE : (HList.lookup nid g.nts).eps <;> simp [hT, hE] at hEq
      | cons _ _ => simp [hT] at hEq
  | _, _, _, _, .map hR, s, hEq =>
    have ihR := fun {r0} (hr : DGNF.inlinePureEpsSeq g.nts r0 = _) => inlinePureEps_Seq_mp g hR hr
    by
      cases s with
      | nil => simp [DGNF.inlinePureEpsSeq] at hEq
      | map _ rest =>
        simp only [DGNF.inlinePureEpsSeq] at hEq
        cases hEq
        exact .map (ihR rfl)
      | loop _ _ => simp [DGNF.inlinePureEpsSeq] at hEq
      | cons nid rest =>
        simp only [DGNF.inlinePureEpsSeq] at hEq
        cases hT : (HList.lookup nid g.nts).terms with
        | nil =>
          cases hE : (HList.lookup nid g.nts).eps with
          | none => simp [hT, hE] at hEq
          | some e =>
            simp only [hT, hE] at hEq
            cases hEq
            have hEmpty : MatchesDGNF_NT g nid [] := .eps hE
            simpa using MatchesDGNF_Seq.cons hEmpty (ihR rfl)
        | cons _ _ => simp [hT] at hEq
  | _, _, _, _, .cons hN hR, s, hEq =>
    have ihN := inlinePureEps_NT_mp g hN
    have ihR := fun {r0} (hr : DGNF.inlinePureEpsSeq g.nts r0 = _) => inlinePureEps_Seq_mp g hR hr
    by
      cases s with
      | nil => simp [DGNF.inlinePureEpsSeq] at hEq
      | map _ _ => simp [DGNF.inlinePureEpsSeq] at hEq
      | loop _ _ => simp [DGNF.inlinePureEpsSeq] at hEq
      | cons nid rest =>
        simp only [DGNF.inlinePureEpsSeq] at hEq
        cases hT : (HList.lookup nid g.nts).terms with
        | nil =>
          cases hE : (HList.lookup nid g.nts).eps with
          | none =>
            simp only [hT, hE] at hEq
            cases hEq
            exact .cons ihN (ihR rfl)
          | some _ => simp [hT, hE] at hEq
        | cons _ _ =>
          simp only [hT] at hEq
          cases hEq
          exact .cons ihN (ihR rfl)
  | _, _, _, _, .loop hL hR, s, hEq =>
    have ihL := inlinePureEps_Loop_mp g hL
    have ihR := fun {r0} (hr : DGNF.inlinePureEpsSeq g.nts r0 = _) => inlinePureEps_Seq_mp g hR hr
    by
      cases s with
      | nil => simp [DGNF.inlinePureEpsSeq] at hEq
      | map _ _ => simp [DGNF.inlinePureEpsSeq] at hEq
      | cons nid _ =>
        simp only [DGNF.inlinePureEpsSeq] at hEq
        cases hT : (HList.lookup nid g.nts).terms with
        | nil => cases hE : (HList.lookup nid g.nts).eps <;> simp [hT, hE] at hEq
        | cons _ _ => simp [hT] at hEq
      | loop lid rest =>
        simp only [DGNF.inlinePureEpsSeq] at hEq
        cases hEq
        exact .loop ihL (ihR rfl)
end

mutual
private theorem inlinePureEps_NT_mpr [Action arr] (g : DGNF arr Tok Payload α) :
    {r : Type} → {nid : Idx g.ntSig r} → {w : List Tok} →
    MatchesDGNF_NT g nid w →
    MatchesDGNF_NT ⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩ nid w
  | _, nid, _, .eps hE =>
    .eps (by dsimp only; rw [inlineNTs_lookup]; exact hE)
  | _, nid, _, .term (tp := tp) hM hS =>
    MatchesDGNF_NT.term (g := ⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩)
      (tp := ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩)
      (by rw [inlineNTs_lookup]; exact List.mem_map.mpr ⟨tp, hM, rfl⟩)
      (inlinePureEps_Seq_mpr g hS)

private theorem inlinePureEps_Loop_mpr [Action arr] (g : DGNF arr Tok Payload α) :
    {acc : Type} → {lid : Idx g.loopSig acc} → {w : List Tok} →
    MatchesDGNF_Loop g lid w →
    MatchesDGNF_Loop ⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩ lid w
  | _, _, _, .nil => .nil
  | acc, lid, _, .step (tp := tp) (w1 := w1) (w2 := w2) hM hS hR =>
    have ihS := inlinePureEps_Seq_mpr g hS
    have ihR := inlinePureEps_Loop_mpr g hR
    by
      have hLk := inlineLoops_lookup g lid
      have hBuild : ∀ (d : ClosedLoopDef g.ntSig g.loopSig arr Tok Payload acc),
          HList.lookup lid (inlineLoops g) = d →
          (∃ tp0 : TermProd g.ntSig g.loopSig arr Tok Payload d.elem,
            tp0 ∈ d.terms ∧ tp0.tok = tp.tok ∧
            MatchesDGNF_Seq ⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩ tp0.seq w1) →
          MatchesDGNF_Loop ⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩ lid ((tp.tok :: w1) ++ w2) := by
        intro d hD ⟨tp0, hM0, hTok0, hS0⟩
        rw [← hTok0]
        change HList.lookup lid (⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩ : DGNF arr Tok Payload α).loops = d at hD
        subst hD
        exact .step hM0 hS0 ihR
      apply hBuild _ rfl
      rw [hLk]
      exact ⟨⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩, List.mem_map.mpr ⟨tp, hM, rfl⟩, rfl, ihS⟩

private theorem inlinePureEps_Seq_mpr [Action arr] (g : DGNF arr Tok Payload α) :
    {x y : Type} → {s : NTSeq g.ntSig g.loopSig arr x y} → {w : List Tok} →
    MatchesDGNF_Seq g s w →
    MatchesDGNF_Seq ⟨g.ntSig, g.loopSig, g.start, inlineNTs g, inlineLoops g⟩ (DGNF.inlinePureEpsSeq g.nts s) w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .map h => .map (inlinePureEps_Seq_mpr g h)
  | _, _, _, _, .loop hL hR =>
    .loop (inlinePureEps_Loop_mpr g hL) (inlinePureEps_Seq_mpr g hR)
  | _, _, .cons nid rest, _, .cons (w1 := w1) (w2 := w2) hN hR =>
    have ihN := inlinePureEps_NT_mpr g hN
    have ihR := inlinePureEps_Seq_mpr g hR
    by
      simp only [DGNF.inlinePureEpsSeq]
      cases hT : (HList.lookup nid g.nts).terms with
      | nil =>
        cases hE : (HList.lookup nid g.nts).eps with
        | none => exact .cons ihN ihR
        | some e =>
          cases hN with
          | eps _ =>
            simp only [List.nil_append]
            exact MatchesDGNF_Seq.map (f := Action.actPair Action.actId (Action.actConst e)) ihR
          | term hMem _ => rw [hT] at hMem; cases hMem
      | cons _ _ => exact .cons ihN ihR
end

theorem inlinePureEps_sound [Action arr] (g : DGNF arr Tok Payload α) (w : List Tok) :
    MatchesDGNF (DGNF.inlinePureEps g) w ↔ MatchesDGNF g w :=
  ⟨inlinePureEps_NT_mp g, inlinePureEps_NT_mpr g⟩

private theorem projectTerms_mem_mpr {ns ns' ls ls' : List Type} {r : Type}
    {pNT : ∀ {x}, Idx ns x → Option (Idx ns' x)}
    {pLoop : ∀ {a}, Idx ls a → Option (Idx ls' a)}
    {ts : List (TermProd ns ls arr Tok Payload r)}
    {ts' : List (TermProd ns' ls' arr Tok Payload r)}
    (h : DGNF.projectTerms pNT pLoop ts = some ts')
    {tp : TermProd ns ls arr Tok Payload r} (hMem : tp ∈ ts) :
    ∃ tp' ∈ ts', tp.project pNT pLoop = some tp' := by
  induction ts generalizing ts' with
  | nil => cases hMem
  | cons tp0 rest ih =>
    simp only [DGNF.projectTerms] at h
    cases hTp : tp0.project pNT pLoop with
    | none => simp [hTp] at h
    | some tp0' =>
      cases hR : DGNF.projectTerms pNT pLoop rest with
      | none => simp [hTp, hR] at h
      | some rest' =>
        simp [hTp, hR] at h
        subst h
        cases hMem with
        | head => exact ⟨tp0', List.Mem.head _, hTp⟩
        | tail _ hT =>
          rcases ih hR hT with ⟨tp', hM', hP'⟩
          exact ⟨tp', List.Mem.tail _ hM', hP'⟩

private theorem ntSeq_project_rename_embed
    {ns ls : List Type} (subNT : DGNF.SubSig ns) (subLoop : DGNF.SubSig ls) :
    {x y : Type} → (s : NTSeq ns ls arr x y) → (s' : NTSeq subNT.kept subLoop.kept arr x y) →
    s.project subNT.proj subLoop.proj = some s' →
    s'.rename subNT.embed subLoop.embed = s
  | _, _, .nil, _, hP => by
    simp only [NTSeq.project, Option.some.injEq] at hP; subst hP; rfl
  | _, _, .map _ rest, _, hP => by
    simp only [NTSeq.project] at hP
    cases hR : rest.project subNT.proj subLoop.proj with
    | none => simp [hR] at hP
    | some rest' =>
      simp [hR] at hP; subst hP
      exact congrArg (NTSeq.map _) (ntSeq_project_rename_embed subNT subLoop rest rest' hR)
  | _, _, .cons nid rest, _, hP => by
    simp only [NTSeq.project] at hP
    cases hN : subNT.proj nid with
    | none => simp [hN] at hP
    | some nid' =>
      cases hR : rest.project subNT.proj subLoop.proj with
      | none => simp [hN, hR] at hP
      | some rest' =>
        simp [hN, hR] at hP; subst hP
        simp only [NTSeq.rename, subNT.embed_proj nid nid' hN,
          ntSeq_project_rename_embed subNT subLoop rest rest' hR]
  | _, _, .loop lid rest, _, hP => by
    simp only [NTSeq.project] at hP
    cases hL : subLoop.proj lid with
    | none => simp [hL] at hP
    | some lid' =>
      cases hR : rest.project subNT.proj subLoop.proj with
      | none => simp [hL, hR] at hP
      | some rest' =>
        simp [hL, hR] at hP; subst hP
        simp only [NTSeq.rename, subLoop.embed_proj lid lid' hL,
          ntSeq_project_rename_embed subNT subLoop rest rest' hR]

mutual
private theorem prune_subSig_fwd_NT
    {α : Type} (g : DGNF arr Tok Payload α)
    (subNT : DGNF.SubSig g.ntSig) (subLoop : DGNF.SubSig g.loopSig)
    (start' : Idx subNT.kept α)
    (nts' : HList (ClosedNTDef subNT.kept subLoop.kept arr Tok Payload) subNT.kept)
    (loops' : HList (ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload) subLoop.kept)
    (hNTDef : ∀ {r} (nid' : Idx subNT.kept r),
      DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts) =
        some (HList.lookup nid' nts'))
    (hLoopDef : ∀ {acc} (lid' : Idx subLoop.kept acc),
      DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops) =
        some (HList.lookup lid' loops')) :
    {r : Type} → {nid' : Idx subNT.kept r} → {w : List Tok} →
    MatchesDGNF_NT ⟨subNT.kept, subLoop.kept, start', nts', loops'⟩ nid' w →
    MatchesDGNF_NT g (subNT.embed nid') w
  | _, nid', _, .eps hE => by
    have hd := hNTDef nid'
    unfold DGNF.projectNTDef at hd
    cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts).terms with
    | none => simp [hT] at hd
    | some ts' =>
      simp [hT] at hd
      change (HList.lookup nid' nts').eps = some _ at hE
      rw [← hd] at hE
      exact .eps hE
  | _, nid', _, .term (tp := tp') hM hS =>
    have ihS := prune_subSig_fwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hS
    by
      have hd := hNTDef nid'
      unfold DGNF.projectNTDef at hd
      cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts).terms with
      | none => simp [hT] at hd
      | some ts' =>
        simp [hT] at hd
        change tp' ∈ (HList.lookup nid' nts').terms at hM
        rw [← hd] at hM
        rcases projectTerms_mem_mp hT hM with ⟨tp, hTp, hP⟩
        unfold TermProd.project at hP
        cases hSeq : tp.seq.project subNT.proj subLoop.proj with
        | none => simp [hSeq] at hP
        | some s' =>
          simp [hSeq] at hP
          subst hP
          rw [ntSeq_project_rename_embed subNT subLoop tp.seq s' hSeq] at ihS
          exact .term hTp ihS

private theorem prune_subSig_fwd_Loop
    {α : Type} (g : DGNF arr Tok Payload α)
    (subNT : DGNF.SubSig g.ntSig) (subLoop : DGNF.SubSig g.loopSig)
    (start' : Idx subNT.kept α)
    (nts' : HList (ClosedNTDef subNT.kept subLoop.kept arr Tok Payload) subNT.kept)
    (loops' : HList (ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload) subLoop.kept)
    (hNTDef : ∀ {r} (nid' : Idx subNT.kept r),
      DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts) =
        some (HList.lookup nid' nts'))
    (hLoopDef : ∀ {acc} (lid' : Idx subLoop.kept acc),
      DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops) =
        some (HList.lookup lid' loops')) :
    {acc : Type} → {lid' : Idx subLoop.kept acc} → {w : List Tok} →
    MatchesDGNF_Loop ⟨subNT.kept, subLoop.kept, start', nts', loops'⟩ lid' w →
    MatchesDGNF_Loop g (subLoop.embed lid') w
  | _, _, _, .nil => .nil
  | acc, lid', _, .step (tp := tp') (w1 := w1) hM hS hR =>
    have ihS := prune_subSig_fwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hS
    have ihR := prune_subSig_fwd_Loop g subNT subLoop start' nts' loops' hNTDef hLoopDef hR
    by
      have hd := hLoopDef lid'
      unfold DGNF.projectLoopDef at hd
      cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops).terms with
      | none => simp [hT] at hd
      | some ts' =>
        simp [hT] at hd
        have hGo : ∀ (d : ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload acc),
            d = { label := (HList.lookup (subLoop.embed lid') g.loops).label
                  elem := (HList.lookup (subLoop.embed lid') g.loops).elem
                  step := (HList.lookup (subLoop.embed lid') g.loops).step
                  terms := ts' } →
            ∀ (tp0 : TermProd subNT.kept subLoop.kept arr Tok Payload d.elem),
              tp0 ∈ d.terms →
              MatchesDGNF_Seq g (tp0.seq.rename subNT.embed subLoop.embed) w1 →
              ∃ tp ∈ (HList.lookup (subLoop.embed lid') g.loops).terms,
                tp.tok = tp0.tok ∧ MatchesDGNF_Seq g tp.seq w1 := by
          intro d hEqD tp0 hM0 hSeqRen
          subst hEqD
          rcases projectTerms_mem_mp hT hM0 with ⟨tp, hTp, hP⟩
          unfold TermProd.project at hP
          cases hSeq : tp.seq.project subNT.proj subLoop.proj with
          | none => simp [hSeq] at hP
          | some s' =>
            simp [hSeq] at hP
            subst hP
            rw [ntSeq_project_rename_embed subNT subLoop tp.seq s' hSeq] at hSeqRen
            exact ⟨tp, hTp, rfl, hSeqRen⟩
        rcases hGo (HList.lookup lid' loops') hd.symm tp' hM ihS with ⟨tp, hTp, hTokEq, hSeqG⟩
        rw [← hTokEq]
        exact .step hTp hSeqG ihR

private theorem prune_subSig_fwd_Seq
    {α : Type} (g : DGNF arr Tok Payload α)
    (subNT : DGNF.SubSig g.ntSig) (subLoop : DGNF.SubSig g.loopSig)
    (start' : Idx subNT.kept α)
    (nts' : HList (ClosedNTDef subNT.kept subLoop.kept arr Tok Payload) subNT.kept)
    (loops' : HList (ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload) subLoop.kept)
    (hNTDef : ∀ {r} (nid' : Idx subNT.kept r),
      DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts) =
        some (HList.lookup nid' nts'))
    (hLoopDef : ∀ {acc} (lid' : Idx subLoop.kept acc),
      DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops) =
        some (HList.lookup lid' loops')) :
    {x y : Type} → {s' : NTSeq subNT.kept subLoop.kept arr x y} → {w : List Tok} →
    MatchesDGNF_Seq ⟨subNT.kept, subLoop.kept, start', nts', loops'⟩ s' w →
    MatchesDGNF_Seq g (s'.rename subNT.embed subLoop.embed) w
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .map hS => .map (prune_subSig_fwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hS)
  | _, _, _, _, .cons hNT hRest =>
    .cons
      (prune_subSig_fwd_NT g subNT subLoop start' nts' loops' hNTDef hLoopDef hNT)
      (prune_subSig_fwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hRest)
  | _, _, _, _, .loop hLp hRest =>
    .loop
      (prune_subSig_fwd_Loop g subNT subLoop start' nts' loops' hNTDef hLoopDef hLp)
      (prune_subSig_fwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hRest)
end

mutual
private theorem prune_subSig_bwd_NT
    {α : Type} (g : DGNF arr Tok Payload α)
    (subNT : DGNF.SubSig g.ntSig) (subLoop : DGNF.SubSig g.loopSig)
    (start' : Idx subNT.kept α)
    (nts' : HList (ClosedNTDef subNT.kept subLoop.kept arr Tok Payload) subNT.kept)
    (loops' : HList (ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload) subLoop.kept)
    (hNTDef : ∀ {r} (nid' : Idx subNT.kept r),
      DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts) =
        some (HList.lookup nid' nts'))
    (hLoopDef : ∀ {acc} (lid' : Idx subLoop.kept acc),
      DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops) =
        some (HList.lookup lid' loops')) :
    {r : Type} → {nid : Idx g.ntSig r} → {w : List Tok} →
    MatchesDGNF_NT g nid w →
    ∀ (nid' : Idx subNT.kept r), subNT.embed nid' = nid →
    MatchesDGNF_NT ⟨subNT.kept, subLoop.kept, start', nts', loops'⟩ nid' w
  | _, _, _, .eps hE => fun nid' hEq => by
    subst hEq
    have hd := hNTDef nid'
    unfold DGNF.projectNTDef at hd
    cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts).terms with
    | none => simp [hT] at hd
    | some ts' =>
      simp [hT] at hd
      exact .eps (by change (HList.lookup nid' nts').eps = some _; rw [← hd]; exact hE)
  | _, _, _, .term (tp := tp) hM hS =>
    have ihS := prune_subSig_bwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hS
    fun nid' hEq => by
      subst hEq
      have hd := hNTDef nid'
      unfold DGNF.projectNTDef at hd
      cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts).terms with
      | none => simp [hT] at hd
      | some ts' =>
        simp [hT] at hd
        rcases projectTerms_mem_mpr hT hM with ⟨tp', hTp', hP⟩
        unfold TermProd.project at hP
        cases hSeq : tp.seq.project subNT.proj subLoop.proj with
        | none => simp [hSeq] at hP
        | some s' =>
          simp [hSeq] at hP
          subst hP
          exact .term (tp := ⟨tp.tok, s'⟩)
            (by change _ ∈ (HList.lookup nid' nts').terms; rw [← hd]; exact hTp')
            (ihS s' hSeq)

private theorem prune_subSig_bwd_Loop
    {α : Type} (g : DGNF arr Tok Payload α)
    (subNT : DGNF.SubSig g.ntSig) (subLoop : DGNF.SubSig g.loopSig)
    (start' : Idx subNT.kept α)
    (nts' : HList (ClosedNTDef subNT.kept subLoop.kept arr Tok Payload) subNT.kept)
    (loops' : HList (ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload) subLoop.kept)
    (hNTDef : ∀ {r} (nid' : Idx subNT.kept r),
      DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts) =
        some (HList.lookup nid' nts'))
    (hLoopDef : ∀ {acc} (lid' : Idx subLoop.kept acc),
      DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops) =
        some (HList.lookup lid' loops')) :
    {acc : Type} → {lid : Idx g.loopSig acc} → {w : List Tok} →
    MatchesDGNF_Loop g lid w →
    ∀ (lid' : Idx subLoop.kept acc), subLoop.embed lid' = lid →
    MatchesDGNF_Loop ⟨subNT.kept, subLoop.kept, start', nts', loops'⟩ lid' w
  | _, _, _, .nil => fun _ _ => .nil
  | acc, _, _, .step (tp := tp) (w1 := w1) (w2 := w2) hM hS hR =>
    have ihS := prune_subSig_bwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hS
    have ihR := prune_subSig_bwd_Loop g subNT subLoop start' nts' loops' hNTDef hLoopDef hR
    fun lid' hEq => by
      subst hEq
      have hd := hLoopDef lid'
      unfold DGNF.projectLoopDef at hd
      cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops).terms with
      | none => simp [hT] at hd
      | some ts' =>
        simp [hT] at hd
        rcases projectTerms_mem_mpr hT hM with ⟨tp', hTp', hP⟩
        unfold TermProd.project at hP
        cases hSeq : tp.seq.project subNT.proj subLoop.proj with
        | none => simp [hSeq] at hP
        | some s' =>
          simp [hSeq] at hP
          subst hP
          have hBuild : ∀ (d : ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload acc),
              HList.lookup lid' loops' = d →
              (∃ tp0 : TermProd subNT.kept subLoop.kept arr Tok Payload d.elem,
                tp0 ∈ d.terms ∧ tp0.tok = tp.tok ∧
                MatchesDGNF_Seq ⟨subNT.kept, subLoop.kept, start', nts', loops'⟩ tp0.seq w1) →
              MatchesDGNF_Loop ⟨subNT.kept, subLoop.kept, start', nts', loops'⟩ lid' ((tp.tok :: w1) ++ w2) := by
            intro d hD ⟨tp0, hM0, hTok0, hS0⟩
            rw [← hTok0]
            change HList.lookup lid' (⟨subNT.kept, subLoop.kept, start', nts', loops'⟩ : DGNF arr Tok Payload α).loops = d at hD
            subst hD
            exact .step hM0 hS0 (ihR lid' rfl)
          apply hBuild _ rfl
          rw [← hd]
          exact ⟨⟨tp.tok, s'⟩, hTp', rfl, ihS s' hSeq⟩

private theorem prune_subSig_bwd_Seq
    {α : Type} (g : DGNF arr Tok Payload α)
    (subNT : DGNF.SubSig g.ntSig) (subLoop : DGNF.SubSig g.loopSig)
    (start' : Idx subNT.kept α)
    (nts' : HList (ClosedNTDef subNT.kept subLoop.kept arr Tok Payload) subNT.kept)
    (loops' : HList (ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload) subLoop.kept)
    (hNTDef : ∀ {r} (nid' : Idx subNT.kept r),
      DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts) =
        some (HList.lookup nid' nts'))
    (hLoopDef : ∀ {acc} (lid' : Idx subLoop.kept acc),
      DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops) =
        some (HList.lookup lid' loops')) :
    {x y : Type} → {s : NTSeq g.ntSig g.loopSig arr x y} → {w : List Tok} →
    MatchesDGNF_Seq g s w →
    ∀ (s' : NTSeq subNT.kept subLoop.kept arr x y),
    s.project subNT.proj subLoop.proj = some s' →
    MatchesDGNF_Seq ⟨subNT.kept, subLoop.kept, start', nts', loops'⟩ s' w
  | _, _, _, _, .nil => fun _ hP => by
    simp only [NTSeq.project, Option.some.injEq] at hP; subst hP; exact .nil
  | _, _, .map _ rest, _, .map hS =>
    have ihS := prune_subSig_bwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hS
    fun _ hP => by
      simp only [NTSeq.project] at hP
      cases hR : rest.project subNT.proj subLoop.proj with
      | none => simp [hR] at hP
      | some rest' =>
        simp [hR] at hP; subst hP
        exact .map (ihS rest' hR)
  | _, _, .cons nid rest, _, .cons hNT hRest =>
    have ihNT := prune_subSig_bwd_NT g subNT subLoop start' nts' loops' hNTDef hLoopDef hNT
    have ihRest := prune_subSig_bwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hRest
    fun _ hP => by
      simp only [NTSeq.project] at hP
      cases hN : subNT.proj nid with
      | none => simp [hN] at hP
      | some nid' =>
        cases hR : rest.project subNT.proj subLoop.proj with
        | none => simp [hN, hR] at hP
        | some rest' =>
          simp [hN, hR] at hP; subst hP
          exact .cons (ihNT nid' (subNT.embed_proj nid nid' hN)) (ihRest rest' hR)
  | _, _, .loop lid rest, _, .loop hLp hRest =>
    have ihLp := prune_subSig_bwd_Loop g subNT subLoop start' nts' loops' hNTDef hLoopDef hLp
    have ihRest := prune_subSig_bwd_Seq g subNT subLoop start' nts' loops' hNTDef hLoopDef hRest
    fun _ hP => by
      simp only [NTSeq.project] at hP
      cases hL : subLoop.proj lid with
      | none => simp [hL] at hP
      | some lid' =>
        cases hR : rest.project subNT.proj subLoop.proj with
        | none => simp [hL, hR] at hP
        | some rest' =>
          simp [hL, hR] at hP; subst hP
          exact .loop (ihLp lid' (subLoop.embed_proj lid lid' hL)) (ihRest rest' hR)
end

/-- Semantic preservation of `DGNF.pruneUnreachable`: dead NT & loop pruning preserves
    the exact token language of any closed `DGNF` grammar. -/
theorem pruneUnreachable_sound (g : DGNF arr Tok Payload α) (w : List Tok) :
    MatchesDGNF (DGNF.pruneUnreachable g) w ↔ MatchesDGNF g w := by
  unfold DGNF.pruneUnreachable
  let subNT := DGNF.SubSig.ofMask g.ntSig (DGNF.computeReachable g).1
  let subLoop := DGNF.SubSig.ofMask g.loopSig (DGNF.computeReachable g).2
  change MatchesDGNF ((do
    let start' ← subNT.proj g.start
    let nts' ← DGNF.buildHListOption subNT.kept (fun i =>
      DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed i) g.nts))
    let loops' ← DGNF.buildHListOption subLoop.kept (fun i =>
      DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed i) g.loops))
    return ({ ntSig := subNT.kept, loopSig := subLoop.kept, start := start', nts := nts', loops := loops' } : DGNF arr Tok Payload α)).getD g) w ↔ _
  cases hStart : subNT.proj g.start with
  | none => simp only [bind, Option.bind, Option.getD]
  | some start' =>
    cases hNTs : DGNF.buildHListOption subNT.kept (fun i =>
        DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed i) g.nts)) with
    | none => simp only [bind, Option.bind, Option.getD]
    | some nts' =>
      cases hLoops : DGNF.buildHListOption subLoop.kept (fun i =>
          DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed i) g.loops)) with
      | none => simp only [bind, Option.bind, Option.getD]
      | some loops' =>
        simp only [bind, Option.bind, pure, Option.getD, MatchesDGNF]
        have hNTDef : ∀ {r} (nid' : Idx subNT.kept r),
            DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts) =
              some (HList.lookup nid' nts') := fun nid' => lookup_buildHListOption hNTs nid'
        have hLoopDef : ∀ {acc} (lid' : Idx subLoop.kept acc),
            DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops) =
              some (HList.lookup lid' loops') := fun lid' => lookup_buildHListOption hLoops lid'
        have hEmb := subNT.embed_proj g.start start' hStart
        constructor
        · intro h
          rw [← hEmb]
          exact prune_subSig_fwd_NT g subNT subLoop start' nts' loops' hNTDef hLoopDef h
        · intro h
          exact prune_subSig_bwd_NT g subNT subLoop start' nts' loops' hNTDef hLoopDef h start' hEmb

/-- Semantic preservation of `DGNF.compact` (pure-ε inlining + dead NT/loop pruning). -/
theorem compact_sound [Action arr] (g : DGNF arr Tok Payload α) (w : List Tok) :
    MatchesDGNF (DGNF.compact g) w ↔ MatchesDGNF g w :=
  (pruneUnreachable_sound (DGNF.inlinePureEps g) w).trans (inlinePureEps_sound g w)

/--
**End-to-End DGNF Normalization Semantic Preservation (`normalize_sound`)**:
For any closed, typechecked grammar `cg` (under full unrestricted LL(1), including
nullable-left `seq`, mutually recursive `fixRec`, `letIn`, `foldL`, `foldL1`), the total
compacting normalizer `DGNFNorm.normalize cg` produces a closed, compacted DGNF grammar
accepting the exact same token language as `cg.raw`:
```
MatchesDGNF (DGNFNorm.normalize cg) w ↔ MatchesG .nil cg.raw w
```
-/
theorem normalize_sound [DecidableEq Tok] [Action arr]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) (w : List Tok) :
    MatchesDGNF (DGNFNorm.normalize cg) w ↔ MatchesG .nil cg.raw w := by
  rw [DGNFNorm.normalize, compact_sound]
  unfold DGNFNorm.normalizeRaw
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := DGNFNorm.norm initSt .nil cg.ann
  have hInitSt : StateInv initSt (NTPred.empty []) :=
    { phEmpty := fun i => by cases i
      ntConsNotPh := fun i => by cases i
      loopConsNotPh := fun l => by cases l }
  have hInitEnv : EnvSynInv initSt (NTPred.empty []) .nil .nil :=
    fun i => by cases i
  rcases norm_sound cg.hAnn initSt (NTPred.empty []) .nil hInitSt hInitEnv with
    ⟨_, ph', hPost⟩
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
