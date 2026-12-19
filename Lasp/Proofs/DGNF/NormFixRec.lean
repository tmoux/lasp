import Lasp.Proofs.DGNF.NormPost
import Lasp.Proofs.DGNF.Elim
import Lasp.Proofs.DGNF.RecFix

/-!
# Lasp.Proofs.DGNF.NormFixRec

Standalone semantic soundness theorem (`norm_fixRec_sound`) for the mutually recursive
`.fixRec` case of `DGNFNorm.norm` under full unrestricted LL(1).
-/

namespace Lasp

section NormFixRecSection
variable {arr : Type → Type → Type} [Action arr] {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

theorem norm_fixRec_sound
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    {ctx recs : List Type} {α : Type}
    (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
    {idx : Idx recs α} {tps tps' : CtxTp Tok recs}
    (hRecTy : RecHasType (HList.append (unmarkGuarded tps) Γ) binds tps')
    (hEq : ctxTpEq tps tps' = true)
    (hGuard : allGuarded tps' = true)
    (sB : NormStep arr Tok Payload (DGNFNorm.allocPlaceholders st recs).st.ntSig
            (fun sig => HList (Idx sig) recs))
    {kB : Nat} {phB : NTPred sB.st.ntSig}
    (hB : NormRecPostData
      (DGNFNorm.allocPlaceholders st recs).st
      (allocPh st ph recs)
      (HList.append (unmarkGuarded tps) Γ)
      (HList.append (DGNFNorm.toFixEnv (DGNFNorm.allocPlaceholders st recs).val)
        (HList.map (EnvBind.rename (DGNFNorm.allocPlaceholders st recs).ren) env))
      binds sB kB phB) :
    let sP := DGNFNorm.allocPlaceholders st recs
    let alphas : HList (Idx sB.st.ntSig) recs := HList.map sB.ren sP.val
    let alphaIds := DGNFNorm.collectIds alphas
    let ntsCopied := DGNFNorm.copyRecDefs sB.st.nts alphas sB.val
    let pElim := DGNFNorm.eliminatePlaceholders ntsCopied sB.st.loops alphaIds
    let stElim : OpenState arr Tok Payload := ⟨sB.st.ntSig, sB.st.loopSig, pElim.1, pElim.2⟩
    NormPost st ph Γ env (.fixRec binds idx)
      ⟨stElim, Ren.comp sB.ren sP.ren, HList.lookup idx alphas⟩ := by
  intro sP alphas alphaIds ntsCopied pElim stElim
  let recEnv : NormEnv sP.st.ntSig (recs ++ ctx) :=
    HList.append (DGNFNorm.toFixEnv sP.val) (HList.map (EnvBind.rename sP.ren) env)
  -- Basic facts about `alphas`
  have hLookupAlpha : ∀ {β} (i : Idx recs β), HList.lookup i alphas = sB.ren (HList.lookup i sP.val) :=
    fun i => lookup_hlist_map sB.ren i sP.val
  have hAlphaPhB : ∀ {β} (i : Idx recs β), phB.get (HList.lookup i alphas) = true := by
    intro β i; rw [hLookupAlpha i, hB.phPres (HList.lookup i sP.val)]
    exact allocPh_val st ph recs i
  have hAlphaEmpty : ∀ {β} (i : Idx recs β), HList.lookup (HList.lookup i alphas) sB.st.nts = OpenNTDef.empty :=
    fun i => hB.hSt'.phEmpty (HList.lookup i alphas) (hAlphaPhB i)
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
  -- States & output predicate
  let stCopied := copiedState sB.st alphas sB.val
  let phOut : NTPred sB.st.ntSig := ⟨fun nid => if alphaIds.contains nid.toNat then false else phB.get nid⟩
  have hPhOutFalseOfPhB : ∀ {r} (nid : Idx sB.st.ntSig r), phB.get nid = false → phOut.get nid = false := by
    intro r nid hF
    dsimp only [phOut]
    split
    · rfl
    · exact hF
  have hBoundNotPh : ∀ {r} (i : Idx stCopied.ntSig r), alphaIds.contains i.toNat = true → phOut.get i = false := by
    intro r i hC; dsimp only [phOut]; rw [hC]; rfl
  have hCopiedConsNT : ∀ {r} (nid : Idx stCopied.ntSig r) (vp : VarProd stCopied.ntSig stCopied.loopSig arr r),
      vp ∈ (HList.lookup nid stCopied.nts).vars → vp.seq.consNotPh phOut := by
    intro r nid vp hM
    cases hC : alphaIds.contains nid.toNat with
    | false =>
      rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC] at hM
      exact NTSeq.consNotPh_mono hPhOutFalseOfPhB vp.seq (hB.hSt'.ntConsNotPh nid vp hM)
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
      cases hTy; dsimp only at hIdx; subst hIdx
      rw [copyRecDefs_lookup_alpha sB.st.nts alphas sB.val hDist hDisj i] at hM
      exact NTSeq.consNotPh_mono hPhOutFalseOfPhB vp.seq (hB.hSt'.ntConsNotPh (HList.lookup i sB.val) vp hM)
  have hCopiedConsLoop : ∀ {acc} (lid : Idx stCopied.loopSig acc)
      (vp : VarProd stCopied.ntSig stCopied.loopSig arr (HList.lookup lid stCopied.loops).elem),
      vp ∈ (HList.lookup lid stCopied.loops).vars → vp.seq.consNotPh phOut :=
    fun lid vp hM => NTSeq.consNotPh_mono hPhOutFalseOfPhB vp.seq (hB.hSt'.loopConsNotPh lid vp hM)
  have ⟨hElimConsNT, hElimConsLoop, hElimEmpty, _⟩ :=
    elimState_invs stCopied alphaIds phOut hCopiedConsNT hCopiedConsLoop
  have hStElim : StateInv stElim phOut := by
    refine { phEmpty := ?_, ntConsNotPh := hElimConsNT, loopConsNotPh := hElimConsLoop }
    intro r nid hP
    dsimp only [phOut] at hP
    cases hC : alphaIds.contains nid.toNat with
    | true => rw [hC] at hP; cases hP
    | false =>
      simp only [hC, Bool.false_eq_true, ↓reduceIte] at hP
      have hLkC : HList.lookup nid stCopied.nts = OpenNTDef.empty := by
        dsimp only [stCopied, copiedState]
        rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC]
        exact hB.hSt'.phEmpty nid hP
      exact hElimEmpty nid hLkC
  -- Assemble `NormPostData`
  refine ⟨recs.length + kB, phOut,
    { hShift := shiftRen_comp (allocPlaceholders_shift st recs) hB.hShift
      hSt' := hStElim
      phPres := fun nid => by
        dsimp only [phOut, Ren.comp]
        rw [hOldNotAlpha nid]
        exact (hB.phPres (sP.ren nid)).trans (allocPh_ren st ph recs nid)
      valNotPh := by
        dsimp only [phOut]
        have hIn : alphaIds.contains (HList.lookup idx alphas).toNat = true :=
          (mem_collectIds_iff alphas _).mpr ⟨α, idx, rfl⟩
        rw [hIn]; rfl
      sem := fun Φ' hV' => by
        have hElimIff : ∀ {r} (nid : Idx sB.st.ntSig r) w,
            MatchesOpen_NT stElim Φ' nid w ↔ MatchesOpen_NT stCopied Φ' nid w :=
          fun nid w => eliminatePlaceholders_NT_iff stCopied Φ' alphaIds phOut hV' hBoundNotPh
            hCopiedConsNT hCopiedConsLoop nid w
        have hPhiNoneI : ∀ {β} (i : Idx recs β), Φ'.get (HList.lookup i alphas) = none :=
          fun i => hV' _ (hBoundNotPh _ ((mem_collectIds_iff alphas _).mpr ⟨_, i, rfl⟩))
        have hPhiNoneBody : ∀ {β} (i : Idx recs β), Φ'.get (HList.lookup i sB.val) = none :=
          fun i => hV' (HList.lookup i sB.val) (hPhOutFalseOfPhB _ (hB.valNotPh i))
        have hOvValid : ∀ (Ls : ∀ {β}, Idx recs β → TokLang Tok),
            OracleValid phB (oracleOverride Φ' alphas Ls) := by
          intro Ls r nid hF
          cases hC : alphaIds.contains nid.toNat with
          | false =>
            rw [oracleOverride_other Φ' alphas Ls nid hC]
            exact hV' nid (by dsimp only [phOut]; rw [hC]; exact hF)
          | true =>
            rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
            rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
            cases hTy; dsimp only at hIdx; subst hIdx
            have hContra : true = false := (hAlphaPhB i).symm.trans hF
            cases hContra
        have hPullbackOv : ∀ (Ls : ∀ {β}, Idx recs β → TokLang Tok),
            ((oracleOverride Φ' alphas Ls).pullback sB.ren).pullback sP.ren =
            Φ'.pullback (Ren.comp sB.ren sP.ren) := by
          intro Ls; apply SigMap.ext; intro r nid
          exact oracleOverride_other Φ' alphas Ls (sB.ren (sP.ren nid)) (hOldNotAlpha nid)
        have hRecEnvSem : ∀ (Ls : ∀ {β}, Idx recs β → TokLang Tok) (ρ : LangEnv Tok ctx),
            EnvSemInv st (Φ'.pullback (Ren.comp sB.ren sP.ren)) ρ env →
            EnvSemInv sP.st ((oracleOverride Φ' alphas Ls).pullback sB.ren)
              (HList.append (buildLangEnv Ls Ren.id) ρ) recEnv := by
          intro Ls ρ hEnvSem β x
          cases hSp : idxSplit x with
          | inl i =>
            rw [lookup_append_inl x hSp (DGNFNorm.toFixEnv sP.val) _,
                lookup_append_inl x hSp (buildLangEnv Ls Ren.id) ρ,
                lookup_toFixEnv, lookup_buildLangEnv]
            simp only [Oracle.pullback, SigMap.pullback_get]
            rw [← hLookupAlpha i]
            exact oracleOverride_alpha Φ' alphas Ls hDist i
          | inr j =>
            rw [lookup_append_inr x hSp (DGNFNorm.toFixEnv sP.val) _,
                lookup_append_inr x hSp (buildLangEnv Ls Ren.id) ρ, lookup_hlist_map]
            have hJ := hEnvSem j
            cases hLk : HList.lookup j env with
            | envFix alpha =>
              rw [hLk] at hJ
              simp only [EnvBind.rename, Oracle.pullback, SigMap.pullback_get]
              rw [oracleOverride_other Φ' alphas Ls _ (hOldNotAlpha alpha)]
              exact hJ
            | envLet nid =>
              rw [hLk] at hJ
              intro w
              have hOldP := allocPlaceholders_old_nt_iff st recs ((oracleOverride Φ' alphas Ls).pullback sB.ren) nid w
              rw [hPullbackOv Ls] at hOldP
              exact hOldP.trans (hJ w)
        -- Fixed-point bootstrap
        let Ls_rec : ∀ {β}, Idx recs β → TokLang Tok :=
          fun i => MatchesOpen_NT stCopied Φ' (HList.lookup i alphas)
        let Φ_rec : Oracle Tok sB.st.ntSig := oracleOverride Φ' alphas Ls_rec
        have hSemB_rec := hB.sem Φ_rec (hOvValid Ls_rec)
        have hCopiedToRec : ∀ {r} (nid : Idx sB.st.ntSig r) w,
            MatchesOpen_NT stCopied Φ' nid w ↔ MatchesOpen_NT sB.st Φ_rec nid w := by
          intro r nid w
          exact ⟨(copied_to_orig sB.st Φ' alphas sB.val Ls_rec hDist hDisj hPhiNoneI
                  (fun i w' hBody' =>
                    copiedState_body_to_alpha sB.st Φ' alphas sB.val hDist hDisj i (hPhiNoneBody i)
                      ((orig_to_copied sB.st Φ' alphas sB.val hDist hAlphaEmpty).1 _ w' hBody'))).1 nid w,
                 (orig_to_copied sB.st Φ' alphas sB.val hDist hAlphaEmpty).1 nid w⟩
        refine ⟨fun nid w => ?_, fun ρ hSat hEnvSem w => ?_⟩
        · have hOldP := allocPlaceholders_old_nt_iff st recs (Φ_rec.pullback sB.ren) nid w
          rw [hPullbackOv Ls_rec] at hOldP
          exact (hElimIff _ w).trans ((hCopiedToRec _ w).trans ((hSemB_rec.1 (sP.ren nid) w).trans hOldP))
        · let Ls_lfp : ∀ {β}, Idx recs β → TokLang Tok := fun i => MatchesG ρ (.fixRec binds i)
          let Φ_lfp : Oracle Tok sB.st.ntSig := oracleOverride Φ' alphas Ls_lfp
          have hSemB_lfp := hB.sem Φ_lfp (hOvValid Ls_lfp)
          have hSatLfp : EnvSatisfies (HList.append (buildLangEnv Ls_lfp Ren.id) ρ)
              (HList.append (unmarkGuarded tps) Γ) :=
            envSatisfies_append
              (envSatisfies_buildFix Ls_lfp tps tps' hEq (fun j =>
                hasType_sound hSat (.fixRec hRecTy hEq hGuard)))
              hSat
          have hPostFixLfp : ∀ {β} (i : Idx recs β) w',
              MatchesOpen_NT sB.st Φ_lfp (HList.lookup i sB.val) w' → Ls_lfp i w' := by
            intro β i w' hM
            have hBody := (hSemB_lfp.2 _ hSatLfp (hRecEnvSem Ls_lfp ρ hEnvSem) i w').mp hM
            exact (matchesG_fixRec (ρ := ρ) (binds := binds) (idx := i) (w := w')).mpr hBody
          have hRecSubLfp : ∀ {β} (i : Idx recs β) w', Ls_rec i w' → Ls_lfp i w' := by
            intro β i w' hM
            have hInB := (copied_to_orig sB.st Φ' alphas sB.val Ls_lfp hDist hDisj hPhiNoneI hPostFixLfp).1 _ w' hM
            exact (matchesOpen_NT_empty_iff sB.st Φ_lfp (HList.lookup i alphas) (hAlphaEmpty i)
              (oracleOverride_alpha Φ' alphas Ls_lfp hDist i) w').mp hInB
          have hSatRec : EnvSatisfies (HList.append (buildLangEnv Ls_rec Ren.id) ρ)
              (HList.append (unmarkGuarded tps) Γ) :=
            envSatisfies_append
              (envSatisfies_buildFix Ls_rec tps tps' hEq (fun j =>
                langSatisfies_of_sub (hRecSubLfp j)
                  (hasType_sound hSat (.fixRec hRecTy hEq hGuard))))
              hSat
          have hStepToRec : ∀ (k : Nat) {β} (i : Idx recs β) w',
              MatchesGStep k ρ (.fixRec binds i) w' → Ls_rec i w' := by
            intro k
            induction k with
            | zero => intro _ _ _ h; exact False.elim h
            | succ n ih =>
              intro β i w' hStep
              have hLe : EnvLe
                  (HList.append (buildLangEnv (fun j => MatchesGStep n ρ (.fixRec binds j)) Ren.id) ρ)
                  (HList.append (buildLangEnv Ls_rec Ren.id) ρ) :=
                EnvLe.append (fun {γ} j x hx => by
                  rw [lookup_buildLangEnv] at hx ⊢; exact ih j x hx) (EnvLe.refl ρ)
              have hBodyG := matchesG_mono (lookupRecBind i binds) hLe ⟨n, hStep⟩
              have hBodyOpen := (hSemB_rec.2 _ hSatRec (hRecEnvSem Ls_rec ρ hEnvSem) i w').mpr hBodyG
              have hBodyCopied := (orig_to_copied sB.st Φ' alphas sB.val hDist hAlphaEmpty).1 _ w' hBodyOpen
              exact copiedState_body_to_alpha sB.st Φ' alphas sB.val hDist hDisj i (hPhiNoneBody i) hBodyCopied
          exact (hElimIff (HList.lookup idx alphas) w).trans
            ⟨hRecSubLfp idx w, fun ⟨k, hk⟩ => hStepToRec k idx w hk⟩ }⟩

end NormFixRecSection
end Lasp
