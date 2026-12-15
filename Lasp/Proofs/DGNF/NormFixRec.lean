import Lasp.Proofs.DGNF.NormPost
import Lasp.Proofs.DGNF.Elim
import Lasp.Proofs.DGNF.RecFix

/-!
# Lasp.Proofs.DGNF.NormFixRec

Standalone soundness theorem (`norm_fixRec_sound`) for the mutually recursive
`.fixRec` case of `DGNFNorm.norm`, taking the recursive body normalization step
`sB` and its `NormRecPostData` as abstract parameters.
-/

namespace Lasp

section NormFixRecSection
variable {arr : Type → Type → Type} [Action arr] {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

theorem norm_fixRec_sound
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx recs : List Type} {α : Type}
    (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {binds : RecBinds arr Tok Payload (recs ++ ctx) recs}
    {idx : Idx recs α} {tps tps' : CtxTp Tok recs}
    (hRecTy : RecHasType (HList.append (unmarkGuarded tps) Γ) binds tps')
    (hEq : ctxTpEq tps tps' = true)
    (hGuard : allGuarded tps' = true)
    (sB : NormStep arr Tok Payload (DGNFNorm.allocPlaceholders st recs).st.ntSig
            (fun sig => HList (Idx sig) recs))
    {kB : Nat} {phB nlB : NTPred sB.st.ntSig}
    (hB : NormRecPostData
      (DGNFNorm.allocPlaceholders st recs).st
      (allocPh st ph recs)
      (allocNull st nl tps')
      (HList.append (unmarkGuarded tps) Γ)
      (HList.append (DGNFNorm.toFixEnv (DGNFNorm.allocPlaceholders st recs).val)
        (HList.map (EnvBind.rename (DGNFNorm.allocPlaceholders st recs).ren) env))
      binds tps' sB kB phB nlB) :
    let sP := DGNFNorm.allocPlaceholders st recs
    let alphas : HList (Idx sB.st.ntSig) recs := HList.map sB.ren sP.val
    let alphaIds := DGNFNorm.collectIds alphas
    let ntsCopied := DGNFNorm.copyRecDefs sB.st.nts alphas sB.val
    let pElim := DGNFNorm.eliminatePlaceholders ntsCopied sB.st.loops alphaIds
    let stElim : OpenState arr Tok Payload := ⟨sB.st.ntSig, sB.st.loopSig, pElim.1, pElim.2⟩
    NormPost st ph nl Γ env (.fixRec binds idx) (CtxTp.lookup idx tps')
      ⟨stElim, Ren.comp sB.ren sP.ren, HList.lookup idx alphas⟩ := by
  intro sP alphas alphaIds ntsCopied pElim stElim
  let phP := allocPh st ph recs
  let nlP := allocNull st nl tps'
  let recEnv : NormEnv sP.st.ntSig (recs ++ ctx) :=
    HList.append (DGNFNorm.toFixEnv sP.val) (HList.map (EnvBind.rename sP.ren) env)
  -- Basic facts about `alphas`
  have hLookupAlpha : ∀ {β} (i : Idx recs β), HList.lookup i alphas = sB.ren (HList.lookup i sP.val) :=
    fun i => lookup_hlist_map sB.ren i sP.val
  have hAlphaPhB : ∀ {β} (i : Idx recs β), phB.get (HList.lookup i alphas) = true := by
    intro β i; rw [hLookupAlpha i, hB.phPres (HList.lookup i sP.val)]
    exact allocPh_val st ph recs i
  have hAlphaNlB : ∀ {β} (i : Idx recs β), nlB.get (HList.lookup i alphas) = (CtxTp.lookup i tps').nullable := by
    intro β i; rw [hLookupAlpha i, hB.nullPres (HList.lookup i sP.val)]
    exact allocNull_val st nl tps' i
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
  -- States & output predicates
  let stCopied := copiedState sB.st alphas sB.val
  let phOut : NTPred sB.st.ntSig := ⟨fun nid => if alphaIds.contains nid.toNat then false else phB.get nid⟩
  let nlOut : NTPred sB.st.ntSig := ⟨fun nid => if alphaIds.contains nid.toNat then false else nlB.get nid⟩
  have hNlOutImp : ∀ {r} (nid : Idx sB.st.ntSig r), nlOut.get nid = true → nlB.get nid = true := by
    intro r nid hN
    dsimp only [nlOut] at hN
    split at hN
    · cases hN
    · exact hN
  -- Nullability & pure-map invariants on `stCopied`
  have hCopiedBound : ∀ {r} (nid : Idx stCopied.ntSig r),
      alphaIds.contains nid.toNat = true → NTNullBound stCopied nlB nid (nlB.get nid) := by
    intro r nid hC
    rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
    rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
    cases hTy; dsimp only at hIdx; subst hIdx
    rw [hAlphaNlB i]
    have hLk : HList.lookup (HList.lookup i alphas) stCopied.nts = HList.lookup (HList.lookup i sB.val) sB.st.nts :=
      copyRecDefs_lookup_alpha sB.st.nts alphas sB.val hDist hDisj i
    refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
    · rw [hLk] at hE; exact (hB.valNullBound i).1 hE
    · rw [hLk] at hM; exact (hB.valNullBound i).2 vp hM hN
  have hCopiedNtNull : ∀ {r} (nid : Idx sB.st.ntSig r) (b : Bool),
      alphaIds.contains nid.toNat = false →
      NTNullBound sB.st nlB nid b → NTNullBound stCopied nlB nid b := by
    intro r nid b hNot hNb
    have hLk : HList.lookup nid stCopied.nts = HList.lookup nid sB.st.nts :=
      copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hNot
    refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
    · rw [hLk] at hE; exact hNb.1 hE
    · rw [hLk] at hM; exact hNb.2 vp hM hN
  have hCopiedPure : ∀ {r} (nid : Idx stCopied.ntSig r) (vp : VarProd stCopied.ntSig stCopied.loopSig arr r),
      vp ∈ (HList.lookup nid stCopied.nts).vars → nlB.get vp.varId = true → vp.seq.extractPureMap.isSome = true := by
    intro r nid vp hM hN
    cases hC : alphaIds.contains nid.toNat with
    | false =>
      have hLk : HList.lookup nid stCopied.nts = HList.lookup nid sB.st.nts :=
        copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC
      rw [hLk] at hM
      exact hB.hSt'.ntPureNull nid vp hM hN
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
      cases hTy; dsimp only at hIdx; subst hIdx
      have hLk : HList.lookup (HList.lookup i alphas) stCopied.nts = HList.lookup (HList.lookup i sB.val) sB.st.nts :=
        copyRecDefs_lookup_alpha sB.st.nts alphas sB.val hDist hDisj i
      rw [hLk] at hM
      exact hB.hSt'.ntPureNull (HList.lookup i sB.val) vp hM hN
  have hAlphaCopiedVarsEmpty : ∀ {r} (nid : Idx stCopied.ntSig r),
      alphaIds.contains nid.toNat = true → (HList.lookup nid stCopied.nts).vars = [] := by
    intro r nid hC
    rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
    rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
    cases hTy; dsimp only at hIdx; subst hIdx
    rw [copyRecDefs_lookup_alpha sB.st.nts alphas sB.val hDist hDisj i]
    exact hB.valGuarded i (allGuarded_lookup hGuard i)
  have hCopiedVarsArePh : ∀ {r} (nid : Idx stCopied.ntSig r) (vp : VarProd stCopied.ntSig stCopied.loopSig arr r),
      vp ∈ (HList.lookup nid stCopied.nts).vars → phB.get vp.varId = true := by
    intro r nid vp hM
    cases hC : alphaIds.contains nid.toNat with
    | false =>
      rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC] at hM
      exact hB.hSt'.ntVarsArePh nid vp hM
    | true =>
      rw [hAlphaCopiedVarsEmpty nid hC] at hM; cases hM
  have hStElim : StateInv stElim phOut nlOut := by
    refine { phEmpty := ?_, nullImpliesPh := ?_, ntPureNull := ?_, loopNoNull := ?_,
             ntVarsArePh := ?_, loopVarsArePh := ?_ }
    · intro r nid hP
      dsimp only [phOut] at hP
      cases hC : alphaIds.contains nid.toNat with
      | true => rw [hC] at hP; cases hP
      | false =>
        simp only [hC, Bool.false_eq_true, ↓reduceIte] at hP
        have hE : HList.lookup nid sB.st.nts = OpenNTDef.empty := hB.hSt'.phEmpty nid hP
        have hLkC : HList.lookup nid stCopied.nts = OpenNTDef.empty := by
          dsimp only [stCopied, copiedState]
          rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC]; exact hE
        change HList.lookup nid (elimState stCopied alphaIds).nts = OpenNTDef.empty
        dsimp only [elimState, DGNFNorm.eliminatePlaceholders]
        rw [lookup_hlist_map, hLkC]; rfl
    · intro r nid hN
      dsimp only [nlOut, phOut] at hN ⊢
      cases hC : alphaIds.contains nid.toNat with
      | true => rw [hC] at hN; cases hN
      | false =>
        simp only [hC, Bool.false_eq_true, ↓reduceIte] at hN ⊢
        exact hB.hSt'.nullImpliesPh nid hN
    · intro r nid vp' hM hN
      have hNB := hNlOutImp vp'.varId hN
      have hLk : HList.lookup nid (elimState stCopied alphaIds).nts =
          DGNFNorm.substNTDef stCopied.nts alphaIds (HList.lookup nid stCopied.nts) :=
        lookup_hlist_map _ nid stCopied.nts
      change vp' ∈ (HList.lookup nid (elimState stCopied alphaIds).nts).vars at hM
      rw [hLk] at hM
      dsimp only [DGNFNorm.substNTDef] at hM
      rcases (expandVars_vars_iff stCopied.nts alphaIds _ vp').mp hM with
        ⟨hOrig, _⟩ | ⟨vp, hVp, hC, av, hAv, rfl⟩
      · exact hCopiedPure nid vp' hOrig hNB
      · have hAvB := (hCopiedBound vp.varId hC).2 av hAv hNB
        exact extractPureMap_append av.seq vp.seq hAvB.2 (hCopiedPure nid vp hVp hAvB.1)
    · intro acc lid vp hM
      have hL := elimState_loopNoNull_pres (st := stCopied) (nl := nlB) alphaIds
        hB.hSt'.loopNoNull hCopiedBound lid vp hM
      dsimp only [nlOut]
      split
      · rfl
      · exact hL
    · intro r nid vp' hM
      have hLk : HList.lookup nid (elimState stCopied alphaIds).nts =
          DGNFNorm.substNTDef stCopied.nts alphaIds (HList.lookup nid stCopied.nts) :=
        lookup_hlist_map _ nid stCopied.nts
      change vp' ∈ (HList.lookup nid (elimState stCopied alphaIds).nts).vars at hM
      rw [hLk] at hM
      dsimp only [DGNFNorm.substNTDef] at hM
      rcases (expandVars_vars_iff stCopied.nts alphaIds _ vp').mp hM with
        ⟨hOrig, hNotC⟩ | ⟨vp, _, hC, av, hAv, _⟩
      · dsimp only [phOut]; rw [hNotC]; exact hCopiedVarsArePh nid vp' hOrig
      · rw [hAlphaCopiedVarsEmpty vp.varId hC] at hAv; cases hAv
    · intro acc lid vp' hM
      have hGo : ∀ (d : OpenLoopDef stCopied.ntSig stCopied.loopSig arr Tok Payload acc)
          (d0 : OpenLoopDef stCopied.ntSig stCopied.loopSig arr Tok Payload acc),
          d = DGNFNorm.substLoopDef stCopied.nts alphaIds d0 →
          (∀ vp0 ∈ d0.vars, phB.get vp0.varId = true) →
          ∀ vp : VarProd stCopied.ntSig stCopied.loopSig arr d.elem,
            vp ∈ d.vars → phOut.get vp.varId = true := by
        intro d d0 hd h0 vp hMem
        subst hd
        dsimp only [DGNFNorm.substLoopDef] at hMem
        rcases (expandVars_vars_iff stCopied.nts alphaIds d0.vars vp).mp hMem with
          ⟨hOrig, hNotC⟩ | ⟨vp0, _, hC, av, hAv, _⟩
        · dsimp only [phOut]; rw [hNotC]; exact h0 vp hOrig
        · rw [hAlphaCopiedVarsEmpty vp0.varId hC] at hAv; cases hAv
      exact hGo _ (HList.lookup lid stCopied.loops)
        (lookup_hlist_map _ lid stCopied.loops) (hB.hSt'.loopVarsArePh lid) vp' hM
  -- Assemble `NormPostData`
  refine ⟨recs.length + kB, phOut, nlOut,
    { hShift := shiftRen_comp (allocPlaceholders_shift st recs) hB.hShift
      hSt' := hStElim
      phPres := fun nid => by
        dsimp only [phOut, Ren.comp]
        rw [hOldNotAlpha nid]
        exact (hB.phPres (sP.ren nid)).trans (allocPh_ren st ph recs nid)
      nullPres := fun nid => by
        dsimp only [nlOut, Ren.comp]
        rw [hOldNotAlpha nid]
        exact (hB.nullPres (sP.ren nid)).trans (allocNull_ren st nl tps' nid)
      phFresh := fun nid hP => by
        dsimp only [phOut] at hP
        cases hC : alphaIds.contains nid.toNat with
        | true => rw [hC] at hP; cases hP
        | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte] at hP
          rcases hB.phFresh nid hP with ⟨oldP, rfl⟩
          have hPhP : phP.get oldP = true := (hB.phPres oldP).symm.trans hP
          rcases allocPh_fresh st ph recs oldP hPhP with hInP | ⟨old0, rfl⟩
          · rcases (mem_collectIds_iff sP.val oldP.toNat).mp hInP with ⟨β, i, hi⟩
            rcases idx_toNat_eq (HList.lookup i sP.val) oldP hi with ⟨hTy, hIdx⟩
            cases hTy; dsimp only at hIdx; subst hIdx
            have hInA : alphaIds.contains (sB.ren (HList.lookup i sP.val)).toNat = true := by
              rw [← hLookupAlpha i]
              exact (mem_collectIds_iff alphas _).mpr ⟨_, i, rfl⟩
            rw [hInA] at hC; cases hC
          · exact ⟨old0, rfl⟩
      ntNullPres := fun nid b hNb => by
        have hNbB := hB.ntNullPres (sP.ren nid) b (allocPlaceholders_ntNullPres tps' nid b hNb)
        have hNbC := hCopiedNtNull (sB.ren (sP.ren nid)) b (hOldNotAlpha nid) hNbB
        have hNbE := elimState_ntNullBound_pres (st := stCopied) (nl := nlB) alphaIds hCopiedBound _ b hNbC
        exact ntNullBound_mono_pred (st := elimState stCopied alphaIds) hNlOutImp hNbE
      ntVarsEmptyPres := fun nid hE => by
        have hEB := hB.ntVarsEmptyPres (sP.ren nid) (allocPlaceholders_ntVarsEmptyPres recs nid hE)
        have hEC : (HList.lookup (sB.ren (sP.ren nid)) stCopied.nts).vars = [] := by
          dsimp only [stCopied, copiedState]
          rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val _ (hOldNotAlpha nid)]
          exact hEB
        change (HList.lookup (sB.ren (sP.ren nid)) (elimState stCopied alphaIds).nts).vars = []
        dsimp only [elimState, DGNFNorm.eliminatePlaceholders]
        rw [lookup_hlist_map]
        simp [DGNFNorm.substNTDef, hEC, DGNFNorm.expandVars]
      valNotPh := by
        dsimp only [phOut]
        have hIn : alphaIds.contains (HList.lookup idx alphas).toNat = true :=
          (mem_collectIds_iff alphas _).mpr ⟨α, idx, rfl⟩
        rw [hIn]; rfl
      valNullBound := by
        have hIn : alphaIds.contains (HList.lookup idx alphas).toNat = true :=
          (mem_collectIds_iff alphas _).mpr ⟨α, idx, rfl⟩
        have hC := hCopiedBound (HList.lookup idx alphas) hIn
        rw [hAlphaNlB idx] at hC
        have hE := elimState_ntNullBound_pres (st := stCopied) (nl := nlB) alphaIds hCopiedBound _ _ hC
        exact ntNullBound_mono_pred (st := elimState stCopied alphaIds) hNlOutImp hE
      valGuarded := fun _ => by
        have hIn : alphaIds.contains (HList.lookup idx alphas).toNat = true :=
          (mem_collectIds_iff alphas _).mpr ⟨α, idx, rfl⟩
        have hEC := hAlphaCopiedVarsEmpty (HList.lookup idx alphas) hIn
        change (HList.lookup (HList.lookup idx alphas) (elimState stCopied alphaIds).nts).vars = []
        dsimp only [elimState, DGNFNorm.eliminatePlaceholders]
        rw [lookup_hlist_map]
        simp [DGNFNorm.substNTDef, hEC, DGNFNorm.expandVars]
      sem := fun Φ' hV' => by
        -- Step 0: `Φ'` is `none` on all `alphas`, and `stElim` ≡ `stCopied`
        have hPhiNoneAlpha : ∀ {r} (i : Idx sB.st.ntSig r), alphaIds.contains i.toNat = true → Φ'.get i = none :=
          fun i hIn => hV' i (by dsimp only [phOut]; rw [hIn]; rfl)
        have hNTEpsPure : ∀ {r} (nid : Idx stCopied.ntSig r) (vp : VarProd stCopied.ntSig stCopied.loopSig arr r),
            vp ∈ (HList.lookup nid stCopied.nts).vars → alphaIds.contains vp.varId.toNat = true →
            (HList.lookup vp.varId stCopied.nts).eps.isSome = true → vp.seq.extractPureMap.isSome = true :=
          fun nid vp hM hC hEps => hCopiedPure nid vp hM ((hCopiedBound vp.varId hC).1 hEps)
        have hLoopNoEps : ∀ {acc} (lid : Idx stCopied.loopSig acc)
            (vp : VarProd stCopied.ntSig stCopied.loopSig arr (HList.lookup lid stCopied.loops).elem),
            vp ∈ (HList.lookup lid stCopied.loops).vars → alphaIds.contains vp.varId.toNat = true →
            (HList.lookup vp.varId stCopied.nts).eps = none := by
          intro acc lid vp hM hC
          cases he : (HList.lookup vp.varId stCopied.nts).eps with
          | none => rfl
          | some _ =>
            have hNl : nlB.get vp.varId = true := (hCopiedBound vp.varId hC).1 (by simp [he])
            rw [hB.hSt'.loopNoNull lid vp hM] at hNl; cases hNl
        have hElimIff : ∀ {r} (nid : Idx sB.st.ntSig r) w,
            MatchesOpen_NT stElim Φ' nid w ↔ MatchesOpen_NT stCopied Φ' nid w :=
          fun nid w => eliminatePlaceholders_NT_iff stCopied Φ' alphaIds hPhiNoneAlpha hNTEpsPure hLoopNoEps nid w
        have hPhiNoneI : ∀ {β} (i : Idx recs β), Φ'.get (HList.lookup i alphas) = none :=
          fun i => hPhiNoneAlpha (HList.lookup i alphas) ((mem_collectIds_iff alphas _).mpr ⟨_, i, rfl⟩)
        have hPhiNoneBody : ∀ {β} (i : Idx recs β), Φ'.get (HList.lookup i sB.val) = none :=
          fun i => hV' (HList.lookup i sB.val) (by
            dsimp only [phOut]
            split
            · rfl
            · exact hB.valNotPh i)
        -- Helper: `oracleOverride Φ' alphas Ls` is valid w.r.t. `phB`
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
        -- Helper: `recEnv` semantic invariant for any `Ls`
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
        · -- Old NT preservation
          have hOldP := allocPlaceholders_old_nt_iff st recs (Φ_rec.pullback sB.ren) nid w
          rw [hPullbackOv Ls_rec] at hOldP
          exact (hElimIff _ w).trans ((hCopiedToRec _ w).trans ((hSemB_rec.1 (sP.ren nid) w).trans hOldP))
        · -- 3-step fixed-point equivalence
          let Ls_lfp : ∀ {β}, Idx recs β → TokLang Tok := fun i => MatchesG ρ (.fixRec binds i)
          let Φ_lfp : Oracle Tok sB.st.ntSig := oracleOverride Φ' alphas Ls_lfp
          have hSemB_lfp := hB.sem Φ_lfp (hOvValid Ls_lfp)
          have hSatLfp : EnvSatisfies (HList.append (buildLangEnv Ls_lfp Ren.id) ρ)
              (HList.append (unmarkGuarded tps) Γ) :=
            envSatisfies_append
              (envSatisfies_buildFix Ls_lfp tps tps' hEq (fun j =>
                hasType_sound hSat (.fixRec hRecTy hEq hGuard)))
              hSat
          -- Step 1: `Ls_rec ⊆ Ls_lfp`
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
          -- Step 2: `EnvSatisfies` for `Ls_rec`
          have hSatRec : EnvSatisfies (HList.append (buildLangEnv Ls_rec Ren.id) ρ)
              (HList.append (unmarkGuarded tps) Γ) :=
            envSatisfies_append
              (envSatisfies_buildFix Ls_rec tps tps' hEq (fun j =>
                langSatisfies_of_sub (hRecSubLfp j)
                  (hasType_sound hSat (.fixRec hRecTy hEq hGuard))))
              hSat
          -- Step 3: `Ls_lfp ⊆ Ls_rec` by induction on Kleene step `k`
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
