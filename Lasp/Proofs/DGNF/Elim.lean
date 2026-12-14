import Lasp.Proofs.DGNF.OpenSem

/-!
# Lasp.Proofs.DGNF.Elim

Semantic preservation (`eliminatePlaceholders_NT_iff`) and syntactic invariant
preservation (`elimState_ntNullBound_pres`, `elimState_loopNoNull_pres`) for
`DGNFNorm.eliminatePlaceholders`, proved directly via `matchesOpen_ind` with
zero mutual induction blocks and zero dependent loop-element casts.
-/

namespace Lasp

section ElimSection
variable {arr : Type → Type → Type} [Action arr] {Tok : Type} {Payload : Tok → Type}

theorem extractPureMap_append {ntSig loopSig : List Type} :
    {x y z : Type} →
    (s1 : NTSeq ntSig loopSig arr x y) → (s2 : NTSeq ntSig loopSig arr y z) →
    s1.extractPureMap.isSome = true → s2.extractPureMap.isSome = true →
    (NTSeq.append s1 s2).extractPureMap.isSome = true
  | _, _, _, .nil, _, _, h2 => h2
  | _, _, _, .cons _ _, _, h1, _ => by simp [NTSeq.extractPureMap] at h1
  | _, _, _, .loop _ _, _, h1, _ => by simp [NTSeq.extractPureMap] at h1
  | _, _, _, .map g rest, s2, h1, h2 => by
    have hR : rest.extractPureMap.isSome = true := by
      unfold NTSeq.extractPureMap at h1
      cases hr : rest.extractPureMap with
      | none => simp [hr] at h1
      | some _ => rfl
    cases rest with
    | nil =>
      cases s2 with
      | nil => rfl
      | cons _ _ => simp [NTSeq.extractPureMap] at h2
      | loop _ _ => simp [NTSeq.extractPureMap] at h2
      | map f r2 =>
        have hR2 : r2.extractPureMap.isSome = true := by
          unfold NTSeq.extractPureMap at h2
          cases hr2 : r2.extractPureMap with
          | none => simp [hr2] at h2
          | some _ => rfl
        change (Option.map _ r2.extractPureMap).isSome = true
        cases hr2 : r2.extractPureMap with
        | none => rw [hr2] at hR2; cases hR2
        | some _ => rfl
    | cons _ _ => simp [NTSeq.extractPureMap] at hR
    | loop _ _ => simp [NTSeq.extractPureMap] at hR
    | map g2 r2 =>
      have ih := extractPureMap_append (.map g2 r2) s2 hR h2
      change (Option.map _ (NTSeq.append (.map g2 r2) s2).extractPureMap).isSome = true
      cases hA : (NTSeq.append (.map g2 r2) s2).extractPureMap with
      | none => rw [hA] at ih; cases ih
      | some _ => rfl

theorem option_orElse_isSome {α : Type u} (a b : Option α) :
    (a.orElse (fun _ => b)).isSome = true ↔ a.isSome = true ∨ b.isSome = true := by
  cases a <;> cases b <;> simp [Option.orElse]

theorem expandVars_terms_iff {ntSig loopSig : List Type} {r : Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (boundIds : List Nat)
    (vars : List (VarProd ntSig loopSig arr r))
    (tp : TermProd ntSig loopSig arr Tok Payload r) :
    tp ∈ (DGNFNorm.expandVars nts boundIds vars).1 ↔
    ∃ vp ∈ vars, boundIds.contains vp.varId.toNat = true ∧
      ∃ tp0 ∈ (HList.lookup vp.varId nts).terms,
        tp = ⟨tp0.tok, NTSeq.append tp0.seq vp.seq⟩ := by
  induction vars with
  | nil => simp [DGNFNorm.expandVars]
  | cons vp rest ih =>
    unfold DGNFNorm.expandVars; dsimp only
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨vp', hMem, hC, tp0, hT0, hEq⟩
        exact ⟨vp', List.Mem.tail _ hMem, hC, tp0, hT0, hEq⟩
      · rintro ⟨vp', hMem, hC, tp0, hT0, hEq⟩
        cases hMem with
        | head => rw [hB] at hC; cases hC
        | tail _ hIn => exact ⟨vp', hIn, hC, tp0, hT0, hEq⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
      rw [ih]
      constructor
      · rintro (⟨tp0, hT0, hEq⟩ | ⟨vp', hMem, hC, tp0, hT0, hEq⟩)
        · exact ⟨vp, List.Mem.head _, hB, tp0, hT0, hEq.symm⟩
        · exact ⟨vp', List.Mem.tail _ hMem, hC, tp0, hT0, hEq⟩
      · rintro ⟨vp', hMem, hC, tp0, hT0, hEq⟩
        cases hMem with
        | head => exact .inl ⟨tp0, hT0, hEq.symm⟩
        | tail _ hIn => exact .inr ⟨vp', hIn, hC, tp0, hT0, hEq⟩

theorem expandVars_vars_iff {ntSig loopSig : List Type} {r : Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (boundIds : List Nat)
    (vars : List (VarProd ntSig loopSig arr r))
    (vp' : VarProd ntSig loopSig arr r) :
    vp' ∈ (DGNFNorm.expandVars nts boundIds vars).2.1 ↔
    (vp' ∈ vars ∧ boundIds.contains vp'.varId.toNat = false) ∨
    (∃ vp ∈ vars, boundIds.contains vp.varId.toNat = true ∧
      ∃ av ∈ (HList.lookup vp.varId nts).vars,
        vp' = ⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩) := by
  induction vars with
  | nil => simp [DGNFNorm.expandVars]
  | cons vp rest ih =>
    unfold DGNFNorm.expandVars; dsimp only
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hMem, hF⟩ | ⟨vp0, hMem, hC, av, hA, hEq⟩)
        · exact .inl ⟨List.Mem.head _, hB⟩
        · exact .inl ⟨List.Mem.tail _ hMem, hF⟩
        · exact .inr ⟨vp0, List.Mem.tail _ hMem, hC, av, hA, hEq⟩
      · rintro (⟨hMem, hF⟩ | ⟨vp0, hMem, hC, av, hA, hEq⟩)
        · cases hMem with
          | head => exact .inl rfl
          | tail _ hIn => exact .inr (.inl ⟨hIn, hF⟩)
        · cases hMem with
          | head => rw [hB] at hC; cases hC
          | tail _ hIn => exact .inr (.inr ⟨vp0, hIn, hC, av, hA, hEq⟩)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
      rw [ih]
      constructor
      · rintro (⟨av, hA, hEq⟩ | ⟨hMem, hF⟩ | ⟨vp0, hMem, hC, av, hA, hEq⟩)
        · exact .inr ⟨vp, List.Mem.head _, hB, av, hA, hEq.symm⟩
        · exact .inl ⟨List.Mem.tail _ hMem, hF⟩
        · exact .inr ⟨vp0, List.Mem.tail _ hMem, hC, av, hA, hEq⟩
      · rintro (⟨hMem, hF⟩ | ⟨vp0, hMem, hC, av, hA, hEq⟩)
        · cases hMem with
          | head => rw [hB] at hF; cases hF
          | tail _ hIn => exact .inr (.inl ⟨hIn, hF⟩)
        · cases hMem with
          | head => exact .inl ⟨av, hA, hEq.symm⟩
          | tail _ hIn => exact .inr (.inr ⟨vp0, hIn, hC, av, hA, hEq⟩)

theorem expandVars_eps_isSome_iff {ntSig loopSig : List Type} {r : Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (boundIds : List Nat)
    (vars : List (VarProd ntSig loopSig arr r)) :
    (DGNFNorm.expandVars nts boundIds vars).2.2.isSome = true ↔
    ∃ vp ∈ vars, boundIds.contains vp.varId.toNat = true ∧
      (HList.lookup vp.varId nts).eps.isSome = true ∧
      vp.seq.extractPureMap.isSome = true := by
  induction vars with
  | nil => simp [DGNFNorm.expandVars]
  | cons vp rest ih =>
    unfold DGNFNorm.expandVars; dsimp only
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨vp0, hMem, hC, hE, hP⟩
        exact ⟨vp0, List.Mem.tail _ hMem, hC, hE, hP⟩
      · rintro ⟨vp0, hMem, hC, hE, hP⟩
        cases hMem with
        | head => rw [hB] at hC; cases hC
        | tail _ hIn => exact ⟨vp0, hIn, hC, hE, hP⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [option_orElse_isSome, ih]
      cases he : (HList.lookup vp.varId nts).eps with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨vp0, hMem, hC, hE, hP⟩
          exact ⟨vp0, List.Mem.tail _ hMem, hC, hE, hP⟩
        · rintro ⟨vp0, hMem, hC, hE, hP⟩
          cases hMem with
          | head => rw [he] at hE; cases hE
          | tail _ hIn => exact ⟨vp0, hIn, hC, hE, hP⟩
      | some _ =>
        cases hp : vp.seq.extractPureMap with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_or]
          constructor
          · rintro ⟨vp0, hMem, hC, hE, hP⟩
            exact ⟨vp0, List.Mem.tail _ hMem, hC, hE, hP⟩
          · rintro ⟨vp0, hMem, hC, hE, hP⟩
            cases hMem with
            | head => rw [hp] at hP; cases hP
            | tail _ hIn => exact ⟨vp0, hIn, hC, hE, hP⟩
        | some _ =>
          simp only [Option.isSome_some, true_or, true_iff]
          exact ⟨vp, List.Mem.head _, hB, by simp [he], by simp [hp]⟩

/-- The `OpenState` obtained after running `DGNFNorm.eliminatePlaceholders`. -/
abbrev elimState (st : OpenState arr Tok Payload) (boundIds : List Nat) :
    OpenState arr Tok Payload :=
  ⟨st.ntSig, st.loopSig,
   (DGNFNorm.eliminatePlaceholders st.nts st.loops boundIds).1,
   (DGNFNorm.eliminatePlaceholders st.nts st.loops boundIds).2⟩

private theorem elimState_lookup_nt (st : OpenState arr Tok Payload) (boundIds : List Nat)
    {r : Type} (nid : Idx st.ntSig r) :
    HList.lookup nid (elimState st boundIds).nts =
    DGNFNorm.substNTDef st.nts boundIds (HList.lookup nid st.nts) :=
  lookup_hlist_map (fun {x} => DGNFNorm.substNTDef st.nts boundIds (r := x)) nid st.nts

private theorem elimState_lookup_loop (st : OpenState arr Tok Payload) (boundIds : List Nat)
    {acc : Type} (lid : Idx st.loopSig acc) :
    HList.lookup lid (elimState st boundIds).loops =
    DGNFNorm.substLoopDef st.nts boundIds (HList.lookup lid st.loops) :=
  lookup_hlist_map (fun {x} => DGNFNorm.substLoopDef st.nts boundIds (acc := x)) lid st.loops

/-- Soundness of placeholder elimination: every match in `elimState` is valid in `st`. -/
theorem elim_to_orig (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    (boundIds : List Nat) :
    (∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT (elimState st boundIds) Φ nid w → MatchesOpen_NT st Φ nid w) ∧
    (∀ {acc} (lid : Idx st.loopSig acc) w,
      MatchesOpen_Loop (elimState st boundIds) Φ lid w → MatchesOpen_Loop st Φ lid w) := by
  apply matchesOpen_ind (elimState st boundIds) Φ (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ)
  · intro r nid L w hO hL
    exact (matchesOpen_NT_iff st Φ nid w).mpr (.inl ⟨L, hO, hL⟩)
  · intro r nid w hD
    rw [elimState_lookup_nt st boundIds nid] at hD
    dsimp only [OpenNTDef.MatchesDef, DGNFNorm.substNTDef] at hD
    rw [matchesOpen_NT_iff]
    refine .inr ?_
    rcases hD with ⟨hEps, rfl⟩ | ⟨tp, hM, w1, rfl, hS⟩ | ⟨vp', hM, w1, w2, rfl, hV, hS⟩
    · rcases (option_orElse_isSome _ _).mp hEps with hOrig | hExp
      · exact .inl ⟨hOrig, rfl⟩
      · rcases (expandVars_eps_isSome_iff st.nts boundIds _).mp hExp with ⟨vp, hVp, _, hAlpE, hPure⟩
        refine .inr (.inr ⟨vp, hVp, [], [], rfl, ?_, (matchesOpen_seq_pureMap st Φ vp.seq hPure []).mpr rfl⟩)
        exact (matchesOpen_NT_iff st Φ vp.varId []).mpr (.inr (.inl ⟨hAlpE, rfl⟩))
    · rcases List.mem_append.mp hM with hOrig | hExp
      · exact .inr (.inl ⟨tp, hOrig, w1, rfl, hS⟩)
      · rcases (expandVars_terms_iff st.nts boundIds _ tp).mp hExp with ⟨vp, hVp, _, tp0, hT0, rfl⟩
        rcases (matchesOpen_seq_append st Φ tp0.seq vp.seq w1).mp hS with ⟨u1, u2, rfl, hU1, hU2⟩
        refine .inr (.inr ⟨vp, hVp, tp0.tok :: u1, u2, rfl, ?_, hU2⟩)
        exact (matchesOpen_NT_iff st Φ vp.varId _).mpr (.inr (.inr (.inl ⟨tp0, hT0, u1, rfl, hU1⟩)))
    · rcases (expandVars_vars_iff st.nts boundIds _ vp').mp hM with
        ⟨hOrig, _⟩ | ⟨vp, hVp, _, av, hAv, rfl⟩
      · exact .inr (.inr ⟨vp', hOrig, w1, w2, rfl, hV, hS⟩)
      · rcases (matchesOpen_seq_append st Φ av.seq vp.seq w2).mp hS with ⟨u1, u2, rfl, hU1, hU2⟩
        refine .inr (.inr ⟨vp, hVp, w1 ++ u1, u2, by simp [List.append_assoc], ?_, hU2⟩)
        exact (matchesOpen_NT_iff st Φ vp.varId _).mpr (.inr (.inr (.inr ⟨av, hAv, w1, u1, rfl, hV, hU1⟩)))
  · intro acc lid
    exact (matchesOpen_Loop_iff st Φ lid []).mpr (.inl rfl)
  · intro acc lid w1 w2 hS hR
    rw [elimState_lookup_loop st boundIds lid] at hS
    dsimp only [OpenLoopDef.MatchesStep, DGNFNorm.substLoopDef] at hS
    rw [matchesOpen_Loop_iff]
    refine .inr ⟨w1, w2, rfl, ?_, hR⟩
    rcases hS with ⟨tp, hM, u, rfl, hSeq⟩ | ⟨vp', hM, u1, u2, rfl, hV, hSeq⟩
    · rcases List.mem_append.mp hM with hOrig | hExp
      · exact .inl ⟨tp, hOrig, u, rfl, hSeq⟩
      · rcases (expandVars_terms_iff st.nts boundIds _ tp).mp hExp with ⟨vp, hVp, _, tp0, hT0, rfl⟩
        rcases (matchesOpen_seq_append st Φ tp0.seq vp.seq u).mp hSeq with ⟨x1, x2, rfl, hX1, hX2⟩
        refine .inr ⟨vp, hVp, tp0.tok :: x1, x2, rfl, ?_, hX2⟩
        exact (matchesOpen_NT_iff st Φ vp.varId _).mpr (.inr (.inr (.inl ⟨tp0, hT0, x1, rfl, hX1⟩)))
    · rcases (expandVars_vars_iff st.nts boundIds _ vp').mp hM with
        ⟨hOrig, _⟩ | ⟨vp, hVp, _, av, hAv, rfl⟩
      · exact .inr ⟨vp', hOrig, u1, u2, rfl, hV, hSeq⟩
      · rcases (matchesOpen_seq_append st Φ av.seq vp.seq u2).mp hSeq with ⟨x1, x2, rfl, hX1, hX2⟩
        refine .inr ⟨vp, hVp, u1 ++ x1, x2, by simp [List.append_assoc], ?_, hX2⟩
        exact (matchesOpen_NT_iff st Φ vp.varId _).mpr (.inr (.inr (.inr ⟨av, hAv, u1, x1, rfl, hV, hX1⟩)))

/-- Completeness of placeholder elimination: every match in `st` is preserved in `elimState`. -/
theorem orig_to_elim (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    (boundIds : List Nat)
    (hPhiNone : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → Φ.get i = none)
    (hNTEpsPure : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup nid st.nts).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps.isSome = true → vp.seq.extractPureMap.isSome = true)
    (hLoopNoEps : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps = none) :
    (∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT st Φ nid w → MatchesOpen_NT (elimState st boundIds) Φ nid w) ∧
    (∀ {acc} (lid : Idx st.loopSig acc) w,
      MatchesOpen_Loop st Φ lid w → MatchesOpen_Loop (elimState st boundIds) Φ lid w) := by
  let stE := elimState st boundIds
  -- Helper: expand a single step of `MatchesOpen_NT st Φ vp.varId` back to `st`'s def
  have hNoOracle : ∀ {r} (i : Idx st.ntSig r) w, boundIds.contains i.toNat = true →
      ¬ (∃ L, Φ.get i = some L ∧ L w) := by
    intro r i w hC ⟨L, hO, _⟩; rw [hPhiNone i hC] at hO; cases hO
  -- We prove simultaneously `MatchesOpen_NT stE Φ nid w` AND we keep `MatchesOpen_NT st Φ`
  -- via the stronger predicate `MatchesOpen_NT stE Φ nid w ∧ MatchesOpen_NT st Φ nid w`?
  -- Even simpler: by `matchesOpen_ind`, when expanding a bound `vp.varId`, we ALREADY have
  -- `MatchesOpen_NT stE Φ vp.varId w1` AND we can use `elim_to_orig` — wait: we only need
  -- one-step unfolding of `st` at `vp.varId`! So induct on `P_NT nid w := MatchesOpen_NT stE Φ nid w ∧
  -- (boundIds.contains nid.toNat = true → (HList.lookup nid st.nts).MatchesDef (MatchesOpen_NT stE Φ) (MatchesOpen_Loop stE Φ) w)`!
  have hInd := matchesOpen_ind st Φ
    (fun nid w =>
      MatchesOpen_NT stE Φ nid w ∧
      (boundIds.contains nid.toNat = true →
        (HList.lookup nid st.nts).MatchesDef (MatchesOpen_NT stE Φ) (MatchesOpen_Loop stE Φ) w))
    (fun lid w => MatchesOpen_Loop stE Φ lid w)
    (by
      intro r nid L w hO hL
      refine ⟨(matchesOpen_NT_iff stE Φ nid w).mpr (.inl ⟨L, hO, hL⟩), fun hC => ?_⟩
      rw [hPhiNone nid hC] at hO; cases hO)
    (by
      intro r nid w hD
      have hD_E : (HList.lookup nid st.nts).MatchesDef (MatchesOpen_NT stE Φ) (MatchesOpen_Loop stE Φ) w :=
        matchesDef_mono (fun _ _ h => h.1) (fun _ _ h => h) hD
      refine ⟨?_, fun _ => hD_E⟩
      rw [matchesOpen_NT_iff, elimState_lookup_nt]
      refine .inr ?_
      dsimp only [OpenNTDef.MatchesDef, DGNFNorm.substNTDef]
      rcases hD with ⟨hEps, rfl⟩ | ⟨tp, hM, w1, rfl, hS⟩ | ⟨vp, hM, w1, w2, rfl, hV, hS⟩
      · exact .inl ⟨(option_orElse_isSome _ _).mpr (.inl hEps), rfl⟩
      · exact .inr (.inl ⟨tp, List.mem_append.mpr (.inl hM), w1, rfl,
          matchesSeqN_mono (fun _ _ h => h.1) (fun _ _ h => h) tp.seq hS⟩)
      · have hS_E : MatchesOpen_Seq stE Φ vp.seq w2 :=
          matchesSeqN_mono (fun _ _ h => h.1) (fun _ _ h => h) vp.seq hS
        cases hC : boundIds.contains vp.varId.toNat with
        | false =>
          exact .inr (.inr ⟨vp, (expandVars_vars_iff st.nts boundIds _ vp).mpr (.inl ⟨hM, hC⟩),
            w1, w2, rfl, hV.1, hS_E⟩)
        | true =>
          rcases hV.2 hC with ⟨hAlpE, rfl⟩ | ⟨tp0, hT0, u1, rfl, hU1⟩ | ⟨av, hAv, u1, u2, rfl, hAvV, hU2⟩
          · have hPure := hNTEpsPure nid vp hM hC hAlpE
            have hw2 : w2 = [] := (matchesOpen_seq_pureMap stE Φ vp.seq hPure w2).mp hS_E
            subst hw2
            exact .inl ⟨(option_orElse_isSome _ _).mpr (.inr
              ((expandVars_eps_isSome_iff st.nts boundIds _).mpr ⟨vp, hM, hC, hAlpE, hPure⟩)), rfl⟩
          · refine .inr (.inl ⟨⟨tp0.tok, NTSeq.append tp0.seq vp.seq⟩,
              List.mem_append.mpr (.inr ((expandVars_terms_iff st.nts boundIds _ _).mpr ⟨vp, hM, hC, tp0, hT0, rfl⟩)),
              u1 ++ w2, rfl, (matchesOpen_seq_append stE Φ tp0.seq vp.seq (u1 ++ w2)).mpr ⟨u1, w2, rfl, hU1, hS_E⟩⟩)
          · refine .inr (.inr ⟨⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩,
              (expandVars_vars_iff st.nts boundIds _ _).mpr (.inr ⟨vp, hM, hC, av, hAv, rfl⟩),
              u1, u2 ++ w2, by simp [List.append_assoc], hAvV,
              (matchesOpen_seq_append stE Φ av.seq vp.seq (u2 ++ w2)).mpr ⟨u2, w2, rfl, hU2, hS_E⟩⟩))
    (fun lid => (matchesOpen_Loop_iff stE Φ lid []).mpr (.inl rfl))
    (by
      intro acc lid w1 w2 hS hR
      rw [matchesOpen_Loop_iff]
      refine .inr ⟨w1, w2, rfl, ?_, hR⟩
      rw [elimState_lookup_loop st boundIds lid]
      dsimp only [OpenLoopDef.MatchesStep, DGNFNorm.substLoopDef]
      rcases hS with ⟨tp, hM, u, rfl, hSeq⟩ | ⟨vp, hM, u1, u2, rfl, hV, hSeq⟩
      · exact .inl ⟨tp, List.mem_append.mpr (.inl hM), u, rfl,
          matchesSeqN_mono (fun _ _ h => h.1) (fun _ _ h => h) tp.seq hSeq⟩
      · have hSeq_E : MatchesOpen_Seq stE Φ vp.seq u2 :=
          matchesSeqN_mono (fun _ _ h => h.1) (fun _ _ h => h) vp.seq hSeq
        cases hC : boundIds.contains vp.varId.toNat with
        | false =>
          exact .inr ⟨vp, (expandVars_vars_iff st.nts boundIds _ vp).mpr (.inl ⟨hM, hC⟩),
            u1, u2, rfl, hV.1, hSeq_E⟩
        | true =>
          rcases hV.2 hC with ⟨hAlpE, rfl⟩ | ⟨tp0, hT0, x1, rfl, hX1⟩ | ⟨av, hAv, x1, x2, rfl, hAvV, hX2⟩
          · rw [hLoopNoEps lid vp hM hC] at hAlpE; cases hAlpE
          · exact .inl ⟨⟨tp0.tok, NTSeq.append tp0.seq vp.seq⟩,
              List.mem_append.mpr (.inr ((expandVars_terms_iff st.nts boundIds _ _).mpr ⟨vp, hM, hC, tp0, hT0, rfl⟩)),
              x1 ++ u2, rfl, (matchesOpen_seq_append stE Φ tp0.seq vp.seq (x1 ++ u2)).mpr ⟨x1, u2, rfl, hX1, hSeq_E⟩⟩
          · exact .inr ⟨⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩,
              (expandVars_vars_iff st.nts boundIds _ _).mpr (.inr ⟨vp, hM, hC, av, hAv, rfl⟩),
              x1, x2 ++ u2, by simp [List.append_assoc], hAvV,
              (matchesOpen_seq_append stE Φ av.seq vp.seq (x2 ++ u2)).mpr ⟨x2, u2, rfl, hX2, hSeq_E⟩⟩)
  exact ⟨fun nid w h => (hInd.1 nid w h).1, hInd.2⟩

/-- Bidirectional semantic preservation of `DGNFNorm.eliminatePlaceholders`. -/
theorem eliminatePlaceholders_NT_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    (boundIds : List Nat)
    (hPhiNone : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → Φ.get i = none)
    (hNTEpsPure : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup nid st.nts).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps.isSome = true → vp.seq.extractPureMap.isSome = true)
    (hLoopNoEps : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → boundIds.contains vp.varId.toNat = true →
      (HList.lookup vp.varId st.nts).eps = none)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT (elimState st boundIds) Φ nid w ↔ MatchesOpen_NT st Φ nid w :=
  ⟨(elim_to_orig st Φ boundIds).1 nid w,
   (orig_to_elim st Φ boundIds hPhiNone hNTEpsPure hLoopNoEps).1 nid w⟩

theorem elimState_ntNullBound_pres
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig}
    (boundIds : List Nat)
    (hBoundNull : ∀ {r} (nid : Idx st.ntSig r), boundIds.contains nid.toNat = true →
      NTNullBound st nl nid (nl.get nid))
    {r : Type} (nid : Idx st.ntSig r) (b : Bool)
    (hB : NTNullBound st nl nid b) :
    NTNullBound (elimState st boundIds) nl nid b := by
  have hLk := elimState_lookup_nt st boundIds nid
  refine ⟨fun hE => ?_, fun vp' hM hN => ?_⟩
  · change (HList.lookup nid (elimState st boundIds).nts).eps.isSome = true at hE
    rw [hLk] at hE
    dsimp only [DGNFNorm.substNTDef] at hE
    rcases (option_orElse_isSome _ _).mp hE with hOrig | hEx
    · exact hB.1 hOrig
    · rcases (expandVars_eps_isSome_iff st.nts boundIds _).mp hEx with ⟨vp, hVp, hC, hAlpE, _⟩
      have hNlVp : nl.get vp.varId = true := (hBoundNull vp.varId hC).1 hAlpE
      exact (hB.2 vp hVp hNlVp).1
  · change vp' ∈ (HList.lookup nid (elimState st boundIds).nts).vars at hM
    rw [hLk] at hM
    dsimp only [DGNFNorm.substNTDef] at hM
    rcases (expandVars_vars_iff st.nts boundIds _ vp').mp hM with
      ⟨hOrig, _⟩ | ⟨vp, hVp, hC, av, hAv, rfl⟩
    · exact hB.2 vp' hOrig hN
    · have hAvB := (hBoundNull vp.varId hC).2 av hAv hN
      have hVpB := hB.2 vp hVp hAvB.1
      exact ⟨hVpB.1, extractPureMap_append av.seq vp.seq hAvB.2 hVpB.2⟩

theorem elimState_loopNoNull_pres
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig}
    (boundIds : List Nat)
    (hLoopNoNull : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → nl.get vp.varId = false)
    (hBoundNull : ∀ {r} (nid : Idx st.ntSig r), boundIds.contains nid.toNat = true →
      NTNullBound st nl nid (nl.get nid)) :
    ∀ {acc} (lid : Idx (elimState st boundIds).loopSig acc)
      (vp : VarProd (elimState st boundIds).ntSig (elimState st boundIds).loopSig arr
        (HList.lookup lid (elimState st boundIds).loops).elem),
      vp ∈ (HList.lookup lid (elimState st boundIds).loops).vars → nl.get vp.varId = false := by
  intro acc lid vp hM
  have hGo : ∀ (d1 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
      d1 = DGNFNorm.substLoopDef st.nts boundIds (HList.lookup lid st.loops) →
      ∀ (vp' : VarProd st.ntSig st.loopSig arr d1.elem), vp' ∈ d1.vars → nl.get vp'.varId = false := by
    intro d1 hd1 vp' hM'
    subst hd1
    rcases (expandVars_vars_iff st.nts boundIds _ vp').mp hM' with
      ⟨hOrig, _⟩ | ⟨vp0, hVp0, hC, av, hAv, rfl⟩
    · exact hLoopNoNull lid vp' hOrig
    · cases hAvN : nl.get av.varId with
      | false => rfl
      | true =>
        have hVpN : nl.get vp0.varId = true := ((hBoundNull vp0.varId hC).2 av hAv hAvN).1
        rw [hLoopNoNull lid vp0 hVp0] at hVpN
        cases hVpN
  exact hGo _ (elimState_lookup_loop st boundIds lid) vp hM

end ElimSection
end Lasp
