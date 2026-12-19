import Lasp.Proofs.DGNF.OpenSem

/-!
# Lasp.Proofs.DGNF.Elim

Semantic preservation (`eliminatePlaceholders_NT_iff`) and syntactic invariant
preservation (`elimState_stateInv`, `elimState_ntVarsEmpty`) for full unrestricted LL(1)
`DGNFNorm.eliminatePlaceholders` (right-to-left `elimNTsAux` + `expandNullSeq` + `substLoopDef`).
-/

namespace Lasp

section ElimSection
variable {arr : Type → Type → Type} [Action arr] {Tok : Type} {Payload : Tok → Type}

theorem option_orElse_isSome {α : Type u} (a b : Option α) :
    (a.orElse (fun _ => b)).isSome = true ↔ a.isSome = true ∨ b.isSome = true := by
  cases a <;> cases b <;> simp [Option.orElse]

/-- Helper predicate: a word `w` matches a raw `(terms, vars, eps)` triple under `(M_NT, M_Loop)`. -/
def TripleMatches {ntSig loopSig : List Type} {r : Type}
    (M_NT : ∀ {r}, Idx ntSig r → TokLang Tok)
    (M_Loop : ∀ {acc}, Idx loopSig acc → TokLang Tok)
    (tri : List (TermProd ntSig loopSig arr Tok Payload r) ×
           List (VarProd ntSig loopSig arr r) ×
           Option (arr Unit r))
    (w : List Tok) : Prop :=
  (⟨none, tri.1, tri.2.1, tri.2.2⟩ : OpenNTDef ntSig loopSig arr Tok Payload r).MatchesDef M_NT M_Loop w

/-- Helper: `expandNullSeq` preserves `NTSeq.consNotPh` on every emitted `VarProd`. -/
theorem expandNullSeq_consNotPh {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (ph : NTPred ntSig)
    (hNT : ∀ {r} (nid : Idx ntSig r) (vp : VarProd ntSig loopSig arr r),
      vp ∈ (HList.lookup nid nts).vars → vp.seq.consNotPh ph)
    (hLoop : ∀ {acc} (lid : Idx loopSig acc)
      (vp : VarProd ntSig loopSig arr (HList.lookup lid loops).elem),
      vp ∈ (HList.lookup lid loops).vars → vp.seq.consNotPh ph) :
    {x r : Type} → (e : arr Unit x) → (s : NTSeq ntSig loopSig arr x r) →
    s.consNotPh ph →
    ∀ vp ∈ (DGNFNorm.expandNullSeq nts loops e s).2.1, vp.seq.consNotPh ph
  | _, _, _, .nil, _, _, hM => by cases hM
  | _, _, e, .map f rest, hC, vp, hM =>
      expandNullSeq_consNotPh nts loops ph hNT hLoop (Action.actComp f e) rest hC vp hM
  | _, _, e, .cons nid rest, hC, vp, hM => by
      have hCR := hC.2
      simp only [DGNFNorm.expandNullSeq] at hM
      cases hEps : (HList.lookup nid nts).eps with
      | none =>
        simp only [hEps] at hM
        rcases List.mem_map.mp hM with ⟨vp0, hV0, rfl⟩
        exact NTSeq.consNotPh_append vp0.seq _ (hNT nid vp0 hV0) hCR
      | some e2 =>
        simp only [hEps, List.mem_append] at hM
        rcases hM with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨vp0, hV0, rfl⟩
          exact NTSeq.consNotPh_append vp0.seq _ (hNT nid vp0 hV0) hCR
        · exact expandNullSeq_consNotPh nts loops ph hNT hLoop (Action.actPair e e2) rest hCR vp h2
  | _, _, e, .loop lid rest, hCR, vp, hM => by
      simp only [DGNFNorm.expandNullSeq, List.mem_append] at hM
      rcases hM with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨vp0, hV0, rfl⟩
        exact NTSeq.consNotPh_append vp0.seq _ (hLoop lid vp0 hV0) hCR
      · exact expandNullSeq_consNotPh nts loops ph hNT hLoop e rest hCR vp h2

/-- Soundness of `expandNullSeq`: any match of `expandNullSeq` is a valid match of `s` in `st`. -/
theorem expandNullSeq_to_seq (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    {x r : Type} → (e : arr Unit x) → (s : NTSeq st.ntSig st.loopSig arr x r) →
    ∀ w, TripleMatches (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ)
           (DGNFNorm.expandNullSeq st.nts st.loops e s) w →
         MatchesOpen_Seq st Φ s w
  | _, _, _, .nil, w, h => by
      rcases h with ⟨_, rfl⟩ | ⟨_, hM, _⟩ | ⟨_, hM, _⟩
      · rfl
      · cases hM
      · cases hM
  | _, _, e, .map f rest, w, h =>
      expandNullSeq_to_seq st Φ (Action.actComp f e) rest w h
  | _, _, e, .cons nid rest, w, h => by
      dsimp only [TripleMatches, DGNFNorm.expandNullSeq] at h
      have hHead : ∀ (ts : List (TermProd st.ntSig st.loopSig arr Tok Payload _))
          (vs : List (VarProd st.ntSig st.loopSig arr _)),
          ts = (HList.lookup nid st.nts).terms.map (fun tp => ⟨tp.tok, NTSeq.append tp.seq (.map (Action.actPair (Action.actConst e) Action.actId) rest)⟩) →
          vs = (HList.lookup nid st.nts).vars.map (fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map (Action.actPair (Action.actConst e) Action.actId) rest)⟩) →
          ((∃ tp ∈ ts, ∃ w1, w = tp.tok :: w1 ∧ MatchesOpen_Seq st Φ tp.seq w1) ∨
           (∃ vp ∈ vs, ∃ w1 w2, w = w1 ++ w2 ∧ MatchesOpen_NT st Φ vp.varId w1 ∧ MatchesOpen_Seq st Φ vp.seq w2)) →
          MatchesOpen_Seq st Φ (.cons nid rest) w := by
        intro ts vs hts hvs hCase
        subst hts; subst hvs
        rcases hCase with ⟨_, hM, u, rfl, hS⟩ | ⟨_, hM, u1, u2, rfl, hV, hS⟩
        · rcases List.mem_map.mp hM with ⟨tp0, hT0, rfl⟩
          rcases (matchesOpen_seq_append st Φ tp0.seq _ u).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
          exact ⟨tp0.tok :: x1, x2, rfl,
            (matchesOpen_NT_iff st Φ nid _).mpr (.inr (.inr (.inl ⟨tp0, hT0, x1, rfl, hX1⟩))), hX2⟩
        · rcases List.mem_map.mp hM with ⟨vp0, hV0, rfl⟩
          rcases (matchesOpen_seq_append st Φ vp0.seq _ u2).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
          exact ⟨u1 ++ x1, x2, by simp [List.append_assoc],
            (matchesOpen_NT_iff st Φ nid _).mpr (.inr (.inr (.inr ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩))), hX2⟩
      cases hEps : (HList.lookup nid st.nts).eps with
      | none =>
        simp only [hEps, OpenNTDef.MatchesDef, Option.isSome_none, Bool.false_eq_true, false_and, false_or] at h
        exact hHead _ _ rfl rfl h
      | some e2 =>
        simp only [hEps, OpenNTDef.MatchesDef] at h
        rcases h with ⟨hE, rfl⟩ | ⟨tp, hM, u, rfl, hS⟩ | ⟨vp, hM, u1, u2, rfl, hV, hS⟩
        · exact ⟨[], [], rfl,
            (matchesOpen_NT_iff st Φ nid []).mpr (.inr (.inl ⟨by simp [hEps], rfl⟩)),
            expandNullSeq_to_seq st Φ (Action.actPair e e2) rest [] (.inl ⟨hE, rfl⟩)⟩
        · rcases List.mem_append.mp hM with h1 | h2
          · exact hHead _ _ rfl rfl (.inl ⟨tp, h1, u, rfl, hS⟩)
          · exact ⟨[], tp.tok :: u, rfl,
              (matchesOpen_NT_iff st Φ nid []).mpr (.inr (.inl ⟨by simp [hEps], rfl⟩)),
              expandNullSeq_to_seq st Φ (Action.actPair e e2) rest _ (.inr (.inl ⟨tp, h2, u, rfl, hS⟩))⟩
        · rcases List.mem_append.mp hM with h1 | h2
          · exact hHead _ _ rfl rfl (.inr ⟨vp, h1, u1, u2, rfl, hV, hS⟩)
          · exact ⟨[], u1 ++ u2, rfl,
              (matchesOpen_NT_iff st Φ nid []).mpr (.inr (.inl ⟨by simp [hEps], rfl⟩)),
              expandNullSeq_to_seq st Φ (Action.actPair e e2) rest _ (.inr (.inr ⟨vp, h2, u1, u2, rfl, hV, hS⟩))⟩
  | _, _, e, .loop lid rest, w, h => by
      dsimp only [TripleMatches, DGNFNorm.expandNullSeq, OpenNTDef.MatchesDef] at h
      rcases h with ⟨hE, rfl⟩ | ⟨tp, hM, u, rfl, hS⟩ | ⟨vp, hM, u1, u2, rfl, hV, hS⟩
      · exact ⟨[], [], rfl, (matchesOpen_Loop_iff st Φ lid []).mpr (.inl rfl),
          expandNullSeq_to_seq st Φ e rest [] (.inl ⟨hE, rfl⟩)⟩
      · rcases List.mem_append.mp hM with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨tp0, hT0, rfl⟩
          rcases (matchesOpen_seq_append st Φ tp0.seq _ u).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
          rcases hX2 with ⟨y1, y2, rfl, hL, hR⟩
          exact ⟨(tp0.tok :: x1) ++ y1, y2, by simp [List.append_assoc],
            (matchesOpen_Loop_iff st Φ lid _).mpr (.inr ⟨tp0.tok :: x1, y1, rfl, .inl ⟨tp0, hT0, x1, rfl, hX1⟩, hL⟩), hR⟩
        · exact ⟨[], tp.tok :: u, rfl, (matchesOpen_Loop_iff st Φ lid []).mpr (.inl rfl),
            expandNullSeq_to_seq st Φ e rest _ (.inr (.inl ⟨tp, h2, u, rfl, hS⟩))⟩
      · rcases List.mem_append.mp hM with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨vp0, hV0, rfl⟩
          rcases (matchesOpen_seq_append st Φ vp0.seq _ u2).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
          rcases hX2 with ⟨y1, y2, rfl, hL, hR⟩
          exact ⟨(u1 ++ x1) ++ y1, y2, by simp [List.append_assoc],
            (matchesOpen_Loop_iff st Φ lid _).mpr (.inr ⟨u1 ++ x1, y1, rfl, .inr ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩, hL⟩), hR⟩
        · exact ⟨[], u1 ++ u2, rfl, (matchesOpen_Loop_iff st Φ lid []).mpr (.inl rfl),
            expandNullSeq_to_seq st Φ e rest _ (.inr (.inr ⟨vp, h2, u1, u2, rfl, hV, hS⟩))⟩

/-- Completeness of `expandNullSeq`: given one-step unfolding witnesses `(P_NT, P_Loop)`
    targeting `(M_NT, M_Loop)` (matching `st'`), any match of `s` is captured by `expandNullSeq`. -/
theorem seq_to_expandNullSeq
    {st : OpenState arr Tok Payload}
    (M_NT : ∀ {r}, Idx st.ntSig r → TokLang Tok)
    (M_Loop : ∀ {acc}, Idx st.loopSig acc → TokLang Tok)
    (P_NT : ∀ {r}, Idx st.ntSig r → TokLang Tok)
    (P_Loop : ∀ {acc}, Idx st.loopSig acc → TokLang Tok)
    (hPNT_M : ∀ {r} (nid : Idx st.ntSig r) w, P_NT nid w → M_NT nid w)
    (hPLoop_M : ∀ {acc} (lid : Idx st.loopSig acc) w, P_Loop lid w → M_Loop lid w)
    (ph : NTPred st.ntSig)
    (hPNT_unfold : ∀ {r} (nid : Idx st.ntSig r) w, ph.get nid = false → P_NT nid w →
      (HList.lookup nid st.nts).MatchesDef M_NT M_Loop w)
    (hPLoop_unfold : ∀ {acc} (lid : Idx st.loopSig acc) w, P_Loop lid w →
      w = [] ∨ ∃ w1 w2, w = w1 ++ w2 ∧ (HList.lookup lid st.loops).MatchesStep M_NT M_Loop w1 ∧ M_Loop lid w2) :
    {x r : Type} → (e : arr Unit x) → (s : NTSeq st.ntSig st.loopSig arr x r) →
    s.consNotPh ph →
    ∀ w, MatchesSeqN P_NT P_Loop s w →
         TripleMatches M_NT M_Loop (DGNFNorm.expandNullSeq st.nts st.loops e s) w
  | _, _, _, .nil, _, w, h => by
      cases h; exact .inl ⟨rfl, rfl⟩
  | _, _, e, .map f rest, hC, w, h =>
      seq_to_expandNullSeq M_NT M_Loop P_NT P_Loop hPNT_M hPLoop_M ph hPNT_unfold hPLoop_unfold
        (Action.actComp f e) rest hC w h
  | _, _, e, .cons nid rest, hC, w, hSeq => by
      rcases hSeq with ⟨u1, u2, rfl, h1, h2⟩
      have hNidPh := hC.1
      have hCR := hC.2
      have h2M : MatchesSeqN M_NT M_Loop rest u2 := matchesSeqN_mono hPNT_M hPLoop_M rest h2
      have hU1 := hPNT_unfold nid u1 hNidPh h1
      dsimp only [TripleMatches, DGNFNorm.expandNullSeq, OpenNTDef.MatchesDef]
      rcases hU1 with ⟨hEps, rfl⟩ | ⟨tp0, hT0, x1, rfl, hX1⟩ | ⟨vp0, hV0, x1, x2, rfl, hV, hX2⟩
      · cases hLk : (HList.lookup nid st.nts).eps with
        | none => rw [hLk] at hEps; cases hEps
        | some e2 =>
          have ih := seq_to_expandNullSeq M_NT M_Loop P_NT P_Loop hPNT_M hPLoop_M ph hPNT_unfold hPLoop_unfold
            (Action.actPair e e2) rest hCR u2 h2
          rcases ih with ⟨hE, rfl⟩ | ⟨tp, hM, u, rfl, hS⟩ | ⟨vp, hM, y1, y2, rfl, hV, hS⟩
          · exact .inl ⟨hE, rfl⟩
          · exact .inr (.inl ⟨tp, List.mem_append.mpr (.inr hM), u, rfl, hS⟩)
          · exact .inr (.inr ⟨vp, List.mem_append.mpr (.inr hM), y1, y2, rfl, hV, hS⟩)
      · have hApp : MatchesSeqN M_NT M_Loop
            (NTSeq.append tp0.seq (.map (Action.actPair (Action.actConst e) Action.actId) rest)) (x1 ++ u2) :=
          (matchesSeqN_append M_NT M_Loop tp0.seq _ (x1 ++ u2)).mpr ⟨x1, u2, rfl, hX1, h2M⟩
        cases hLk : (HList.lookup nid st.nts).eps with
        | none =>
          exact .inr (.inl ⟨⟨tp0.tok, NTSeq.append tp0.seq _⟩, List.mem_map.mpr ⟨tp0, hT0, rfl⟩,
            x1 ++ u2, rfl, hApp⟩)
        | some _ =>
          exact .inr (.inl ⟨⟨tp0.tok, NTSeq.append tp0.seq _⟩,
            List.mem_append.mpr (.inl (List.mem_map.mpr ⟨tp0, hT0, rfl⟩)),
            x1 ++ u2, rfl, hApp⟩)
      · have hApp : MatchesSeqN M_NT M_Loop
            (NTSeq.append vp0.seq (.map (Action.actPair (Action.actConst e) Action.actId) rest)) (x2 ++ u2) :=
          (matchesSeqN_append M_NT M_Loop vp0.seq _ (x2 ++ u2)).mpr ⟨x2, u2, rfl, hX2, h2M⟩
        cases hLk : (HList.lookup nid st.nts).eps with
        | none =>
          exact .inr (.inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq _⟩,
            List.mem_map.mpr ⟨vp0, hV0, rfl⟩, x1, x2 ++ u2, by simp [List.append_assoc], hV, hApp⟩)
        | some _ =>
          exact .inr (.inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq _⟩,
            List.mem_append.mpr (.inl (List.mem_map.mpr ⟨vp0, hV0, rfl⟩)),
            x1, x2 ++ u2, by simp [List.append_assoc], hV, hApp⟩)
  | _, _, e, .loop lid rest, hCR, w, hSeq => by
      rcases hSeq with ⟨u1, u2, rfl, h1, h2⟩
      have h2M : MatchesSeqN M_NT M_Loop rest u2 := matchesSeqN_mono hPNT_M hPLoop_M rest h2
      dsimp only [TripleMatches, DGNFNorm.expandNullSeq, OpenNTDef.MatchesDef]
      rcases hPLoop_unfold lid u1 h1 with rfl | ⟨x1, x2, rfl, hStep, hL2⟩
      · have ih := seq_to_expandNullSeq M_NT M_Loop P_NT P_Loop hPNT_M hPLoop_M ph hPNT_unfold hPLoop_unfold
          e rest hCR u2 h2
        rcases ih with ⟨hE, rfl⟩ | ⟨tp, hM, u, rfl, hS⟩ | ⟨vp, hM, y1, y2, rfl, hV, hS⟩
        · exact .inl ⟨hE, rfl⟩
        · exact .inr (.inl ⟨tp, List.mem_append.mpr (.inr hM), u, rfl, hS⟩)
        · exact .inr (.inr ⟨vp, List.mem_append.mpr (.inr hM), y1, y2, rfl, hV, hS⟩)
      · have hTail : MatchesSeqN M_NT M_Loop
            (.map (Action.actComp (HList.lookup lid st.loops).step (Action.actPair (Action.actConst e) Action.actId))
                  (.loop lid rest)) (x2 ++ u2) :=
          ⟨x2, u2, rfl, hL2, h2M⟩
        rcases hStep with ⟨tp0, hT0, z, rfl, hZ⟩ | ⟨vp0, hV0, z1, z2, rfl, hV, hZ⟩
        · have hApp : MatchesSeqN M_NT M_Loop (NTSeq.append tp0.seq _) (z ++ (x2 ++ u2)) :=
            (matchesSeqN_append M_NT M_Loop tp0.seq _ _).mpr ⟨z, x2 ++ u2, rfl, hZ, hTail⟩
          exact .inr (.inl ⟨⟨tp0.tok, NTSeq.append tp0.seq _⟩,
            List.mem_append.mpr (.inl (List.mem_map.mpr ⟨tp0, hT0, rfl⟩)),
            z ++ (x2 ++ u2), by simp [List.append_assoc], hApp⟩)
        · have hApp : MatchesSeqN M_NT M_Loop (NTSeq.append vp0.seq _) (z2 ++ (x2 ++ u2)) :=
            (matchesSeqN_append M_NT M_Loop vp0.seq _ _).mpr ⟨z2, x2 ++ u2, rfl, hZ, hTail⟩
          exact .inr (.inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq _⟩,
            List.mem_append.mpr (.inl (List.mem_map.mpr ⟨vp0, hV0, rfl⟩)),
            z1, z2 ++ (x2 ++ u2), by simp [List.append_assoc], hV, hApp⟩)

-- ---------------------------------------------------------------------------
-- Characterization of `expandVars`
-- ---------------------------------------------------------------------------

theorem expandVars_consNotPh {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (boundIds : List Nat) (ph : NTPred ntSig)
    (hNT : ∀ {r} (nid : Idx ntSig r) (vp : VarProd ntSig loopSig arr r),
      vp ∈ (HList.lookup nid nts).vars → vp.seq.consNotPh ph)
    (hLoop : ∀ {acc} (lid : Idx loopSig acc)
      (vp : VarProd ntSig loopSig arr (HList.lookup lid loops).elem),
      vp ∈ (HList.lookup lid loops).vars → vp.seq.consNotPh ph)
    {r : Type} (vars : List (VarProd ntSig loopSig arr r))
    (hVars : ∀ vp ∈ vars, vp.seq.consNotPh ph) :
    ∀ vp' ∈ (DGNFNorm.expandVars nts loops boundIds vars).2.1, vp'.seq.consNotPh ph := by
  induction vars with
  | nil => intro _ h; cases h
  | cons vp rest ih =>
    intro vp' hM
    unfold DGNFNorm.expandVars at hM; dsimp only at hM
    have hVpC := hVars vp (List.Mem.head _)
    have hRest := ih (fun v hv => hVars v (List.Mem.tail _ hv))
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [hB, Bool.not_false, ↓reduceIte, List.mem_cons] at hM
      rcases hM with rfl | hR
      · exact hVpC
      · exact hRest vp' hR
    | true =>
      simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hM
      rcases hM with (hAv | hNull) | hAcc
      · rcases List.mem_map.mp hAv with ⟨av, hA, rfl⟩
        exact NTSeq.consNotPh_append av.seq vp.seq (hNT vp.varId av hA) hVpC
      · cases hEps : (HList.lookup vp.varId nts).eps with
        | none => rw [hEps] at hNull; cases hNull
        | some e =>
          rw [hEps] at hNull
          exact expandNullSeq_consNotPh nts loops ph hNT hLoop e vp.seq hVpC vp' hNull
      · exact hRest vp' hAcc

theorem expandVars_to_orig (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    (boundIds : List Nat) {r : Type}
    (vars : List (VarProd st.ntSig st.loopSig arr r)) (w : List Tok)
    (h : TripleMatches (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ)
           (DGNFNorm.expandVars st.nts st.loops boundIds vars) w) :
    ∃ vp ∈ vars, ∃ w1 w2, w = w1 ++ w2 ∧
      MatchesOpen_NT st Φ vp.varId w1 ∧ MatchesOpen_Seq st Φ vp.seq w2 := by
  induction vars with
  | nil =>
    rcases h with ⟨hE, _⟩ | ⟨_, hM, _⟩ | ⟨_, hM, _⟩
    · cases hE
    · cases hM
    · cases hM
  | cons vp rest ih =>
    unfold TripleMatches DGNFNorm.expandVars at h; dsimp only at h
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [hB, Bool.not_false, ↓reduceIte, OpenNTDef.MatchesDef] at h
      rcases h with ⟨hE, rfl⟩ | ⟨tp, hM, u, rfl, hS⟩ | ⟨vp', hM, u1, u2, rfl, hV, hS⟩
      · rcases ih (.inl ⟨hE, rfl⟩) with ⟨v, hv, w1, w2, hw, hV, hS⟩
        exact ⟨v, List.Mem.tail _ hv, w1, w2, hw, hV, hS⟩
      · rcases ih (.inr (.inl ⟨tp, hM, u, rfl, hS⟩)) with ⟨v, hv, w1, w2, hw, hV, hS⟩
        exact ⟨v, List.Mem.tail _ hv, w1, w2, hw, hV, hS⟩
      · rcases List.mem_cons.mp hM with rfl | hR
        · exact ⟨vp', List.Mem.head _, u1, u2, rfl, hV, hS⟩
        · rcases ih (.inr (.inr ⟨vp', hR, u1, u2, rfl, hV, hS⟩)) with ⟨v, hv, w1, w2, hw, hV', hS'⟩
          exact ⟨v, List.Mem.tail _ hv, w1, w2, hw, hV', hS'⟩
    | true =>
      simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OpenNTDef.MatchesDef] at h
      rcases h with ⟨hE, rfl⟩ | ⟨tp, hM, u, rfl, hS⟩ | ⟨vp', hM, u1, u2, rfl, hV, hS⟩
      · rcases (option_orElse_isSome _ _).mp hE with hNewE | hAccE
        · cases hEps : (HList.lookup vp.varId st.nts).eps with
          | none => simp [hEps] at hNewE
          | some e =>
            simp only [hEps] at hNewE
            exact ⟨vp, List.Mem.head _, [], [], rfl,
              (matchesOpen_NT_iff st Φ vp.varId []).mpr (.inr (.inl ⟨by simp [hEps], rfl⟩)),
              expandNullSeq_to_seq st Φ e vp.seq [] (.inl ⟨hNewE, rfl⟩)⟩
        · rcases ih (.inl ⟨hAccE, rfl⟩) with ⟨v, hv, w1, w2, hw, hV, hS⟩
          exact ⟨v, List.Mem.tail _ hv, w1, w2, hw, hV, hS⟩
      · rcases List.mem_append.mp hM with h12 | hAcc
        · rcases List.mem_append.mp h12 with hNewT | hNullT
          · rcases List.mem_map.mp hNewT with ⟨tp0, hT0, rfl⟩
            rcases (matchesOpen_seq_append st Φ tp0.seq vp.seq u).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
            exact ⟨vp, List.Mem.head _, tp0.tok :: x1, x2, rfl,
              (matchesOpen_NT_iff st Φ vp.varId _).mpr (.inr (.inr (.inl ⟨tp0, hT0, x1, rfl, hX1⟩))), hX2⟩
          · cases hEps : (HList.lookup vp.varId st.nts).eps with
            | none => rw [hEps] at hNullT; cases hNullT
            | some e =>
              rw [hEps] at hNullT
              exact ⟨vp, List.Mem.head _, [], tp.tok :: u, rfl,
                (matchesOpen_NT_iff st Φ vp.varId []).mpr (.inr (.inl ⟨by simp [hEps], rfl⟩)),
                expandNullSeq_to_seq st Φ e vp.seq _ (.inr (.inl ⟨tp, hNullT, u, rfl, hS⟩))⟩
        · rcases ih (.inr (.inl ⟨tp, hAcc, u, rfl, hS⟩)) with ⟨v, hv, w1, w2, hw, hV, hS⟩
          exact ⟨v, List.Mem.tail _ hv, w1, w2, hw, hV, hS⟩
      · rcases List.mem_append.mp hM with h12 | hAcc
        · rcases List.mem_append.mp h12 with hNewV | hNullV
          · rcases List.mem_map.mp hNewV with ⟨av, hAv, rfl⟩
            rcases (matchesOpen_seq_append st Φ av.seq vp.seq u2).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
            exact ⟨vp, List.Mem.head _, u1 ++ x1, x2, by simp [List.append_assoc],
              (matchesOpen_NT_iff st Φ vp.varId _).mpr (.inr (.inr (.inr ⟨av, hAv, u1, x1, rfl, hV, hX1⟩))), hX2⟩
          · cases hEps : (HList.lookup vp.varId st.nts).eps with
            | none => rw [hEps] at hNullV; cases hNullV
            | some e =>
              rw [hEps] at hNullV
              exact ⟨vp, List.Mem.head _, [], u1 ++ u2, rfl,
                (matchesOpen_NT_iff st Φ vp.varId []).mpr (.inr (.inl ⟨by simp [hEps], rfl⟩)),
                expandNullSeq_to_seq st Φ e vp.seq _ (.inr (.inr ⟨vp', hNullV, u1, u2, rfl, hV, hS⟩))⟩
        · rcases ih (.inr (.inr ⟨vp', hAcc, u1, u2, rfl, hV, hS⟩)) with ⟨v, hv, w1, w2, hw, hV', hS'⟩
          exact ⟨v, List.Mem.tail _ hv, w1, w2, hw, hV', hS'⟩

theorem orig_to_expandVars
    {st : OpenState arr Tok Payload} (boundIds : List Nat)
    (M_NT : ∀ {r}, Idx st.ntSig r → TokLang Tok)
    (M_Loop : ∀ {acc}, Idx st.loopSig acc → TokLang Tok)
    (P_NT : ∀ {r}, Idx st.ntSig r → TokLang Tok)
    (P_Loop : ∀ {acc}, Idx st.loopSig acc → TokLang Tok)
    (hPNT_M : ∀ {r} (nid : Idx st.ntSig r) w, P_NT nid w → M_NT nid w)
    (hPLoop_M : ∀ {acc} (lid : Idx st.loopSig acc) w, P_Loop lid w → M_Loop lid w)
    (ph : NTPred st.ntSig)
    (hBoundNotPh : ∀ {r} (nid : Idx st.ntSig r), boundIds.contains nid.toNat = true → ph.get nid = false)
    (hPNT_unfold : ∀ {r} (nid : Idx st.ntSig r) w, ph.get nid = false → P_NT nid w →
      (HList.lookup nid st.nts).MatchesDef M_NT M_Loop w)
    (hPLoop_unfold : ∀ {acc} (lid : Idx st.loopSig acc) w, P_Loop lid w →
      w = [] ∨ ∃ w1 w2, w = w1 ++ w2 ∧ (HList.lookup lid st.loops).MatchesStep M_NT M_Loop w1 ∧ M_Loop lid w2)
    {r : Type} (vars : List (VarProd st.ntSig st.loopSig arr r))
    (vp : VarProd st.ntSig st.loopSig arr r) (hMem : vp ∈ vars)
    (hCons : vp.seq.consNotPh ph)
    (w1 w2 : List Tok) (hV : P_NT vp.varId w1) (hS : MatchesSeqN P_NT P_Loop vp.seq w2) :
    TripleMatches M_NT M_Loop (DGNFNorm.expandVars st.nts st.loops boundIds vars) (w1 ++ w2) := by
  induction vars with
  | nil => cases hMem
  | cons v rest ih =>
    unfold TripleMatches DGNFNorm.expandVars; dsimp only
    cases hMem with
    | head =>
      have hSM : MatchesSeqN M_NT M_Loop vp.seq w2 := matchesSeqN_mono hPNT_M hPLoop_M vp.seq hS
      cases hB : boundIds.contains vp.varId.toNat with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, OpenNTDef.MatchesDef]
        exact .inr (.inr ⟨vp, List.Mem.head _, w1, w2, rfl, hPNT_M _ _ hV, hSM⟩)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OpenNTDef.MatchesDef]
        rcases hPNT_unfold vp.varId w1 (hBoundNotPh vp.varId hB) hV with
          ⟨hEps, rfl⟩ | ⟨tp0, hT0, u1, rfl, hU1⟩ | ⟨av, hAv, u1, u2, rfl, hAvV, hU2⟩
        · cases hLk : (HList.lookup vp.varId st.nts).eps with
          | none => rw [hLk] at hEps; cases hEps
          | some e =>
            simp only [List.nil_append]
            have hNS := seq_to_expandNullSeq M_NT M_Loop P_NT P_Loop hPNT_M hPLoop_M ph
              hPNT_unfold hPLoop_unfold e vp.seq hCons w2 hS
            rcases hNS with ⟨hE, rfl⟩ | ⟨tp, hM, u, rfl, hSeq⟩ | ⟨vp', hM, y1, y2, rfl, hV', hSeq⟩
            · exact .inl ⟨(option_orElse_isSome _ _).mpr (.inl hE), rfl⟩
            · exact .inr (.inl ⟨tp, List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hM))), u, rfl, hSeq⟩)
            · exact .inr (.inr ⟨vp', List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hM))), y1, y2, rfl, hV', hSeq⟩)
        · exact .inr (.inl ⟨⟨tp0.tok, NTSeq.append tp0.seq vp.seq⟩,
            List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨tp0, hT0, rfl⟩)))),
            u1 ++ w2, rfl, (matchesSeqN_append M_NT M_Loop tp0.seq vp.seq _).mpr ⟨u1, w2, rfl, hU1, hSM⟩⟩)
        · exact .inr (.inr ⟨⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩,
            List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨av, hAv, rfl⟩)))),
            u1, u2 ++ w2, by simp [List.append_assoc], hAvV,
            (matchesSeqN_append M_NT M_Loop av.seq vp.seq _).mpr ⟨u2, w2, rfl, hU2, hSM⟩⟩)
    | tail _ hIn =>
      have hRec := ih hIn
      cases hB : boundIds.contains v.varId.toNat with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, OpenNTDef.MatchesDef]
        rcases hRec with ⟨hE, hw⟩ | ⟨tp, hM, u, hw, hSeq⟩ | ⟨vp', hM, y1, y2, hw, hV', hSeq⟩
        · exact .inl ⟨hE, hw⟩
        · exact .inr (.inl ⟨tp, hM, u, hw, hSeq⟩)
        · exact .inr (.inr ⟨vp', List.Mem.tail _ hM, y1, y2, hw, hV', hSeq⟩)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, OpenNTDef.MatchesDef]
        rcases hRec with ⟨hE, hw⟩ | ⟨tp, hM, u, hw, hSeq⟩ | ⟨vp', hM, y1, y2, hw, hV', hSeq⟩
        · exact .inl ⟨(option_orElse_isSome _ _).mpr (.inr hE), hw⟩
        · exact .inr (.inl ⟨tp, List.mem_append.mpr (.inr hM), u, hw, hSeq⟩)
        · exact .inr (.inr ⟨vp', List.mem_append.mpr (.inr hM), y1, y2, hw, hV', hSeq⟩)

-- ---------------------------------------------------------------------------
-- Single-NT substitution (`substOneNT`), right-to-left `elimNTsAux`, and loop pass
-- ---------------------------------------------------------------------------

/-- State obtained by applying `substNTDef` to a single nonterminal `nid`. -/
abbrev substOneNT (st : OpenState arr Tok Payload) (boundIds : List Nat)
    {r : Type} (nid : Idx st.ntSig r) : OpenState arr Tok Payload :=
  ⟨st.ntSig, st.loopSig,
   DGNFNorm.hupdate nid (DGNFNorm.substNTDef st.nts st.loops boundIds (HList.lookup nid st.nts)) st.nts,
   st.loops⟩

theorem substOneNT_consNotPh {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    (boundIds : List Nat) {r : Type} (nid : Idx st.ntSig r)
    (hNT : ∀ {r'} (i : Idx st.ntSig r') (vp : VarProd st.ntSig st.loopSig arr r'),
      vp ∈ (HList.lookup i st.nts).vars → vp.seq.consNotPh ph)
    (hLoop : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → vp.seq.consNotPh ph) :
    ∀ {r'} (i : Idx st.ntSig r') (vp : VarProd st.ntSig st.loopSig arr r'),
      vp ∈ (HList.lookup i (substOneNT st boundIds nid).nts).vars → vp.seq.consNotPh ph := by
  intro r' i vp hM
  by_cases hEq : nid.toNat = i.toNat
  · rcases idx_toNat_eq nid i hEq with ⟨hTy, hIdx⟩
    cases hTy; dsimp only at hIdx; subst hIdx
    rw [lookup_hupdate_same] at hM
    exact expandVars_consNotPh st.nts st.loops boundIds ph hNT hLoop _ (hNT nid) vp hM
  · rw [lookup_hupdate_ne nid i hEq] at hM
    exact hNT i vp hM

theorem substOneNT_phEmpty {st : OpenState arr Tok Payload} (boundIds : List Nat)
    {r r' : Type} (nid : Idx st.ntSig r) (i : Idx st.ntSig r')
    (hE : HList.lookup i st.nts = OpenNTDef.empty) :
    HList.lookup i (substOneNT st boundIds nid).nts = OpenNTDef.empty := by
  by_cases hEq : nid.toNat = i.toNat
  · rcases idx_toNat_eq nid i hEq with ⟨hTy, hIdx⟩
    cases hTy; dsimp only at hIdx; subst hIdx
    rw [lookup_hupdate_same, hE]; rfl
  · rw [lookup_hupdate_ne nid i hEq]; exact hE

theorem substOneNT_ntVarsEmpty {st : OpenState arr Tok Payload} (boundIds : List Nat)
    {r r' : Type} (nid : Idx st.ntSig r) (i : Idx st.ntSig r')
    (hE : (HList.lookup i st.nts).vars = []) :
    (HList.lookup i (substOneNT st boundIds nid).nts).vars = [] := by
  by_cases hEq : nid.toNat = i.toNat
  · rcases idx_toNat_eq nid i hEq with ⟨hTy, hIdx⟩
    cases hTy; dsimp only at hIdx; subst hIdx
    rw [lookup_hupdate_same]
    simp [DGNFNorm.substNTDef, hE, DGNFNorm.expandVars]
  · rw [lookup_hupdate_ne nid i hEq]; exact hE

theorem substOneNT_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    (boundIds : List Nat) (ph : NTPred st.ntSig)
    (hV : OracleValid ph Φ)
    (hBoundNotPh : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → ph.get i = false)
    (hCons : ∀ {r} (i : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup i st.nts).vars → vp.seq.consNotPh ph)
    {r0 : Type} (nid0 : Idx st.ntSig r0) :
    let st' := substOneNT st boundIds nid0
    (∀ {r} (i : Idx st.ntSig r) w, MatchesOpen_NT st' Φ i w ↔ MatchesOpen_NT st Φ i w) ∧
    (∀ {acc} (l : Idx st.loopSig acc) w, MatchesOpen_Loop st' Φ l w ↔ MatchesOpen_Loop st Φ l w) := by
  intro st'
  have hFwd : (∀ {r} (i : Idx st.ntSig r) w, MatchesOpen_NT st' Φ i w → MatchesOpen_NT st Φ i w) ∧
              (∀ {acc} (l : Idx st.loopSig acc) w, MatchesOpen_Loop st' Φ l w → MatchesOpen_Loop st Φ l w) := by
    apply matchesOpen_ind st' Φ (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ)
    · intro r i L w hO hL
      exact (matchesOpen_NT_iff st Φ i w).mpr (.inl ⟨L, hO, hL⟩)
    · intro r i w hD
      rw [matchesOpen_NT_iff]
      refine .inr ?_
      by_cases hEq : nid0.toNat = i.toNat
      · rcases idx_toNat_eq nid0 i hEq with ⟨hTy, hIdx⟩
        cases hTy; dsimp only at hIdx; subst hIdx
        dsimp only [st', substOneNT] at hD
        rw [lookup_hupdate_same] at hD
        dsimp only [OpenNTDef.MatchesDef, DGNFNorm.substNTDef] at hD
        rcases hD with ⟨hEps, rfl⟩ | ⟨tp, hM, u, rfl, hS⟩ | ⟨vp', hM, u1, u2, rfl, hV', hS⟩
        · rcases (option_orElse_isSome _ _).mp hEps with hOrig | hExp
          · exact .inl ⟨hOrig, rfl⟩
          · rcases expandVars_to_orig st Φ boundIds _ [] (.inl ⟨hExp, rfl⟩) with ⟨vp, hVp, w1, w2, hw, hV1, hS1⟩
            exact .inr (.inr ⟨vp, hVp, w1, w2, hw, hV1, hS1⟩)
        · rcases List.mem_append.mp hM with hOrig | hExp
          · exact .inr (.inl ⟨tp, hOrig, u, rfl, hS⟩)
          · rcases expandVars_to_orig st Φ boundIds _ _ (.inr (.inl ⟨tp, hExp, u, rfl, hS⟩)) with ⟨vp, hVp, w1, w2, hw, hV1, hS1⟩
            exact .inr (.inr ⟨vp, hVp, w1, w2, hw, hV1, hS1⟩)
        · rcases expandVars_to_orig st Φ boundIds _ _ (.inr (.inr ⟨vp', hM, u1, u2, rfl, hV', hS⟩)) with ⟨vp, hVp, w1, w2, hw, hV1, hS1⟩
          exact .inr (.inr ⟨vp, hVp, w1, w2, hw, hV1, hS1⟩)
      · dsimp only [st', substOneNT] at hD
        rw [lookup_hupdate_ne nid0 i hEq] at hD
        exact hD
    · intro acc l; exact (matchesOpen_Loop_iff st Φ l []).mpr (.inl rfl)
    · intro acc l w1 w2 hS hR
      exact (matchesOpen_Loop_iff st Φ l _).mpr (.inr ⟨w1, w2, rfl, hS, hR⟩)
  have hBwd : (∀ {r} (i : Idx st.ntSig r) w, MatchesOpen_NT st Φ i w → MatchesOpen_NT st' Φ i w) ∧
              (∀ {acc} (l : Idx st.loopSig acc) w, MatchesOpen_Loop st Φ l w → MatchesOpen_Loop st' Φ l w) := by
    have hInd := matchesOpen_ind st Φ
      (fun i w => MatchesOpen_NT st' Φ i w ∧
        (ph.get i = false → (HList.lookup i st.nts).MatchesDef (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w))
      (fun l w => MatchesOpen_Loop st' Φ l w ∧
        (w = [] ∨ ∃ w1 w2, w = w1 ++ w2 ∧
          (HList.lookup l st.loops).MatchesStep (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w1 ∧
          MatchesOpen_Loop st' Φ l w2))
      (by
        intro r i L w hO hL
        refine ⟨(matchesOpen_NT_iff st' Φ i w).mpr (.inl ⟨L, hO, hL⟩), fun hF => ?_⟩
        rw [hV i hF] at hO; cases hO)
      (by
        intro r i w hD
        have hD' : (HList.lookup i st.nts).MatchesDef (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w :=
          matchesDef_mono (fun _ _ h => h.1) (fun _ _ h => h.1) hD
        refine ⟨?_, fun _ => hD'⟩
        rw [matchesOpen_NT_iff]
        refine .inr ?_
        by_cases hEq : nid0.toNat = i.toNat
        · rcases idx_toNat_eq nid0 i hEq with ⟨hTy, hIdx⟩
          cases hTy; dsimp only at hIdx; subst hIdx
          dsimp only [st', substOneNT]
          rw [lookup_hupdate_same]
          dsimp only [OpenNTDef.MatchesDef, DGNFNorm.substNTDef]
          rcases hD with ⟨hEps, rfl⟩ | ⟨tp, hM, u, rfl, hS⟩ | ⟨vp, hM, u1, u2, rfl, hVp, hS⟩
          · exact .inl ⟨(option_orElse_isSome _ _).mpr (.inl hEps), rfl⟩
          · exact .inr (.inl ⟨tp, List.mem_append.mpr (.inl hM), u, rfl,
              matchesSeqN_mono (fun _ _ h => h.1) (fun _ _ h => h.1) tp.seq hS⟩)
          · have hEx := orig_to_expandVars (st := st) boundIds
              (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) _ _
              (fun _ _ h => h.1) (fun _ _ h => h.1) ph hBoundNotPh
              (fun _ _ hF h => h.2 hF) (fun _ _ h => h.2)
              (HList.lookup nid0 st.nts).vars vp hM (hCons nid0 vp hM) u1 u2 hVp hS
            rcases hEx with ⟨hE, hw⟩ | ⟨tp, hMt, u, hw, hSeq⟩ | ⟨vp', hMv, y1, y2, hw, hV', hSeq⟩
            · exact .inl ⟨(option_orElse_isSome _ _).mpr (.inr hE), hw⟩
            · exact .inr (.inl ⟨tp, List.mem_append.mpr (.inr hMt), u, hw, hSeq⟩)
            · exact .inr (.inr ⟨vp', hMv, y1, y2, hw, hV', hSeq⟩)
        · dsimp only [st', substOneNT]
          rw [lookup_hupdate_ne nid0 i hEq]
          exact hD')
      (fun l => ⟨(matchesOpen_Loop_iff st' Φ l []).mpr (.inl rfl), .inl rfl⟩)
      (by
        intro acc l w1 w2 hS hR
        have hS' : (HList.lookup l st.loops).MatchesStep (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w1 :=
          matchesStep_mono (fun _ _ h => h.1) (fun _ _ h => h.1) hS
        exact ⟨(matchesOpen_Loop_iff st' Φ l _).mpr (.inr ⟨w1, w2, rfl, hS', hR.1⟩),
               .inr ⟨w1, w2, rfl, hS', hR.1⟩⟩)
    exact ⟨fun i w h => (hInd.1 i w h).1, fun l w h => (hInd.2 l w h).1⟩
  exact ⟨fun i w => ⟨hFwd.1 i w, hBwd.1 i w⟩, fun l w => ⟨hFwd.2 l w, hBwd.2 l w⟩⟩

/-- State after running `elimNTsAux` over a renaming `f : Ren sub st.ntSig`. -/
abbrev elimNTsAuxState (st : OpenState arr Tok Payload) (boundIds : List Nat)
    {sub : List Type} (f : Ren sub st.ntSig) : OpenState arr Tok Payload :=
  ⟨st.ntSig, st.loopSig, DGNFNorm.elimNTsAux boundIds st.loops st.nts f, st.loops⟩

theorem elimNTsAux_invs (st : OpenState arr Tok Payload) (boundIds : List Nat)
    (ph : NTPred st.ntSig)
    (hNT : ∀ {r} (i : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup i st.nts).vars → vp.seq.consNotPh ph)
    (hLoop : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → vp.seq.consNotPh ph) :
    {sub : List Type} → (f : Ren sub st.ntSig) →
    let st' := elimNTsAuxState st boundIds f
    (∀ {r} (i : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup i st'.nts).vars → vp.seq.consNotPh ph) ∧
    (∀ {r} (i : Idx st.ntSig r), HList.lookup i st.nts = OpenNTDef.empty →
      HList.lookup i st'.nts = OpenNTDef.empty) ∧
    (∀ {r} (i : Idx st.ntSig r), (HList.lookup i st.nts).vars = [] →
      (HList.lookup i st'.nts).vars = [])
  | [], _ => ⟨hNT, fun _ h => h, fun _ h => h⟩
  | _ :: _, f => by
      have ⟨hC', hE', hV'⟩ := elimNTsAux_invs st boundIds ph hNT hLoop (fun j => f (.there j))
      let stMid := elimNTsAuxState st boundIds (fun j => f (.there j))
      change (∀ {r} (i : Idx stMid.ntSig r) (vp : VarProd stMid.ntSig stMid.loopSig arr r),
                vp ∈ (HList.lookup i (substOneNT stMid boundIds (f .here)).nts).vars → vp.seq.consNotPh ph) ∧
             (∀ {r} (i : Idx stMid.ntSig r), HList.lookup i st.nts = OpenNTDef.empty →
                HList.lookup i (substOneNT stMid boundIds (f .here)).nts = OpenNTDef.empty) ∧
             (∀ {r} (i : Idx stMid.ntSig r), (HList.lookup i st.nts).vars = [] →
                (HList.lookup i (substOneNT stMid boundIds (f .here)).nts).vars = [])
      refine ⟨substOneNT_consNotPh (st := stMid) boundIds (f .here) hC' hLoop,
              fun i hE => substOneNT_phEmpty (st := stMid) boundIds (f .here) i (hE' i hE),
              fun i hV => substOneNT_ntVarsEmpty (st := stMid) boundIds (f .here) i (hV' i hV)⟩

theorem elimNTsAux_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    (boundIds : List Nat) (ph : NTPred st.ntSig)
    (hV : OracleValid ph Φ)
    (hBoundNotPh : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → ph.get i = false)
    (hNT : ∀ {r} (i : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup i st.nts).vars → vp.seq.consNotPh ph)
    (hLoop : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → vp.seq.consNotPh ph) :
    {sub : List Type} → (f : Ren sub st.ntSig) →
    let st' := elimNTsAuxState st boundIds f
    (∀ {r} (i : Idx st.ntSig r) w, MatchesOpen_NT st' Φ i w ↔ MatchesOpen_NT st Φ i w) ∧
    (∀ {acc} (l : Idx st.loopSig acc) w, MatchesOpen_Loop st' Φ l w ↔ MatchesOpen_Loop st Φ l w)
  | [], _ => ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | _ :: _, f => by
      have ih := elimNTsAux_iff st Φ boundIds ph hV hBoundNotPh hNT hLoop (fun j => f (.there j))
      have ⟨hC', _, _⟩ := elimNTsAux_invs st boundIds ph hNT hLoop (fun j => f (.there j))
      let stMid := elimNTsAuxState st boundIds (fun j => f (.there j))
      have hStep := substOneNT_iff stMid Φ boundIds ph hV hBoundNotPh hC' (f .here)
      change (∀ {r} (i : Idx stMid.ntSig r) w,
                MatchesOpen_NT (substOneNT stMid boundIds (f .here)) Φ i w ↔ MatchesOpen_NT st Φ i w) ∧
             (∀ {acc} (l : Idx stMid.loopSig acc) w,
                MatchesOpen_Loop (substOneNT stMid boundIds (f .here)) Φ l w ↔ MatchesOpen_Loop st Φ l w)
      exact ⟨fun i w => (hStep.1 i w).trans (ih.1 i w),
             fun l w => (hStep.2 l w).trans (ih.2 l w)⟩

/-- State obtained by applying `substLoopDef` across all loops in `st`. -/
abbrev elimLoopsState (st : OpenState arr Tok Payload) (boundIds : List Nat) :
    OpenState arr Tok Payload :=
  ⟨st.ntSig, st.loopSig, st.nts, HList.map (DGNFNorm.substLoopDef st.nts st.loops boundIds) st.loops⟩

theorem elimLoops_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    (boundIds : List Nat) (ph : NTPred st.ntSig)
    (hV : OracleValid ph Φ)
    (hBoundNotPh : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → ph.get i = false)
    (hLoop : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → vp.seq.consNotPh ph) :
    let st' := elimLoopsState st boundIds
    (∀ {r} (i : Idx st.ntSig r) w, MatchesOpen_NT st' Φ i w ↔ MatchesOpen_NT st Φ i w) ∧
    (∀ {acc} (l : Idx st.loopSig acc) w, MatchesOpen_Loop st' Φ l w ↔ MatchesOpen_Loop st Φ l w) := by
  intro st'
  have hFwd : (∀ {r} (i : Idx st.ntSig r) w, MatchesOpen_NT st' Φ i w → MatchesOpen_NT st Φ i w) ∧
              (∀ {acc} (l : Idx st.loopSig acc) w, MatchesOpen_Loop st' Φ l w → MatchesOpen_Loop st Φ l w) := by
    apply matchesOpen_ind st' Φ (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ)
    · intro r i L w hO hL; exact (matchesOpen_NT_iff st Φ i w).mpr (.inl ⟨L, hO, hL⟩)
    · intro r i w hD; exact (matchesOpen_NT_iff st Φ i w).mpr (.inr hD)
    · intro acc l; exact (matchesOpen_Loop_iff st Φ l []).mpr (.inl rfl)
    · intro acc l w1 w2 hS hR
      have hGo : ∀ (d : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
          d = DGNFNorm.substLoopDef st.nts st.loops boundIds (HList.lookup l st.loops) →
          d.MatchesStep (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) w1 →
          (HList.lookup l st.loops).MatchesStep (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) w1 := by
        intro d hd hStep
        subst hd
        dsimp only [OpenLoopDef.MatchesStep, DGNFNorm.substLoopDef] at hStep
        rcases hStep with ⟨tp, hM, u, rfl, hSeq⟩ | ⟨vp', hM, u1, u2, rfl, hV', hSeq⟩
        · rcases List.mem_append.mp hM with hOrig | hExp
          · exact .inl ⟨tp, hOrig, u, rfl, hSeq⟩
          · rcases expandVars_to_orig st Φ boundIds _ _ (.inr (.inl ⟨tp, hExp, u, rfl, hSeq⟩)) with
              ⟨vp, hVp, x1, x2, hw, hV1, hS1⟩
            exact .inr ⟨vp, hVp, x1, x2, hw, hV1, hS1⟩
        · rcases expandVars_to_orig st Φ boundIds _ _ (.inr (.inr ⟨vp', hM, u1, u2, rfl, hV', hSeq⟩)) with
            ⟨vp, hVp, x1, x2, hw, hV1, hS1⟩
          exact .inr ⟨vp, hVp, x1, x2, hw, hV1, hS1⟩
      exact (matchesOpen_Loop_iff st Φ l _).mpr (.inr ⟨w1, w2, rfl,
        hGo _ (lookup_hlist_map _ l st.loops) hS, hR⟩)
  have hBwd : (∀ {r} (i : Idx st.ntSig r) w, MatchesOpen_NT st Φ i w → MatchesOpen_NT st' Φ i w) ∧
              (∀ {acc} (l : Idx st.loopSig acc) w, MatchesOpen_Loop st Φ l w → MatchesOpen_Loop st' Φ l w) := by
    have hInd := matchesOpen_ind st Φ
      (fun i w => MatchesOpen_NT st' Φ i w ∧
        (ph.get i = false → (HList.lookup i st.nts).MatchesDef (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w))
      (fun l w => MatchesOpen_Loop st' Φ l w ∧
        (w = [] ∨ ∃ w1 w2, w = w1 ++ w2 ∧
          (HList.lookup l st.loops).MatchesStep (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w1 ∧
          MatchesOpen_Loop st' Φ l w2))
      (by
        intro r i L w hO hL
        refine ⟨(matchesOpen_NT_iff st' Φ i w).mpr (.inl ⟨L, hO, hL⟩), fun hF => ?_⟩
        rw [hV i hF] at hO; cases hO)
      (by
        intro r i w hD
        have hD' : (HList.lookup i st.nts).MatchesDef (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w :=
          matchesDef_mono (fun _ _ h => h.1) (fun _ _ h => h.1) hD
        exact ⟨(matchesOpen_NT_iff st' Φ i w).mpr (.inr hD'), fun _ => hD'⟩)
      (fun l => ⟨(matchesOpen_Loop_iff st' Φ l []).mpr (.inl rfl), .inl rfl⟩)
      (by
        intro acc l w1 w2 hS hR
        have hS' : (HList.lookup l st.loops).MatchesStep (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w1 :=
          matchesStep_mono (fun _ _ h => h.1) (fun _ _ h => h.1) hS
        refine ⟨?_, .inr ⟨w1, w2, rfl, hS', hR.1⟩⟩
        have hStepE : w1 = [] ∨
            (HList.lookup l st'.loops).MatchesStep (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w1 := by
          have hGo : ∀ (d : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
              d = DGNFNorm.substLoopDef st.nts st.loops boundIds (HList.lookup l st.loops) →
              w1 = [] ∨ d.MatchesStep (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) w1 := by
            intro d hd
            subst hd
            dsimp only [OpenLoopDef.MatchesStep, DGNFNorm.substLoopDef]
            rcases hS with ⟨tp, hM, u, rfl, hSeq⟩ | ⟨vp, hM, u1, u2, rfl, hVp, hSeq⟩
            · exact .inr (.inl ⟨tp, List.mem_append.mpr (.inl hM), u, rfl,
                matchesSeqN_mono (fun _ _ h => h.1) (fun _ _ h => h.1) tp.seq hSeq⟩)
            · have hEx := orig_to_expandVars (st := st) boundIds
                (MatchesOpen_NT st' Φ) (MatchesOpen_Loop st' Φ) _ _
                (fun _ _ h => h.1) (fun _ _ h => h.1) ph hBoundNotPh
                (fun _ _ hF h => h.2 hF) (fun _ _ h => h.2)
                (HList.lookup l st.loops).vars vp hM (hLoop l vp hM) u1 u2 hVp hSeq
              rcases hEx with ⟨_, hw⟩ | ⟨tp, hMt, u, hw, hSq⟩ | ⟨vp', hMv, y1, y2, hw, hV', hSq⟩
              · exact .inl hw
              · exact .inr (.inl ⟨tp, List.mem_append.mpr (.inr hMt), u, hw, hSq⟩)
              · exact .inr (.inr ⟨vp', hMv, y1, y2, hw, hV', hSq⟩)
          exact hGo _ (lookup_hlist_map _ l st.loops)
        rcases hStepE with rfl | hSt'
        · exact hR.1
        · exact (matchesOpen_Loop_iff st' Φ l _).mpr (.inr ⟨w1, w2, rfl, hSt', hR.1⟩))
    exact ⟨fun i w h => (hInd.1 i w h).1, fun l w h => (hInd.2 l w h).1⟩
  exact ⟨fun i w => ⟨hFwd.1 i w, hBwd.1 i w⟩, fun l w => ⟨hFwd.2 l w, hBwd.2 l w⟩⟩

/-- The `OpenState` obtained after running `DGNFNorm.eliminatePlaceholders`. -/
abbrev elimState (st : OpenState arr Tok Payload) (boundIds : List Nat) :
    OpenState arr Tok Payload :=
  ⟨st.ntSig, st.loopSig,
   (DGNFNorm.eliminatePlaceholders st.nts st.loops boundIds).1,
   (DGNFNorm.eliminatePlaceholders st.nts st.loops boundIds).2⟩

/-- Bidirectional semantic preservation of full LL(1) `DGNFNorm.eliminatePlaceholders`. -/
theorem eliminatePlaceholders_NT_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    (boundIds : List Nat) (ph : NTPred st.ntSig)
    (hV : OracleValid ph Φ)
    (hBoundNotPh : ∀ {r} (i : Idx st.ntSig r), boundIds.contains i.toNat = true → ph.get i = false)
    (hNT : ∀ {r} (i : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup i st.nts).vars → vp.seq.consNotPh ph)
    (hLoop : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → vp.seq.consNotPh ph)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT (elimState st boundIds) Φ nid w ↔ MatchesOpen_NT st Φ nid w := by
  let st1 := elimNTsAuxState st boundIds Ren.id
  have h1 := elimNTsAux_iff st Φ boundIds ph hV hBoundNotPh hNT hLoop Ren.id
  have h2 := elimLoops_iff st1 Φ boundIds ph hV hBoundNotPh hLoop
  exact (h2.1 nid w).trans (h1.1 nid w)

theorem elimState_invs (st : OpenState arr Tok Payload) (boundIds : List Nat)
    (ph : NTPred st.ntSig)
    (hNT : ∀ {r} (i : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup i st.nts).vars → vp.seq.consNotPh ph)
    (hLoop : ∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
      vp ∈ (HList.lookup lid st.loops).vars → vp.seq.consNotPh ph) :
    (∀ {r} (i : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
      vp ∈ (HList.lookup i (elimState st boundIds).nts).vars → vp.seq.consNotPh ph) ∧
    (∀ {acc} (lid : Idx st.loopSig acc)
      (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid (elimState st boundIds).loops).elem),
      vp ∈ (HList.lookup lid (elimState st boundIds).loops).vars → vp.seq.consNotPh ph) ∧
    (∀ {r} (i : Idx st.ntSig r), HList.lookup i st.nts = OpenNTDef.empty →
      HList.lookup i (elimState st boundIds).nts = OpenNTDef.empty) ∧
    (∀ {r} (i : Idx st.ntSig r), (HList.lookup i st.nts).vars = [] →
      (HList.lookup i (elimState st boundIds).nts).vars = []) := by
  have ⟨hC1, hE1, hV1⟩ := elimNTsAux_invs st boundIds ph hNT hLoop Ren.id
  refine ⟨hC1, ?_, hE1, hV1⟩
  intro acc lid vp hM
  let nts1 := DGNFNorm.elimNTsAux boundIds st.loops st.nts Ren.id
  have hGo : ∀ (d : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
      d = DGNFNorm.substLoopDef nts1 st.loops boundIds (HList.lookup lid st.loops) →
      ∀ vp' : VarProd st.ntSig st.loopSig arr d.elem, vp' ∈ d.vars → vp'.seq.consNotPh ph := by
    intro d hd vp' hM'
    subst hd
    exact expandVars_consNotPh nts1 st.loops boundIds ph hC1 hLoop _ (hLoop lid) vp' hM'
  exact hGo _ (lookup_hlist_map _ lid st.loops) vp hM

end ElimSection
end Lasp
