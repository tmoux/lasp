import Lasp.Proofs.DGNF.OpenSem

/-!
# Lasp.Proofs.DGNF.NormPost

Shared semantic postcondition structures (`NormPostData`, `NormPost`, `NormRecPostData`,
`NormRecPost`), lifting lemmas, and monotonic state-extension combinators (`StateExt`)
for standalone per-constructor DGNF normalization soundness proofs.
-/

namespace Lasp

section NormPostSection
variable {arr : Type → Type → Type} {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

theorem langSatisfies_of_sub {L1 L2 : TokLang Tok} {tp : Tp Tok}
    (hSub : ∀ w, L1 w → L2 w) (hSat : LangSatisfies L2 tp) : LangSatisfies L1 tp :=
  ⟨fun h => hSat.1 (hSub [] h), fun t rest h => hSat.2 t rest (hSub (t :: rest) h)⟩

theorem isEmptyType_no_match {ctx : List Type} {Γ : CtxTp Tok ctx} {ρ : LangEnv Tok ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok}
    (hEnv : EnvSatisfies ρ Γ) (hTy : HasType Γ g tp)
    (hEmpty : Tp.isEmptyType tp = true) (w : List Tok) :
    ¬ MatchesG ρ g w := by
  intro hw
  have hSat := hasType_sound hEnv hTy
  have hEmp := Tp.isEmptyType_sound hEmpty
  cases w with
  | nil => rw [hSat.1 hw] at hEmp; cases hEmp.1
  | cons t rest => have hF := hEmp.2 t; rw [hSat.2 t rest hw] at hF; cases hF

omit [DecidableEq Tok] in
theorem allGuarded_lookup :
    {recs : List Type} → {tps : CtxTp Tok recs} →
    allGuarded tps = true →
    {α : Type} → (i : Idx recs α) →
    (CtxTp.lookup i tps).guarded = true
  | _ :: _, .cons t _, hG, _, .here => by
    simp only [allGuarded, Bool.and_eq_true] at hG; exact hG.1
  | _ :: _, .cons _ _, hG, _, .there i' => by
    simp only [allGuarded, Bool.and_eq_true] at hG
    exact allGuarded_lookup hG.2 i'

omit [DecidableEq Tok] in
theorem unmarkGuarded_lookup_guarded :
    {recs : List Type} → (tps : CtxTp Tok recs) →
    {α : Type} → (i : Idx recs α) →
    (CtxTp.lookup i (unmarkGuarded tps)).guarded = false
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ ts, _, .there i' => unmarkGuarded_lookup_guarded ts i'

/-- Semantic postcondition for normalizing a single `AnnGrammar`. -/
structure NormPostData [Action arr]
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (g : Grammar arr Tok Payload ctx α)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    (k : Nat) (ph' : NTPred res.st.ntSig) : Prop where
  hShift   : ShiftRen k res.ren
  hSt'     : StateInv res.st ph'
  phPres   : ∀ {r} (nid : Idx st.ntSig r), ph'.get (res.ren nid) = ph.get nid
  valNotPh : ph'.get res.val = false
  sem      : ∀ (Φ' : Oracle Tok res.st.ntSig), OracleValid ph' Φ' →
    (∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT res.st Φ' (res.ren nid) w ↔ MatchesOpen_NT st (Φ'.pullback res.ren) nid w) ∧
    (∀ (ρ : LangEnv Tok ctx), EnvSatisfies ρ Γ → EnvSemInv st (Φ'.pullback res.ren) ρ env →
      ∀ w, MatchesOpen_NT res.st Φ' res.val w ↔ MatchesG ρ g w)

def NormPost [Action arr]
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (g : Grammar arr Tok Payload ctx α)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)) : Prop :=
  ∃ (k : Nat) (ph' : NTPred res.st.ntSig),
    NormPostData st ph Γ env g res k ph'

/-- Semantic postcondition for normalizing `AnnRecBinds`. -/
structure NormRecPostData [Action arr]
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    {fullCtx : List Type} (Γ : CtxTp Tok fullCtx) (env : NormEnv st.ntSig fullCtx)
    {recs : List Type} (binds : RecBinds arr Tok Payload fullCtx recs)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs))
    (k : Nat) (ph' : NTPred res.st.ntSig) : Prop where
  hShift   : ShiftRen k res.ren
  hSt'     : StateInv res.st ph'
  phPres   : ∀ {r} (nid : Idx st.ntSig r), ph'.get (res.ren nid) = ph.get nid
  valNotPh : ∀ {α} (i : Idx recs α), ph'.get (HList.lookup i res.val) = false
  sem      : ∀ (Φ' : Oracle Tok res.st.ntSig), OracleValid ph' Φ' →
    (∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT res.st Φ' (res.ren nid) w ↔ MatchesOpen_NT st (Φ'.pullback res.ren) nid w) ∧
    (∀ (ρ : LangEnv Tok fullCtx), EnvSatisfies ρ Γ → EnvSemInv st (Φ'.pullback res.ren) ρ env →
      ∀ {α} (i : Idx recs α) w,
        MatchesOpen_NT res.st Φ' (HList.lookup i res.val) w ↔ MatchesG ρ (lookupRecBind i binds) w)

def NormRecPost [Action arr]
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    {fullCtx : List Type} (Γ : CtxTp Tok fullCtx) (env : NormEnv st.ntSig fullCtx)
    {recs : List Type} (binds : RecBinds arr Tok Payload fullCtx recs)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs)) : Prop :=
  ∃ (k : Nat) (ph' : NTPred res.st.ntSig),
    NormRecPostData st ph Γ env binds res k ph'

theorem envSynInv_lift [Action arr]
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α}
    {res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)}
    {k : Nat} {ph' : NTPred res.st.ntSig}
    (hEnv : EnvSynInv st ph Γ env)
    (hPost : NormPostData st ph Γ env g res k ph') :
    EnvSynInv res.st ph' Γ (HList.map (EnvBind.rename res.ren) env) := by
  intro β idx
  rw [lookup_hlist_map]
  have hI := hEnv idx
  cases hLk : HList.lookup idx env with
  | envFix alpha =>
    rw [hLk] at hI
    exact (hPost.phPres alpha).trans hI
  | envLet nid =>
    rw [hLk] at hI
    exact (hPost.phPres nid).trans hI

omit [DecidableEq Tok] in
theorem envSemInv_lift [Action arr]
    {st st' : OpenState arr Tok Payload} {ren : Ren st.ntSig st'.ntSig}
    {Φ' : Oracle Tok st'.ntSig}
    {ctx : List Type} {ρ : LangEnv Tok ctx} {env : NormEnv st.ntSig ctx}
    (hPres : ∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT st' Φ' (ren nid) w ↔ MatchesOpen_NT st (Φ'.pullback ren) nid w)
    (hEnv : EnvSemInv st (Φ'.pullback ren) ρ env) :
    EnvSemInv st' Φ' ρ (HList.map (EnvBind.rename ren) env) := by
  intro β idx
  rw [lookup_hlist_map]
  have hI := hEnv idx
  cases hLk : HList.lookup idx env with
  | envFix alpha =>
    rw [hLk] at hI
    exact hI
  | envLet nid =>
    rw [hLk] at hI
    intro w
    exact (hPres nid w).trans (hI w)

omit [DecidableEq Tok] in
theorem oracleValid_pullback
    {sig1 sig2 : List Type} {ren : Ren sig1 sig2}
    {ph1 : NTPred sig1} {ph2 : NTPred sig2}
    (hPres : ∀ {r} (nid : Idx sig1 r), ph2.get (ren nid) = ph1.get nid)
    {Φ2 : Oracle Tok sig2} (hV2 : OracleValid ph2 Φ2) :
    OracleValid ph1 (Φ2.pullback ren) :=
  fun nid hF => hV2 (ren nid) ((hPres nid).trans hF)

-- ---------------------------------------------------------------------------
-- Reusable Open-State Helpers & Monotonic State-Extension Combinators
-- ---------------------------------------------------------------------------

omit [DecidableEq Tok] in
theorem matchesOpen_NT_notPh_iff [Action arr]
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig} {Φ : Oracle Tok st.ntSig}
    (hV : OracleValid ph Φ) {r : Type} (nid : Idx st.ntSig r) (hNotPh : ph.get nid = false)
    (w : List Tok) :
    MatchesOpen_NT st Φ nid w ↔
      (HList.lookup nid st.nts).MatchesDef (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) w := by
  rw [matchesOpen_NT_iff]
  have hNoO : ¬ (∃ L, Φ.get nid = some L ∧ L w) := by
    rintro ⟨L, hO, _⟩; rw [hV nid hNotPh] at hO; cases hO
  simp [hNoO]

/-- Derive `d.eps.isSome = false` semantically whenever `nid` matches a non-nullable grammar. -/
theorem nt_eps_false_of_nonNull [Action arr]
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig} {Φ : Oracle Tok st.ntSig}
    (hV : OracleValid ph Φ) {r : Type} (nid : Idx st.ntSig r) (hNotPh : ph.get nid = false)
    {ctx : List Type} {Γ : CtxTp Tok ctx} {ρ : LangEnv Tok ctx}
    {g : Grammar arr Tok Payload ctx r} {tp : Tp Tok}
    (hSat : EnvSatisfies ρ Γ) (hTy : HasType Γ g tp) (hNonNull : tp.nullable = false)
    (hIff : MatchesOpen_NT st Φ nid [] ↔ MatchesG ρ g []) :
    (HList.lookup nid st.nts).eps.isSome = false := by
  cases hE : (HList.lookup nid st.nts).eps.isSome with
  | false => rfl
  | true =>
    have hM : MatchesOpen_NT st Φ nid [] :=
      (matchesOpen_NT_notPh_iff hV nid hNotPh []).mpr (.inl ⟨hE, rfl⟩)
    have hN := (hasType_sound hSat hTy).1 (hIff.mp hM)
    rw [hNonNull] at hN; cases hN

/-- Monotonic state-extension invariant from `(st, ph)` to `(st', ph')` along `ren`. -/
structure StateExt [Action arr]
    (st st' : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ph' : NTPred st'.ntSig) (k : Nat) (ren : Ren st.ntSig st'.ntSig) : Prop where
  hShift    : ShiftRen k ren
  hSt'      : StateInv st' ph'
  phPres    : ∀ {r} (nid : Idx st.ntSig r), ph'.get (ren nid) = ph.get nid
  ntSemPres : ∀ (Φ' : Oracle Tok st'.ntSig), OracleValid ph' Φ' →
    ∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT st' Φ' (ren nid) w ↔ MatchesOpen_NT st (Φ'.pullback ren) nid w

omit [DecidableEq Tok] in
theorem StateExt.refl [Action arr]
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    (hSt : StateInv st ph) : StateExt st st ph ph 0 Ren.id :=
  { hShift := shiftRen_id
    hSt' := hSt
    phPres := fun _ => rfl
    ntSemPres := fun _ _ {_} _ _ => Iff.rfl }

omit [DecidableEq Tok] in
theorem StateExt.comp [Action arr]
    {st st1 st2 : OpenState arr Tok Payload}
    {ph : NTPred st.ntSig} {ph1 : NTPred st1.ntSig} {ph2 : NTPred st2.ntSig}
    {k1 k2 : Nat} {ren1 : Ren st.ntSig st1.ntSig} {ren2 : Ren st1.ntSig st2.ntSig}
    (e1 : StateExt st st1 ph ph1 k1 ren1)
    (e2 : StateExt st1 st2 ph1 ph2 k2 ren2) :
    StateExt st st2 ph ph2 (k1 + k2) (Ren.comp ren2 ren1) :=
  { hShift := shiftRen_comp e1.hShift e2.hShift
    hSt' := e2.hSt'
    phPres := fun nid => (e2.phPres (ren1 nid)).trans (e1.phPres nid)
    ntSemPres := fun Φ2 hV2 {_} nid w =>
      (e2.ntSemPres Φ2 hV2 (ren1 nid) w).trans
        (e1.ntSemPres (Φ2.pullback ren2) (oracleValid_pullback e2.phPres hV2) nid w) }

omit [DecidableEq Tok] in
theorem StateExt.freshLoop [Action arr]
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    (hSt : StateInv st ph) {acc : Type}
    (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    (hCons : ∀ vp ∈ defLoop.vars, vp.seq.consNotPh ph) :
    let pL := DGNFNorm.freshLoop st defLoop
    StateExt st ⟨st.ntSig, acc :: st.loopSig, pL.1, pL.2⟩ ph ph 0 Ren.id :=
  { hShift := shiftRen_id
    hSt' := freshLoop_stateInv st ph hSt defLoop hCons
    phPres := fun _ => rfl
    ntSemPres := fun Φ _ {_} nid w => freshLoop_NT_iff st Φ defLoop nid w }

theorem NormPostData.toStateExt [Action arr]
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α}
    {res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)}
    {k : Nat} {ph' : NTPred res.st.ntSig}
    (h : NormPostData st ph Γ env g res k ph') :
    StateExt st res.st ph ph' k res.ren :=
  { hShift := h.hShift
    hSt' := h.hSt'
    phPres := h.phPres
    ntSemPres := fun Φ' hV' => (h.sem Φ' hV').1 }

/-- Assemble a `NormPost` for any `StateExt` followed by `DGNFNorm.freshNT stMid defNew`. -/
theorem StateExt.mkFreshNTPost [Action arr]
    {st stMid : OpenState arr Tok Payload}
    {ph : NTPred st.ntSig} {phMid : NTPred stMid.ntSig}
    {k : Nat} {ren : Ren st.ntSig stMid.ntSig}
    (ext : StateExt st stMid ph phMid k ren)
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α}
    (defNew : OpenNTDef stMid.ntSig stMid.loopSig arr Tok Payload α)
    (hCons : ∀ vp ∈ defNew.vars, vp.seq.consNotPh phMid)
    (hSem : ∀ (Φ : Oracle Tok stMid.ntSig), OracleValid phMid Φ →
      ∀ (ρ : LangEnv Tok ctx), EnvSatisfies ρ Γ → EnvSemInv st (Φ.pullback ren) ρ env →
      ∀ w, defNew.MatchesDef (MatchesOpen_NT stMid Φ) (MatchesOpen_Loop stMid Φ) w ↔ MatchesG ρ g w) :
    let sNew := DGNFNorm.freshNT stMid defNew
    NormPost st ph Γ env g ⟨sNew.st, Ren.comp sNew.ren ren, sNew.val⟩ :=
  ⟨k + 1, phMid.weaken false,
    { hShift := shiftRen_comp ext.hShift shiftRen_weaken
      hSt' := freshNT_stateInv stMid phMid ext.hSt' defNew false (fun h => by cases h) hCons
      phPres := fun nid => ext.phPres nid
      valNotPh := rfl
      sem := fun Φ' hV' => by
        let ΦMid : Oracle Tok stMid.ntSig := Φ'.pullback Ren.weaken
        have hVMid : OracleValid phMid ΦMid := fun nid hF => hV' (.there nid) hF
        exact ⟨fun nid w =>
                 (freshNT_NT_iff_any stMid defNew Φ' (ren nid) w).trans
                   (ext.ntSemPres ΦMid hVMid nid w),
               fun ρ hSat hEnvSem w =>
                 (freshNT_here_iff stMid defNew Φ' (hV' .here rfl) w).trans
                   (hSem ΦMid hVMid ρ hSat hEnvSem w)⟩ }⟩

/-- Special case of `StateExt.mkFreshNTPost` for leaf rules with `defNew.vars = []`. -/
theorem mkFreshNTPost_leaf [Action arr]
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    (hSt : StateInv st ph)
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α}
    (defNew : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (hNoVars : defNew.vars = [])
    (hSem : ∀ (Φ : Oracle Tok st.ntSig), OracleValid ph Φ →
      ∀ (ρ : LangEnv Tok ctx), EnvSatisfies ρ Γ → EnvSemInv st Φ ρ env →
      ∀ w, defNew.MatchesDef (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) w ↔ MatchesG ρ g w) :
    NormPost st ph Γ env g (DGNFNorm.freshNT st defNew) :=
  (StateExt.refl hSt).mkFreshNTPost defNew
    (fun _ hM => by rw [hNoVars] at hM; cases hM)
    hSem

omit [DecidableEq Tok] in
/-- Shared suffix-appending semantic lemma used by `.seq`, `.foldL`, and `.foldL1`:
    appending `suf` (matching `L_suf`) to every production of a non-nullable `d`
    matches `(eps' ∧ w = []) ∨ (d · L_suf)`. -/
theorem matchesDef_append_suffix [Action arr]
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {α β : Type} (d : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (suf : NTSeq st.ntSig st.loopSig arr α β) (L_suf : TokLang Tok)
    (hSuf : ∀ u, MatchesOpen_Seq st Φ suf u ↔ L_suf u)
    (hNoEps : d.eps.isSome = false)
    (lbl : Option String) (eps' : Option (arr Unit β)) (w : List Tok) :
    (⟨lbl,
      d.terms.map fun p => ⟨p.tok, NTSeq.append p.seq suf⟩,
      d.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq suf⟩,
      eps'⟩ : OpenNTDef st.ntSig st.loopSig arr Tok Payload β).MatchesDef
        (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) w ↔
    (eps'.isSome = true ∧ w = []) ∨
    ∃ w1 w2, w = w1 ++ w2 ∧ d.MatchesDef (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) w1 ∧ L_suf w2 := by
  simp only [OpenNTDef.MatchesDef]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (⟨_, hM, u, rfl, hS⟩ | ⟨_, hM, u1, u2, rfl, hV, hS⟩)
    · rcases List.mem_map.mp hM with ⟨tp0, hT0, rfl⟩
      rcases (matchesOpen_seq_append st Φ tp0.seq suf u).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
      exact ⟨tp0.tok :: x1, x2, rfl, .inr (.inl ⟨tp0, hT0, x1, rfl, hX1⟩), (hSuf x2).mp hX2⟩
    · rcases List.mem_map.mp hM with ⟨vp0, hV0, rfl⟩
      rcases (matchesOpen_seq_append st Φ vp0.seq suf u2).mp hS with ⟨x1, x2, rfl, hX1, hX2⟩
      exact ⟨u1 ++ x1, x2, by simp [List.append_assoc],
        .inr (.inr ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩), (hSuf x2).mp hX2⟩
  · rintro ⟨w1, w2, rfl, hD, hL2⟩
    have hS2 := (hSuf w2).mpr hL2
    rcases hD with ⟨hE, _⟩ | ⟨tp0, hT0, x1, rfl, hX1⟩ | ⟨vp0, hV0, u1, x1, rfl, hV, hX1⟩
    · rw [hNoEps] at hE; cases hE
    · exact .inl ⟨⟨tp0.tok, NTSeq.append tp0.seq suf⟩, List.mem_map.mpr ⟨tp0, hT0, rfl⟩,
        x1 ++ w2, rfl, (matchesOpen_seq_append st Φ tp0.seq suf (x1 ++ w2)).mpr ⟨x1, w2, rfl, hX1, hS2⟩⟩
    · exact .inr ⟨⟨vp0.targetType, vp0.varId, NTSeq.append vp0.seq suf⟩, List.mem_map.mpr ⟨vp0, hV0, rfl⟩,
        u1, x1 ++ w2, by simp [List.append_assoc], hV,
        (matchesOpen_seq_append st Φ vp0.seq suf (x1 ++ w2)).mpr ⟨x1, w2, rfl, hX1, hS2⟩⟩

omit [DecidableEq Tok] in
/-- Shared Kleene-star loop lemma for `.foldL` and `.foldL1`: lifting a non-nullable NT
    whose language is `L` into `DGNFNorm.freshLoop` gives `StarLang L` at loop id `.here`. -/
theorem freshLoop_of_nt_star_iff [Action arr]
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig} {Φ : Oracle Tok st.ntSig}
    (hV : OracleValid ph Φ) {acc α : Type} (step : arr (acc × α) acc)
    (nid : Idx st.ntSig α) (hNotPh : ph.get nid = false)
    (hNoEps : (HList.lookup nid st.nts).eps.isSome = false) (L : TokLang Tok)
    (hNT : ∀ u, MatchesOpen_NT st Φ nid u ↔ L u) (u : List Tok) :
    let bd := HList.lookup nid st.nts
    let pL := DGNFNorm.freshLoop st ⟨bd.label, α, step, bd.terms, bd.vars⟩
    MatchesOpen_Loop ⟨st.ntSig, acc :: st.loopSig, pL.1, pL.2⟩ Φ .here u ↔ StarLang L u := by
  intro bd pL
  let defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc :=
    ⟨bd.label, α, step, bd.terms, bd.vars⟩
  have hStepEq : ∀ x, defLoop.MatchesStep (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) x ↔ L x := by
    intro x
    rw [← hNT x, matchesOpen_NT_notPh_iff hV nid hNotPh x]
    simp [OpenNTDef.MatchesDef, OpenLoopDef.MatchesStep, defLoop, hNoEps]
    exact Iff.rfl
  exact (freshLoop_here_iff st Φ defLoop u).trans
    ⟨fun ⟨ws, hw, hAll⟩ => ⟨ws, hw, fun x hx => (hStepEq x).mp (hAll x hx)⟩,
     fun ⟨ws, hw, hAll⟩ => ⟨ws, hw, fun x hx => (hStepEq x).mpr (hAll x hx)⟩⟩

end NormPostSection
end Lasp
