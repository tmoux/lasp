import Lasp.Proofs.DGNF.OpenSem

/-!
# Lasp.Proofs.DGNF.NormPost

Shared postcondition structures (`NormPostData`, `NormPost`, `NormRecPostData`,
`NormRecPost`) and lifting lemmas (`envSynInv_lift`, `envSemInv_lift`,
`oracleValid_pullback`, `isEmptyType_no_match`) for standalone per-constructor
DGNF normalization proofs.
-/

namespace Lasp

section NormPostSection
variable {arr : Type → Type → Type} {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

theorem ctxTpEq_lookup_null :
    {recs : List Type} → {tps tps' : CtxTp Tok recs} →
    ctxTpEq tps tps' = true →
    {α : Type} → (i : Idx recs α) →
    (CtxTp.lookup i (unmarkGuarded tps)).nullable = (CtxTp.lookup i tps').nullable
  | _ :: _, .cons t1 _, .cons t2 _, hEq, _, .here => by
    simp only [ctxTpEq, Bool.and_eq_true] at hEq
    change t1.nullable = t2.nullable
    exact Tp.tpEq_null hEq.1
  | _ :: _, .cons _ _, .cons _ _, hEq, _, .there i' => by
    simp only [ctxTpEq, Bool.and_eq_true] at hEq
    exact ctxTpEq_lookup_null hEq.2 i'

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

/-- Full syntactic + semantic postcondition for normalizing a single `AnnGrammar`. -/
structure NormPostData [Action arr]
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (g : Grammar arr Tok Payload ctx α) (tp : Tp Tok)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    (k : Nat) (ph' nl' : NTPred res.st.ntSig) : Prop where
  hShift          : ShiftRen k res.ren
  hSt'            : StateInv res.st ph' nl'
  phPres          : ∀ {r} (nid : Idx st.ntSig r), ph'.get (res.ren nid) = ph.get nid
  nullPres        : ∀ {r} (nid : Idx st.ntSig r), nl'.get (res.ren nid) = nl.get nid
  phFresh         : ∀ {r} (nid : Idx res.st.ntSig r), ph'.get nid = true → ∃ old : Idx st.ntSig r, nid = res.ren old
  ntNullPres      : ∀ {r} (nid : Idx st.ntSig r) (b : Bool), NTNullBound st nl nid b → NTNullBound res.st nl' (res.ren nid) b
  ntVarsEmptyPres : ∀ {r} (nid : Idx st.ntSig r),
    (HList.lookup nid st.nts).vars = [] → (HList.lookup (res.ren nid) res.st.nts).vars = []
  valNotPh        : ph'.get res.val = false
  valNullBound    : NTNullBound res.st nl' res.val tp.nullable
  valGuarded      : tp.guarded = true → (HList.lookup res.val res.st.nts).vars = []
  sem             : ∀ (Φ' : Oracle Tok res.st.ntSig), OracleValid ph' Φ' →
    (∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT res.st Φ' (res.ren nid) w ↔ MatchesOpen_NT st (Φ'.pullback res.ren) nid w) ∧
    (∀ (ρ : LangEnv Tok ctx), EnvSatisfies ρ Γ → EnvSemInv st (Φ'.pullback res.ren) ρ env →
      ∀ w, MatchesOpen_NT res.st Φ' res.val w ↔ MatchesG ρ g w)

def NormPost [Action arr]
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx)
    {α : Type} (g : Grammar arr Tok Payload ctx α) (tp : Tp Tok)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)) : Prop :=
  ∃ (k : Nat) (ph' nl' : NTPred res.st.ntSig),
    NormPostData st ph nl Γ env g tp res k ph' nl'

/-- Full syntactic + semantic postcondition for normalizing `AnnRecBinds`. -/
structure NormRecPostData [Action arr]
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {fullCtx : List Type} (Γ : CtxTp Tok fullCtx) (env : NormEnv st.ntSig fullCtx)
    {recs : List Type} (binds : RecBinds arr Tok Payload fullCtx recs) (tps : CtxTp Tok recs)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs))
    (k : Nat) (ph' nl' : NTPred res.st.ntSig) : Prop where
  hShift          : ShiftRen k res.ren
  hSt'            : StateInv res.st ph' nl'
  phPres          : ∀ {r} (nid : Idx st.ntSig r), ph'.get (res.ren nid) = ph.get nid
  nullPres        : ∀ {r} (nid : Idx st.ntSig r), nl'.get (res.ren nid) = nl.get nid
  phFresh         : ∀ {r} (nid : Idx res.st.ntSig r), ph'.get nid = true → ∃ old : Idx st.ntSig r, nid = res.ren old
  ntNullPres      : ∀ {r} (nid : Idx st.ntSig r) (b : Bool), NTNullBound st nl nid b → NTNullBound res.st nl' (res.ren nid) b
  ntVarsEmptyPres : ∀ {r} (nid : Idx st.ntSig r),
    (HList.lookup nid st.nts).vars = [] → (HList.lookup (res.ren nid) res.st.nts).vars = []
  valNotPh        : ∀ {α} (i : Idx recs α), ph'.get (HList.lookup i res.val) = false
  valNullBound    : ∀ {α} (i : Idx recs α), NTNullBound res.st nl' (HList.lookup i res.val) (CtxTp.lookup i tps).nullable
  valGuarded      : ∀ {α} (i : Idx recs α), (CtxTp.lookup i tps).guarded = true →
    (HList.lookup (HList.lookup i res.val) res.st.nts).vars = []
  sem             : ∀ (Φ' : Oracle Tok res.st.ntSig), OracleValid ph' Φ' →
    (∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT res.st Φ' (res.ren nid) w ↔ MatchesOpen_NT st (Φ'.pullback res.ren) nid w) ∧
    (∀ (ρ : LangEnv Tok fullCtx), EnvSatisfies ρ Γ → EnvSemInv st (Φ'.pullback res.ren) ρ env →
      ∀ {α} (i : Idx recs α) w,
        MatchesOpen_NT res.st Φ' (HList.lookup i res.val) w ↔ MatchesG ρ (lookupRecBind i binds) w)

def NormRecPost [Action arr]
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    {fullCtx : List Type} (Γ : CtxTp Tok fullCtx) (env : NormEnv st.ntSig fullCtx)
    {recs : List Type} (binds : RecBinds arr Tok Payload fullCtx recs) (tps : CtxTp Tok recs)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs)) : Prop :=
  ∃ (k : Nat) (ph' nl' : NTPred res.st.ntSig),
    NormRecPostData st ph nl Γ env binds tps res k ph' nl'

theorem envSynInv_lift [Action arr]
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok}
    {res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)}
    {k : Nat} {ph' nl' : NTPred res.st.ntSig}
    (hEnv : EnvSynInv st ph nl Γ env)
    (hPost : NormPostData st ph nl Γ env g tp res k ph' nl') :
    EnvSynInv res.st ph' nl' Γ (HList.map (EnvBind.rename res.ren) env) := by
  intro β idx
  rw [lookup_hlist_map]
  have hI := hEnv idx
  cases hLk : HList.lookup idx env with
  | envFix alpha =>
    rw [hLk] at hI
    exact ⟨(hPost.phPres alpha).trans hI.1, (hPost.nullPres alpha).trans hI.2.1, hI.2.2⟩
  | envLet nid =>
    rw [hLk] at hI
    exact ⟨(hPost.phPres nid).trans hI.1, hPost.ntNullPres nid _ hI.2.1,
           fun hG => hPost.ntVarsEmptyPres nid (hI.2.2 hG)⟩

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

omit [DecidableEq Tok] in
theorem ntNullBound_false_eps [Action arr]
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig} {r : Type} {nid : Idx st.ntSig r}
    (hB : NTNullBound st nl nid false) : (HList.lookup nid st.nts).eps.isSome = false := by
  cases h : (HList.lookup nid st.nts).eps.isSome with
  | false => rfl
  | true => cases hB.1 h

omit [DecidableEq Tok] in
theorem ntNullBound_false_vars [Action arr]
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig} {r : Type} {nid : Idx st.ntSig r}
    (hB : NTNullBound st nl nid false) :
    ∀ vp ∈ (HList.lookup nid st.nts).vars, nl.get vp.varId = false := by
  intro vp hM
  cases hN : nl.get vp.varId with
  | false => rfl
  | true => cases (hB.2 vp hM hN).1

/-- Monotonic state-extension invariant from `(st, ph, nl)` to `(st', ph', nl')` along `ren`.
    Composes sequentially across normalization subcalls (`refl`, `comp`, `freshLoop`,
    `NormPostData.toStateExt`) and builds `NormPost` for a trailing `freshNT` in one step. -/
structure StateExt [Action arr]
    (st st' : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    (ph' nl' : NTPred st'.ntSig) (k : Nat) (ren : Ren st.ntSig st'.ntSig) : Prop where
  hShift          : ShiftRen k ren
  hSt'            : StateInv st' ph' nl'
  phPres          : ∀ {r} (nid : Idx st.ntSig r), ph'.get (ren nid) = ph.get nid
  nullPres        : ∀ {r} (nid : Idx st.ntSig r), nl'.get (ren nid) = nl.get nid
  phFresh         : ∀ {r} (nid : Idx st'.ntSig r), ph'.get nid = true → ∃ old : Idx st.ntSig r, nid = ren old
  ntNullPres      : ∀ {r} (nid : Idx st.ntSig r) (b : Bool), NTNullBound st nl nid b → NTNullBound st' nl' (ren nid) b
  ntVarsEmptyPres : ∀ {r} (nid : Idx st.ntSig r),
    (HList.lookup nid st.nts).vars = [] → (HList.lookup (ren nid) st'.nts).vars = []
  ntSemPres       : ∀ (Φ' : Oracle Tok st'.ntSig), OracleValid ph' Φ' →
    ∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT st' Φ' (ren nid) w ↔ MatchesOpen_NT st (Φ'.pullback ren) nid w

omit [DecidableEq Tok] in
theorem StateExt.refl [Action arr]
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    (hSt : StateInv st ph nl) : StateExt st st ph nl ph nl 0 Ren.id :=
  { hShift := shiftRen_id
    hSt' := hSt
    phPres := fun _ => rfl
    nullPres := fun _ => rfl
    phFresh := fun nid _ => ⟨nid, rfl⟩
    ntNullPres := fun _ _ hB => hB
    ntVarsEmptyPres := fun _ hE => hE
    ntSemPres := fun _ _ {_} _ _ => Iff.rfl }

omit [DecidableEq Tok] in
theorem StateExt.comp [Action arr]
    {st st1 st2 : OpenState arr Tok Payload}
    {ph nl : NTPred st.ntSig} {ph1 nl1 : NTPred st1.ntSig} {ph2 nl2 : NTPred st2.ntSig}
    {k1 k2 : Nat} {ren1 : Ren st.ntSig st1.ntSig} {ren2 : Ren st1.ntSig st2.ntSig}
    (e1 : StateExt st st1 ph nl ph1 nl1 k1 ren1)
    (e2 : StateExt st1 st2 ph1 nl1 ph2 nl2 k2 ren2) :
    StateExt st st2 ph nl ph2 nl2 (k1 + k2) (Ren.comp ren2 ren1) :=
  { hShift := shiftRen_comp e1.hShift e2.hShift
    hSt' := e2.hSt'
    phPres := fun nid => (e2.phPres (ren1 nid)).trans (e1.phPres nid)
    nullPres := fun nid => (e2.nullPres (ren1 nid)).trans (e1.nullPres nid)
    phFresh := fun nid hP => by
      rcases e2.phFresh nid hP with ⟨old1, rfl⟩
      rcases e1.phFresh old1 ((e2.phPres old1).symm.trans hP) with ⟨old0, rfl⟩
      exact ⟨old0, rfl⟩
    ntNullPres := fun nid b hB => e2.ntNullPres (ren1 nid) b (e1.ntNullPres nid b hB)
    ntVarsEmptyPres := fun nid hE => e2.ntVarsEmptyPres (ren1 nid) (e1.ntVarsEmptyPres nid hE)
    ntSemPres := fun Φ2 hV2 {_} nid w =>
      (e2.ntSemPres Φ2 hV2 (ren1 nid) w).trans
        (e1.ntSemPres (Φ2.pullback ren2) (oracleValid_pullback e2.phPres hV2) nid w) }

omit [DecidableEq Tok] in
theorem StateExt.freshLoop [Action arr]
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    (hSt : StateInv st ph nl) {acc : Type}
    (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    (hNoNull : ∀ vp ∈ defLoop.vars, nl.get vp.varId = false)
    (hPh : ∀ vp ∈ defLoop.vars, ph.get vp.varId = true) :
    let pL := DGNFNorm.freshLoop st defLoop
    StateExt st ⟨st.ntSig, acc :: st.loopSig, pL.1, pL.2⟩ ph nl ph nl 0 Ren.id :=
  { hShift := shiftRen_id
    hSt' := freshLoop_stateInv st ph nl hSt defLoop hNoNull hPh
    phPres := fun _ => rfl
    nullPres := fun _ => rfl
    phFresh := fun nid _ => ⟨nid, rfl⟩
    ntNullPres := fun nid b hB => freshLoop_ntNullBound_pres st nl defLoop nid b hB
    ntVarsEmptyPres := fun nid hE => freshLoop_ntVarsEmpty_pres st defLoop nid hE
    ntSemPres := fun Φ _ {_} nid w => freshLoop_NT_iff st Φ defLoop nid w }

theorem NormPostData.toStateExt [Action arr]
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok}
    {res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)}
    {k : Nat} {ph' nl' : NTPred res.st.ntSig}
    (h : NormPostData st ph nl Γ env g tp res k ph' nl') :
    StateExt st res.st ph nl ph' nl' k res.ren :=
  { hShift := h.hShift
    hSt' := h.hSt'
    phPres := h.phPres
    nullPres := h.nullPres
    phFresh := h.phFresh
    ntNullPres := h.ntNullPres
    ntVarsEmptyPres := h.ntVarsEmptyPres
    ntSemPres := fun Φ' hV' => (h.sem Φ' hV').1 }

/-- Assemble a `NormPost` for any `StateExt` followed by `DGNFNorm.freshNT stMid defNew`.
    Eliminates all boilerplate field assembly (`hShift`, `hSt'`, `phPres`, `nullPres`,
    `phFresh`, `ntNullPres`, `ntVarsEmptyPres`, `valNotPh`, `freshNT_here_iff`). -/
theorem StateExt.mkFreshNTPost [Action arr]
    {st stMid : OpenState arr Tok Payload}
    {ph nl : NTPred st.ntSig} {phMid nlMid : NTPred stMid.ntSig}
    {k : Nat} {ren : Ren st.ntSig stMid.ntSig}
    (ext : StateExt st stMid ph nl phMid nlMid k ren)
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok}
    (defNew : OpenNTDef stMid.ntSig stMid.loopSig arr Tok Payload α)
    (hPure : ∀ vp ∈ defNew.vars, nlMid.get vp.varId = true → vp.seq.extractPureMap.isSome = true)
    (hPh : ∀ vp ∈ defNew.vars, phMid.get vp.varId = true)
    (hEpsNull : defNew.eps.isSome = true → tp.nullable = true)
    (hVarNull : ∀ vp ∈ defNew.vars, nlMid.get vp.varId = true →
      tp.nullable = true ∧ vp.seq.extractPureMap.isSome = true)
    (hGuard : tp.guarded = true → defNew.vars = [])
    (hSem : ∀ (Φ : Oracle Tok stMid.ntSig), OracleValid phMid Φ →
      ∀ (ρ : LangEnv Tok ctx), EnvSatisfies ρ Γ → EnvSemInv st (Φ.pullback ren) ρ env →
      ∀ w, defNew.MatchesDef (MatchesOpen_NT stMid Φ) (MatchesOpen_Loop stMid Φ) w ↔ MatchesG ρ g w) :
    let sNew := DGNFNorm.freshNT stMid defNew
    NormPost st ph nl Γ env g tp ⟨sNew.st, Ren.comp sNew.ren ren, sNew.val⟩ :=
  ⟨k + 1, phMid.weaken false, nlMid.weaken false,
    { hShift := shiftRen_comp ext.hShift shiftRen_weaken
      hSt' := freshNT_stateInv stMid phMid nlMid ext.hSt' defNew false false
        (fun h => by cases h) (fun h => by cases h) hPure hPh
      phPres := fun nid => ext.phPres nid
      nullPres := fun nid => ext.nullPres nid
      phFresh := fun nid hP => by
        cases nid with
        | here => cases hP
        | there nidMid =>
          rcases ext.phFresh nidMid hP with ⟨old, rfl⟩
          exact ⟨old, rfl⟩
      ntNullPres := fun nid b hB =>
        freshNT_ntNullBound_pres stMid nlMid defNew false (ren nid) b (ext.ntNullPres nid b hB)
      ntVarsEmptyPres := fun nid hE =>
        freshNT_ntVarsEmpty_pres stMid defNew (ren nid) (ext.ntVarsEmptyPres nid hE)
      valNotPh := rfl
      valNullBound := by
        refine ⟨fun hE => ?_, fun vp hM hN => ?_⟩
        · simp only [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hE
          exact hEpsNull hE
        · simp only [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          have hB := hVarNull vp0 hM0 hN
          exact ⟨hB.1, (extractPureMap_rename Ren.weaken Ren.id _).trans hB.2⟩
      valGuarded := fun hG => by
        simp [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, hGuard hG]
      sem := fun Φ' hV' => by
        let ΦMid : Oracle Tok stMid.ntSig := Φ'.pullback Ren.weaken
        have hVMid : OracleValid phMid ΦMid := fun nid hF => hV' (.there nid) hF
        exact ⟨fun nid w =>
                 (freshNT_NT_iff_any stMid defNew Φ' (ren nid) w).trans
                   (ext.ntSemPres ΦMid hVMid nid w),
               fun ρ hSat hEnvSem w =>
                 (freshNT_here_iff stMid defNew Φ' (hV' .here rfl) w).trans
                   (hSem ΦMid hVMid ρ hSat hEnvSem w)⟩ }⟩

/-- Special case of `StateExt.mkFreshNTPost` for leaf rules with `defNew.vars = []` and no subcalls. -/
theorem mkFreshNTPost_leaf [Action arr]
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    (hSt : StateInv st ph nl)
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {g : Grammar arr Tok Payload ctx α} {tp : Tp Tok}
    (defNew : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (hNoVars : defNew.vars = [])
    (hEpsNull : defNew.eps.isSome = true → tp.nullable = true)
    (hSem : ∀ (Φ : Oracle Tok st.ntSig), OracleValid ph Φ →
      ∀ (ρ : LangEnv Tok ctx), EnvSatisfies ρ Γ → EnvSemInv st Φ ρ env →
      ∀ w, defNew.MatchesDef (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) w ↔ MatchesG ρ g w) :
    NormPost st ph nl Γ env g tp (DGNFNorm.freshNT st defNew) :=
  (StateExt.refl hSt).mkFreshNTPost defNew
    (fun _ hM => by rw [hNoVars] at hM; cases hM)
    (fun _ hM => by rw [hNoVars] at hM; cases hM)
    hEpsNull
    (fun _ hM => by rw [hNoVars] at hM; cases hM)
    (fun _ => hNoVars)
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
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig} {Φ : Oracle Tok st.ntSig}
    (hV : OracleValid ph Φ) {acc α : Type} (step : arr (acc × α) acc)
    (nid : Idx st.ntSig α) (hNotPh : ph.get nid = false)
    (hBound : NTNullBound st nl nid false) (L : TokLang Tok)
    (hNT : ∀ u, MatchesOpen_NT st Φ nid u ↔ L u) (u : List Tok) :
    let bd := HList.lookup nid st.nts
    let pL := DGNFNorm.freshLoop st ⟨bd.label, α, step, bd.terms, bd.vars⟩
    MatchesOpen_Loop ⟨st.ntSig, acc :: st.loopSig, pL.1, pL.2⟩ Φ .here u ↔ StarLang L u := by
  intro bd pL
  let defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc :=
    ⟨bd.label, α, step, bd.terms, bd.vars⟩
  have hNoEps := ntNullBound_false_eps hBound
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
