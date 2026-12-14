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

end NormPostSection
end Lasp
