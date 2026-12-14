import Lasp.Proofs.DGNF.OpenSem

/-!
# Lasp.Proofs.DGNF.RecFix

Lemmas for `fixRec` placeholder allocation (`allocPlaceholders_*`, `allocPh`,
`allocNull`), recursive definition copying (`copyRecDefs_*`, `copiedState`),
and oracle overriding (`oracleOverride`), with `copied_to_orig` and
`orig_to_copied` proved directly via `matchesOpen_ind` (zero mutual blocks).
-/

namespace Lasp

section RecFixSection
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

theorem mem_collectIds_iff {sig : List Type} :
    {recs : List Type} → (ids : HList (Idx sig) recs) → (n : Nat) →
    (DGNFNorm.collectIds ids).contains n = true ↔
    ∃ (α : Type) (i : Idx recs α), (HList.lookup i ids).toNat = n
  | [], .nil, _ => by simp [DGNFNorm.collectIds]; intro _ i; cases i
  | _ :: _, .cons a rest, n => by
    simp only [DGNFNorm.collectIds, List.contains_cons, Bool.or_eq_true, beq_iff_eq]
    rw [mem_collectIds_iff rest n]
    constructor
    · rintro (hEq | ⟨α, i, hi⟩)
      · exact ⟨_, .here, hEq.symm⟩
      · exact ⟨α, .there i, hi⟩
    · rintro ⟨α, i, hi⟩
      cases i with
      | here => exact .inl hi.symm
      | there i' => exact .inr ⟨α, i', hi⟩

theorem lookup_toFixEnv {sig : List Type} :
    {recs : List Type} → (ids : HList (Idx sig) recs) → {α : Type} → (i : Idx recs α) →
    HList.lookup i (DGNFNorm.toFixEnv ids) = .envFix (HList.lookup i ids)
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ rest, _, .there i' => lookup_toFixEnv rest i'

-- Properties of `allocPlaceholders`

theorem allocPlaceholders_shift (st : OpenState arr Tok Payload) :
    (recs : List Type) → ShiftRen recs.length (DGNFNorm.allocPlaceholders st recs).ren
  | [] => shiftRen_id
  | α :: rest => by
    intro i
    simp only [DGNFNorm.allocPlaceholders, Ren.comp]
    have ih : ShiftRen rest.length (DGNFNorm.allocPlaceholders (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest).ren :=
      allocPlaceholders_shift (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest
    rw [ih ((DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).ren i)]
    change (i.toNat + 1) + rest.length = i.toNat + (rest.length + 1)
    omega

theorem allocPlaceholders_val_lt (st : OpenState arr Tok Payload) :
    (recs : List Type) → {α : Type} → (i : Idx recs α) →
    (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val).toNat < recs.length
  | α :: rest, _, .here => by
    simp only [DGNFNorm.allocPlaceholders, lookup_here]
    have hSh : ShiftRen rest.length (DGNFNorm.allocPlaceholders (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest).ren :=
      allocPlaceholders_shift (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest
    rw [hSh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val]
    change 0 + rest.length < rest.length + 1
    omega
  | α :: rest, _, .there i' => by
    simp only [DGNFNorm.allocPlaceholders, lookup_there]
    exact Nat.lt_succ_of_lt (allocPlaceholders_val_lt _ rest i')

theorem allocPlaceholders_val_inj (st : OpenState arr Tok Payload) :
    (recs : List Type) → {α β : Type} → (i : Idx recs α) → (j : Idx recs β) →
    (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val).toNat =
    (HList.lookup j (DGNFNorm.allocPlaceholders st recs).val).toNat →
    i.toNat = j.toNat
  | _ :: _, _, _, .here, .here, _ => rfl
  | α :: rest, _, _, .here, .there j', h => by
    simp only [DGNFNorm.allocPlaceholders, lookup_here, lookup_there] at h
    have hSh : ShiftRen rest.length (DGNFNorm.allocPlaceholders (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest).ren :=
      allocPlaceholders_shift (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest
    rw [hSh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val] at h
    have hVal0 : (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val.toNat = 0 := rfl
    rw [hVal0, Nat.zero_add] at h
    have hLt := allocPlaceholders_val_lt (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest j'
    omega
  | α :: rest, _, _, .there i', .here, h => by
    simp only [DGNFNorm.allocPlaceholders, lookup_here, lookup_there] at h
    have hSh : ShiftRen rest.length (DGNFNorm.allocPlaceholders (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest).ren :=
      allocPlaceholders_shift (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest
    rw [hSh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val] at h
    have hVal0 : (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).val.toNat = 0 := rfl
    rw [hVal0, Nat.zero_add] at h
    have hLt := allocPlaceholders_val_lt (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st rest i'
    omega
  | α :: rest, _, _, .there i', .there j', h => by
    simp only [DGNFNorm.allocPlaceholders, lookup_there] at h
    exact congrArg Nat.succ (allocPlaceholders_val_inj _ rest i' j' h)

theorem allocPlaceholders_old_nt_iff (st : OpenState arr Tok Payload) :
    (recs : List Type) →
    (Φ' : Oracle Tok (DGNFNorm.allocPlaceholders st recs).st.ntSig) →
    {r : Type} → (nid : Idx st.ntSig r) → (w : List Tok) →
    MatchesOpen_NT (DGNFNorm.allocPlaceholders st recs).st Φ'
      ((DGNFNorm.allocPlaceholders st recs).ren nid) w ↔
    MatchesOpen_NT st (Φ'.pullback (DGNFNorm.allocPlaceholders st recs).ren) nid w
  | [], _, _, _, _ => Iff.rfl
  | α :: rest, Φ', _, nid, w => by
    simp only [DGNFNorm.allocPlaceholders, Ren.comp] at Φ' ⊢
    let s1 := DGNFNorm.freshNT st (OpenNTDef.empty (r := α))
    have h1 := allocPlaceholders_old_nt_iff s1.st rest Φ' (.there nid) w
    have h2 := freshNT_NT_iff_any st (OpenNTDef.empty (r := α))
      (Φ'.pullback (DGNFNorm.allocPlaceholders s1.st rest).ren) nid w
    exact h1.trans h2

-- `allocPh` / `allocNull` predicates for `allocPlaceholders`

def allocPh (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig) :
    (recs : List Type) → NTPred (DGNFNorm.allocPlaceholders st recs).st.ntSig
  | [] => ph
  | α :: rest =>
    allocPh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st (ph.weaken true) rest

def allocNull (st : OpenState arr Tok Payload) (nl : NTPred st.ntSig) :
    {recs : List Type} → CtxTp Tok recs → NTPred (DGNFNorm.allocPlaceholders st recs).st.ntSig
  | [], .nil => nl
  | α :: _, .cons tp tps =>
    allocNull (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st (nl.weaken tp.nullable) tps

theorem allocPh_ren (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig) :
    (recs : List Type) → {r : Type} → (nid : Idx st.ntSig r) →
    (allocPh st ph recs).get ((DGNFNorm.allocPlaceholders st recs).ren nid) = ph.get nid
  | [], _, _ => rfl
  | α :: rest, _, nid => by
    simp only [allocPh, DGNFNorm.allocPlaceholders, Ren.comp]
    exact allocPh_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (ph.weaken true) rest (.there nid)

theorem allocNull_ren (st : OpenState arr Tok Payload) (nl : NTPred st.ntSig) :
    {recs : List Type} → (tps : CtxTp Tok recs) → {r : Type} → (nid : Idx st.ntSig r) →
    (allocNull st nl tps).get ((DGNFNorm.allocPlaceholders st recs).ren nid) = nl.get nid
  | [], .nil, _, _ => rfl
  | α :: _, .cons tp tps, _, nid => by
    simp only [allocNull, DGNFNorm.allocPlaceholders, Ren.comp]
    exact allocNull_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (nl.weaken tp.nullable) tps (.there nid)

theorem allocPh_val (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig) :
    (recs : List Type) → {α : Type} → (i : Idx recs α) →
    (allocPh st ph recs).get (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val) = true
  | α :: rest, _, .here => by
    simp only [allocPh, DGNFNorm.allocPlaceholders, lookup_here]
    exact allocPh_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (ph.weaken true) rest .here
  | α :: rest, _, .there i' => by
    simp only [allocPh, DGNFNorm.allocPlaceholders, lookup_there]
    exact allocPh_val (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (ph.weaken true) rest i'

theorem allocNull_val (st : OpenState arr Tok Payload) (nl : NTPred st.ntSig) :
    {recs : List Type} → (tps : CtxTp Tok recs) → {α : Type} → (i : Idx recs α) →
    (allocNull st nl tps).get (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val) =
    (CtxTp.lookup i tps).nullable
  | α :: _, .cons tp tps, _, .here => by
    simp only [allocNull, DGNFNorm.allocPlaceholders, lookup_here, CtxTp.lookup]
    exact allocNull_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (nl.weaken tp.nullable) tps .here
  | α :: _, .cons tp tps, _, .there i' => by
    simp only [allocNull, DGNFNorm.allocPlaceholders, lookup_there, CtxTp.lookup]
    exact allocNull_val (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (nl.weaken tp.nullable) tps i'

theorem allocPh_fresh (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig) :
    (recs : List Type) → {r : Type} → (nid : Idx (DGNFNorm.allocPlaceholders st recs).st.ntSig r) →
    (allocPh st ph recs).get nid = true →
    (DGNFNorm.collectIds (DGNFNorm.allocPlaceholders st recs).val).contains nid.toNat = true ∨
    ∃ old : Idx st.ntSig r, nid = (DGNFNorm.allocPlaceholders st recs).ren old
  | [], _, nid, _ => .inr ⟨nid, rfl⟩
  | α :: rest, _, nid, hPh => by
    simp only [allocPh, DGNFNorm.allocPlaceholders, DGNFNorm.collectIds, List.contains_cons,
      Bool.or_eq_true, beq_iff_eq] at hPh ⊢
    rcases allocPh_fresh (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
        (ph.weaken true) rest nid hPh with hIn | ⟨old1, hEq⟩
    · exact .inl (.inr hIn)
    · cases old1 with
      | here => exact .inl (.inl (by subst hEq; rfl))
      | there old0 => exact .inr ⟨old0, hEq⟩

theorem allocPlaceholders_stateInv [Action arr]
    {st : OpenState arr Tok Payload} {ph nl : NTPred st.ntSig}
    (hSt : StateInv st ph nl) :
    {recs : List Type} → (tps : CtxTp Tok recs) →
    StateInv (DGNFNorm.allocPlaceholders st recs).st (allocPh st ph recs) (allocNull st nl tps)
  | [], .nil => hSt
  | α :: _, .cons tp tps => by
    simp only [DGNFNorm.allocPlaceholders, allocPh, allocNull]
    have hStep := freshNT_stateInv st ph nl hSt (OpenNTDef.empty (r := α)) true tp.nullable
      (fun _ => rfl) (fun _ => rfl) (fun _ hM => by cases hM) (fun _ hM => by cases hM)
    exact allocPlaceholders_stateInv hStep tps

theorem allocPlaceholders_ntVarsEmptyPres
    {st : OpenState arr Tok Payload} :
    (recs : List Type) →
    {r : Type} → (nid : Idx st.ntSig r) →
    (HList.lookup nid st.nts).vars = [] →
    (HList.lookup ((DGNFNorm.allocPlaceholders st recs).ren nid)
      (DGNFNorm.allocPlaceholders st recs).st.nts).vars = []
  | [], _, _, hE => hE
  | α :: rest, _, nid, hE => by
    simp only [DGNFNorm.allocPlaceholders, Ren.comp]
    have h1 := freshNT_ntVarsEmpty_pres st (OpenNTDef.empty (r := α)) nid hE
    exact allocPlaceholders_ntVarsEmptyPres
      (st := (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st) rest (.there nid) h1

theorem allocPlaceholders_ntNullPres [Action arr]
    {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig} :
    {recs : List Type} → (tps : CtxTp Tok recs) →
    {r : Type} → (nid : Idx st.ntSig r) → (b : Bool) →
    NTNullBound st nl nid b →
    NTNullBound (DGNFNorm.allocPlaceholders st recs).st
      (allocNull st nl tps) ((DGNFNorm.allocPlaceholders st recs).ren nid) b
  | [], .nil, _, _, _, hB => hB
  | α :: _, .cons tp tps, _, nid, b, hB => by
    simp only [DGNFNorm.allocPlaceholders, allocNull, Ren.comp]
    have h1 := freshNT_ntNullBound_pres st nl (OpenNTDef.empty (r := α)) tp.nullable nid b hB
    exact allocPlaceholders_ntNullPres (st := (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st)
      (nl := nl.weaken tp.nullable) tps (.there nid) b h1

-- Lookup theorems for `copyRecDefs`, `copiedState`, and `oracleOverride`

theorem copyRecDefs_lookup_other {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig) :
    {recs : List Type} → (alphas bodyIds : HList (Idx ntSig) recs) →
    {r : Type} → (nid : Idx ntSig r) →
    (DGNFNorm.collectIds alphas).contains nid.toNat = false →
    HList.lookup nid (DGNFNorm.copyRecDefs nts alphas bodyIds) = HList.lookup nid nts
  | [], .nil, .nil, _, _, _ => rfl
  | _ :: _, .cons alpha alphas, .cons bodyId bodyIds, _, nid, hNot => by
    simp only [DGNFNorm.collectIds, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNot
    simp only [DGNFNorm.copyRecDefs]
    rw [copyRecDefs_lookup_other _ alphas bodyIds nid hNot.2]
    exact lookup_hupdate_ne alpha nid (fun h => hNot.1 h.symm) _ nts

theorem copyRecDefs_lookup_alpha {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig) :
    {recs : List Type} → (alphas bodyIds : HList (Idx ntSig) recs) →
    (∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat) →
    (∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat) →
    {α : Type} → (i : Idx recs α) →
    HList.lookup (HList.lookup i alphas) (DGNFNorm.copyRecDefs nts alphas bodyIds) =
    HList.lookup (HList.lookup i bodyIds) nts
  | _ :: _, .cons alpha alphas, .cons bodyId bodyIds, hDist, hDisj, _, .here => by
    simp only [DGNFNorm.copyRecDefs, lookup_here]
    have hNotIn : (DGNFNorm.collectIds alphas).contains alpha.toNat = false := by
      cases h : (DGNFNorm.collectIds alphas).contains alpha.toNat with
      | false => rfl
      | true =>
        rcases (mem_collectIds_iff alphas alpha.toNat).mp h with ⟨_, j, hj⟩
        have hEq := hDist (.there j) .here hj
        cases hEq
    rw [copyRecDefs_lookup_other _ alphas bodyIds alpha hNotIn]
    exact lookup_hupdate_same alpha _ nts
  | _ :: _, .cons alpha alphas, .cons bodyId bodyIds, hDist, hDisj, _, .there i' => by
    simp only [DGNFNorm.copyRecDefs, lookup_there]
    have hDist' : ∀ {α β} (i : Idx _ α) (j : Idx _ β),
        (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat :=
      fun i j h => Nat.succ.inj (hDist (.there i) (.there j) h)
    have hDisj' : ∀ {α β} (i : Idx _ α) (j : Idx _ β),
        (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat :=
      fun i j => hDisj (.there i) (.there j)
    rw [copyRecDefs_lookup_alpha _ alphas bodyIds hDist' hDisj' i']
    exact lookup_hupdate_ne alpha (HList.lookup i' bodyIds) (hDisj .here (.there i')) _ nts

/-- The `OpenState` obtained after running `DGNFNorm.copyRecDefs`. -/
abbrev copiedState (st : OpenState arr Tok Payload) {recs : List Type}
    (alphas bodyIds : HList (Idx st.ntSig) recs) : OpenState arr Tok Payload :=
  ⟨st.ntSig, st.loopSig, DGNFNorm.copyRecDefs st.nts alphas bodyIds, st.loops⟩

private def oracleOverrideFn {ntSig : List Type} (Φ : Oracle Tok ntSig) :
    {recs : List Type} → HList (Idx ntSig) recs →
    (∀ {α}, Idx recs α → TokLang Tok) →
    {r : Type} → Idx ntSig r → Option (TokLang Tok)
  | [], .nil, _, _, nid => Φ.get nid
  | _ :: _, .cons a rest, Ls, _, nid =>
    if nid.toNat = a.toNat then some (Ls .here)
    else oracleOverrideFn Φ rest (fun j => Ls (.there j)) nid

/-- Override oracle `Φ` on every placeholder `alphas_i` with `some (Ls i)`. -/
def oracleOverride {ntSig : List Type} (Φ : Oracle Tok ntSig)
    {recs : List Type} (alphas : HList (Idx ntSig) recs)
    (Ls : ∀ {α}, Idx recs α → TokLang Tok) : Oracle Tok ntSig :=
  ⟨oracleOverrideFn Φ alphas Ls⟩

theorem oracleOverride_other {ntSig : List Type} (Φ : Oracle Tok ntSig) :
    {recs : List Type} → (alphas : HList (Idx ntSig) recs) →
    (Ls : ∀ {α}, Idx recs α → TokLang Tok) →
    {r : Type} → (nid : Idx ntSig r) →
    (DGNFNorm.collectIds alphas).contains nid.toNat = false →
    (oracleOverride Φ alphas Ls).get nid = Φ.get nid
  | [], .nil, _, _, _, _ => rfl
  | _ :: _, .cons a rest, Ls, _, nid, hNot => by
    simp only [DGNFNorm.collectIds, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNot
    simp only [oracleOverride, oracleOverrideFn, hNot.1, ↓reduceIte]
    exact oracleOverride_other Φ rest (fun j => Ls (.there j)) nid hNot.2

theorem oracleOverride_alpha {ntSig : List Type} (Φ : Oracle Tok ntSig) :
    {recs : List Type} → (alphas : HList (Idx ntSig) recs) →
    (Ls : ∀ {α}, Idx recs α → TokLang Tok) →
    (∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat) →
    {α : Type} → (i : Idx recs α) →
    (oracleOverride Φ alphas Ls).get (HList.lookup i alphas) = some (Ls i)
  | _ :: _, .cons a _, _, _, _, .here => by
    simp only [oracleOverride, oracleOverrideFn, lookup_here, ↓reduceIte]
  | _ :: _, .cons a rest, Ls, hDist, _, .there i' => by
    have hNe : (HList.lookup i' rest).toNat ≠ a.toNat := by
      intro hEq
      have h0 := hDist (.there i') .here hEq
      cases h0
    simp only [oracleOverride, oracleOverrideFn, lookup_there, hNe, ↓reduceIte]
    have hDist' : ∀ {α β} (i : Idx _ α) (j : Idx _ β),
        (HList.lookup i rest).toNat = (HList.lookup j rest).toNat → i.toNat = j.toNat :=
      fun i j h => Nat.succ.inj (hDist (.there i) (.there j) h)
    exact oracleOverride_alpha Φ rest (fun j => Ls (.there j)) hDist' i'

/-- Post-fixed-point induction for `copiedState`: any match in `copiedState` embeds into `st` under `oracleOverride`. -/
theorem copied_to_orig (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (Ls : ∀ {α}, Idx recs α → TokLang Tok)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hDisj : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat)
    (hPhiNone : ∀ {α} (i : Idx recs α), Φ.get (HList.lookup i alphas) = none)
    (hPostFix : ∀ {α} (i : Idx recs α) w,
      MatchesOpen_NT st (oracleOverride Φ alphas Ls) (HList.lookup i bodyIds) w → Ls i w) :
    (∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT (copiedState st alphas bodyIds) Φ nid w →
      MatchesOpen_NT st (oracleOverride Φ alphas Ls) nid w) ∧
    (∀ {acc} (lid : Idx st.loopSig acc) w,
      MatchesOpen_Loop (copiedState st alphas bodyIds) Φ lid w →
      MatchesOpen_Loop st (oracleOverride Φ alphas Ls) lid w) := by
  let Φ' := oracleOverride Φ alphas Ls
  apply matchesOpen_ind (copiedState st alphas bodyIds) Φ (MatchesOpen_NT st Φ') (MatchesOpen_Loop st Φ')
  · intro r nid L w hO hL
    cases hIn : (DGNFNorm.collectIds alphas).contains nid.toNat with
    | false =>
      rw [matchesOpen_NT_iff]
      exact .inl ⟨L, by rw [oracleOverride_other Φ alphas Ls nid hIn]; exact hO, hL⟩
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hIn with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
      cases hTy; dsimp only at hIdx; subst hIdx
      rw [hPhiNone i] at hO; cases hO
  · intro r nid w hD
    cases hIn : (DGNFNorm.collectIds alphas).contains nid.toNat with
    | false =>
      dsimp only [copiedState] at hD
      rw [copyRecDefs_lookup_other st.nts alphas bodyIds nid hIn] at hD
      exact (matchesOpen_NT_iff st Φ' nid w).mpr (.inr hD)
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hIn with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
      cases hTy; dsimp only at hIdx; subst hIdx
      dsimp only [copiedState] at hD
      rw [copyRecDefs_lookup_alpha st.nts alphas bodyIds hDist hDisj i] at hD
      have hBody : MatchesOpen_NT st Φ' (HList.lookup i bodyIds) w :=
        (matchesOpen_NT_iff st Φ' (HList.lookup i bodyIds) w).mpr (.inr hD)
      have hLi : Ls i w := hPostFix i w hBody
      exact (matchesOpen_NT_iff st Φ' (HList.lookup i alphas) w).mpr
        (.inl ⟨Ls i, oracleOverride_alpha Φ alphas Ls hDist i, hLi⟩)
  · intro acc lid
    exact (matchesOpen_Loop_iff st Φ' lid []).mpr (.inl rfl)
  · intro acc lid w1 w2 hS hR
    exact (matchesOpen_Loop_iff st Φ' lid (w1 ++ w2)).mpr (.inr ⟨w1, w2, rfl, hS, hR⟩)

/-- Every match in `st` under `oracleOverride` using `copiedState`'s own placeholder languages embeds into `copiedState`. -/
theorem orig_to_copied (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hAlphaEmpty : ∀ {α} (i : Idx recs α), HList.lookup (HList.lookup i alphas) st.nts = OpenNTDef.empty) :
    let Ls : ∀ {α}, Idx recs α → TokLang Tok :=
      fun i => MatchesOpen_NT (copiedState st alphas bodyIds) Φ (HList.lookup i alphas)
    (∀ {r} (nid : Idx st.ntSig r) w,
      MatchesOpen_NT st (oracleOverride Φ alphas Ls) nid w →
      MatchesOpen_NT (copiedState st alphas bodyIds) Φ nid w) ∧
    (∀ {acc} (lid : Idx st.loopSig acc) w,
      MatchesOpen_Loop st (oracleOverride Φ alphas Ls) lid w →
      MatchesOpen_Loop (copiedState st alphas bodyIds) Φ lid w) := by
  intro Ls
  let stC := copiedState st alphas bodyIds
  apply matchesOpen_ind st (oracleOverride Φ alphas Ls) (MatchesOpen_NT stC Φ) (MatchesOpen_Loop stC Φ)
  · intro r nid L w hO hL
    cases hIn : (DGNFNorm.collectIds alphas).contains nid.toNat with
    | false =>
      rw [oracleOverride_other Φ alphas Ls nid hIn] at hO
      exact (matchesOpen_NT_iff stC Φ nid w).mpr (.inl ⟨L, hO, hL⟩)
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hIn with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
      cases hTy; dsimp only at hIdx; subst hIdx
      rw [oracleOverride_alpha Φ alphas Ls hDist i] at hO
      cases hO; exact hL
  · intro r nid w hD
    cases hIn : (DGNFNorm.collectIds alphas).contains nid.toNat with
    | false =>
      rw [matchesOpen_NT_iff]
      refine .inr ?_
      dsimp only [stC, copiedState]
      rw [copyRecDefs_lookup_other st.nts alphas bodyIds nid hIn]
      exact hD
    | true =>
      rcases (mem_collectIds_iff alphas nid.toNat).mp hIn with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
      cases hTy; dsimp only at hIdx; subst hIdx
      rw [hAlphaEmpty i] at hD
      simp [OpenNTDef.MatchesDef, OpenNTDef.empty] at hD
  · intro acc lid
    exact (matchesOpen_Loop_iff stC Φ lid []).mpr (.inl rfl)
  · intro acc lid w1 w2 hS hR
    exact (matchesOpen_Loop_iff stC Φ lid (w1 ++ w2)).mpr (.inr ⟨w1, w2, rfl, hS, hR⟩)

/-- In `copiedState`, any match of `bodyIds_i` transfers to `alphas_i` (when `Φ.get bodyIds_i = none`). -/
theorem copiedState_body_to_alpha (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {recs : List Type} (alphas bodyIds : HList (Idx st.ntSig) recs)
    (hDist : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat = (HList.lookup j alphas).toNat → i.toNat = j.toNat)
    (hDisj : ∀ {α β} (i : Idx recs α) (j : Idx recs β),
      (HList.lookup i alphas).toNat ≠ (HList.lookup j bodyIds).toNat)
    {α : Type} (i : Idx recs α)
    (hPhiBody : Φ.get (HList.lookup i bodyIds) = none)
    {w : List Tok}
    (h : MatchesOpen_NT (copiedState st alphas bodyIds) Φ (HList.lookup i bodyIds) w) :
    MatchesOpen_NT (copiedState st alphas bodyIds) Φ (HList.lookup i alphas) w := by
  have hNotIn : (DGNFNorm.collectIds alphas).contains (HList.lookup i bodyIds).toNat = false := by
    cases hC : (DGNFNorm.collectIds alphas).contains (HList.lookup i bodyIds).toNat with
    | false => rfl
    | true =>
      rcases (mem_collectIds_iff alphas _).mp hC with ⟨β, j, hj⟩
      exact absurd hj (hDisj j i)
  rw [matchesOpen_NT_iff] at h ⊢
  rcases h with ⟨L, hO, _⟩ | hD
  · rw [hPhiBody] at hO; cases hO
  · refine .inr ?_
    dsimp only [copiedState] at hD ⊢
    rw [copyRecDefs_lookup_other st.nts alphas bodyIds (HList.lookup i bodyIds) hNotIn] at hD
    rw [copyRecDefs_lookup_alpha st.nts alphas bodyIds hDist hDisj i]
    exact hD

end RecFixSection
end Lasp
