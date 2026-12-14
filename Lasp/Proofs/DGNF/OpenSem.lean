import Lasp.DGNF
import Lasp.Proofs.Grammar

/-!
# Lasp.Proofs.DGNF.OpenSem

Step-indexed open-state denotational semantics for `OpenState` with placeholder
oracles (`Oracle`) and predicate maps (`NTPred`), together with:
- `matchesOpen_ind`: single Knaster–Tarski least fixed-point induction principle
  (eliminating mutually inductive proof blocks and dependent elimination casts);
- `matchesOpen_sim`: general state-simulation theorem unifying renaming,
  oracle monotonicity, `freshNT`, and `freshLoop`;
- `ShiftRen`, `idxSplit`, `StateInv`, `OracleValid`, `EnvSynInv`, `EnvSemInv`.
-/

namespace Lasp

-- ---------------------------------------------------------------------------
-- 1. `Idx`, `HList`, and `ShiftRen` helpers
-- ---------------------------------------------------------------------------

section IdxHListHelpers

@[simp] theorem lookup_here {f : Type → Type u} {α : Type} {sig : List Type}
    (x : f α) (xs : HList f sig) :
    HList.lookup .here (HList.cons x xs) = x := rfl

@[simp] theorem lookup_there {f : Type → Type u} {α β : Type} {sig : List Type}
    (i : Idx sig β) (x : f α) (xs : HList f sig) :
    HList.lookup (.there i) (HList.cons x xs) = HList.lookup i xs := rfl

theorem lookup_hlist_map {f : Type → Type u} {h : Type → Type v}
    (g : {α : Type} → f α → h α) :
    {sig : List Type} → {α : Type} → (i : Idx sig α) → (xs : HList f sig) →
    HList.lookup i (HList.map g xs) = g (HList.lookup i xs)
  | _ :: _, _, .here, .cons _ _ => rfl
  | _ :: _, _, .there i, .cons _ xs => lookup_hlist_map g i xs

theorem idx_toNat_eq :
    {sig : List Type} → {α β : Type} → (i : Idx sig α) → (j : Idx sig β) →
    i.toNat = j.toNat → ∃ h : α = β, h ▸ i = j
  | _ :: _, _, _, .here, .here, _ => ⟨rfl, rfl⟩
  | _ :: _, _, _, .here, .there _, h => by simp [Idx.toNat] at h
  | _ :: _, _, _, .there _, .here, h => by simp [Idx.toNat] at h
  | _ :: _, _, _, .there i, .there j, h => by
    simp only [Idx.toNat, Nat.add_right_cancel_iff] at h
    rcases idx_toNat_eq i j h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem idx_toNat_inj {sig : List Type} {α : Type} {i j : Idx sig α}
    (h : i.toNat = j.toNat) : i = j := by
  rcases idx_toNat_eq i j h with ⟨_, hEq⟩
  exact hEq

theorem lookup_hupdate_same {f : Type → Type u} :
    {sig : List Type} → {α : Type} → (i : Idx sig α) → (v : f α) → (xs : HList f sig) →
    HList.lookup i (DGNFNorm.hupdate i v xs) = v
  | _ :: _, _, .here, _, .cons _ _ => rfl
  | _ :: _, _, .there i, v, .cons _ xs => lookup_hupdate_same i v xs

theorem lookup_hupdate_ne {f : Type → Type u} :
    {sig : List Type} → {α β : Type} → (i : Idx sig α) → (j : Idx sig β) →
    i.toNat ≠ j.toNat → (v : f α) → (xs : HList f sig) →
    HList.lookup j (DGNFNorm.hupdate i v xs) = HList.lookup j xs
  | _ :: _, _, _, .here, .here, hNe, _, .cons _ _ => absurd rfl hNe
  | _ :: _, _, _, .here, .there _, _, _, .cons _ _ => rfl
  | _ :: _, _, _, .there _, .here, _, _, .cons _ _ => rfl
  | _ :: _, _, _, .there i, .there j, hNe, v, .cons _ xs =>
    lookup_hupdate_ne i j (fun h => hNe (by simp [Idx.toNat, h])) v xs

/-- A renaming `r` shifts every index's `toNat` by a constant offset `k`. -/
def ShiftRen (k : Nat) (r : Ren sig1 sig2) : Prop :=
  ∀ {α : Type} (i : Idx sig1 α), (r i).toNat = i.toNat + k

theorem shiftRen_id : ShiftRen 0 (Ren.id (ctx := sig)) := by
  intro _ _; simp [Ren.id]

theorem shiftRen_weaken : ShiftRen 1 (Ren.weaken (α := α) (ctx := sig)) := by
  intro _ _; simp [Ren.weaken, Idx.toNat]

theorem shiftRen_comp {k1 k2 : Nat} {r1 : Ren s1 s2} {r2 : Ren s2 s3}
    (h1 : ShiftRen k1 r1) (h2 : ShiftRen k2 r2) :
    ShiftRen (k1 + k2) (Ren.comp r2 r1) := by
  intro _ i
  simp only [Ren.comp, h2 (r1 i), h1 i, Nat.add_assoc]

theorem shiftRen_inj {k : Nat} {r : Ren s1 s2} (hr : ShiftRen k r)
    {α β : Type} {i : Idx s1 α} {j : Idx s1 β}
    (h : (r i).toNat = (r j).toNat) : i.toNat = j.toNat := by
  rw [hr i, hr j] at h
  omega

def idxSplit : {xs ys : List Type} → {α : Type} → Idx (xs ++ ys) α → Idx xs α ⊕ Idx ys α
  | [], _, _, i => .inr i
  | _ :: _, _, _, .here => .inl .here
  | _ :: _, _, _, .there i =>
    match idxSplit i with
    | .inl j => .inl (.there j)
    | .inr j => .inr j

theorem lookup_append_inl {g : Type → Type u} :
    {xs ys : List Type} → {α : Type} → (x : Idx (xs ++ ys) α) → {i : Idx xs α} →
    idxSplit x = .inl i → (hs1 : HList g xs) → (hs2 : HList g ys) →
    HList.lookup x (HList.append hs1 hs2) = HList.lookup i hs1
  | [], _, _, _, _, h, _, _ => by cases h
  | _ :: _, _, _, .here, _, h, .cons _ _, _ => by cases h; rfl
  | _ :: _, _, _, .there x, _, h, .cons _ hs1, hs2 => by
    simp only [idxSplit] at h
    cases hS : idxSplit x with
    | inl j =>
      rw [hS] at h; cases h
      exact lookup_append_inl x hS hs1 hs2
    | inr _ => rw [hS] at h; cases h

theorem lookup_append_inr {g : Type → Type u} :
    {xs ys : List Type} → {α : Type} → (x : Idx (xs ++ ys) α) → {j : Idx ys α} →
    idxSplit x = .inr j → (hs1 : HList g xs) → (hs2 : HList g ys) →
    HList.lookup x (HList.append hs1 hs2) = HList.lookup j hs2
  | [], _, _, _, _, h, .nil, _ => by cases h; rfl
  | _ :: _, _, _, .here, _, h, .cons _ _, _ => by cases h
  | _ :: _, _, _, .there x, _, h, .cons _ hs1, hs2 => by
    simp only [idxSplit] at h
    cases hS : idxSplit x with
    | inl _ => rw [hS] at h; cases h
    | inr k =>
      rw [hS] at h; cases h
      exact lookup_append_inr x hS hs1 hs2

end IdxHListHelpers

-- ---------------------------------------------------------------------------
-- 2. `Oracle` and `NTPred` structures
-- ---------------------------------------------------------------------------

/-- Hypothetical token languages assigned to active placeholder NTs. -/
structure Oracle (Tok : Type) (ntSig : List Type) where
  get : ∀ {r : Type}, Idx ntSig r → Option (TokLang Tok)

@[ext]
theorem Oracle.ext {Tok : Type} {ntSig : List Type} {Φ1 Φ2 : Oracle Tok ntSig}
    (h : ∀ {r : Type} (i : Idx ntSig r), Φ1.get i = Φ2.get i) : Φ1 = Φ2 := by
  cases Φ1; cases Φ2; congr; funext r i; exact h i

def Oracle.empty (Tok : Type) (ntSig : List Type) : Oracle Tok ntSig :=
  ⟨fun _ => none⟩

def Oracle.weaken {Tok α : Type} {ntSig : List Type} (Φ : Oracle Tok ntSig) :
    Oracle Tok (α :: ntSig) :=
  ⟨fun | .here => none | .there i => Φ.get i⟩

def Oracle.pullback {Tok : Type} {sig1 sig2 : List Type}
    (ren : Ren sig1 sig2) (Φ : Oracle Tok sig2) : Oracle Tok sig1 :=
  ⟨fun i => Φ.get (ren i)⟩

@[simp] theorem Oracle.empty_get {Tok : Type} {ntSig : List Type} {r : Type} (i : Idx ntSig r) :
    (Oracle.empty Tok ntSig).get i = none := rfl

@[simp] theorem Oracle.weaken_here {Tok α : Type} {ntSig : List Type} (Φ : Oracle Tok ntSig) :
    (Φ.weaken (α := α)).get .here = none := rfl

@[simp] theorem Oracle.weaken_there {Tok α r : Type} {ntSig : List Type}
    (Φ : Oracle Tok ntSig) (i : Idx ntSig r) :
    (Φ.weaken (α := α)).get (.there i) = Φ.get i := rfl

@[simp] theorem Oracle.pullback_get {Tok : Type} {sig1 sig2 : List Type}
    (ren : Ren sig1 sig2) (Φ : Oracle Tok sig2) {r : Type} (i : Idx sig1 r) :
    (Φ.pullback ren).get i = Φ.get (ren i) := rfl

theorem Oracle.eq_weaken {Tok α : Type} {ntSig : List Type}
    (Φ' : Oracle Tok (α :: ntSig)) (hHere : Φ'.get .here = none) :
    Φ' = (Φ'.pullback Ren.weaken).weaken := by
  apply Oracle.ext
  intro r i
  cases i with
  | here => exact hHere
  | there _ => rfl

/-- Boolean predicate on NT indices of a given signature. -/
structure NTPred (ntSig : List Type) where
  get : ∀ {r : Type}, Idx ntSig r → Bool

@[ext]
theorem NTPred.ext {ntSig : List Type} {p1 p2 : NTPred ntSig}
    (h : ∀ {r : Type} (i : Idx ntSig r), p1.get i = p2.get i) : p1 = p2 := by
  cases p1; cases p2; congr; funext r i; exact h i

def NTPred.empty (ntSig : List Type) : NTPred ntSig :=
  ⟨fun _ => false⟩

def NTPred.weaken {α : Type} {ntSig : List Type} (p : NTPred ntSig) (v : Bool := false) :
    NTPred (α :: ntSig) :=
  ⟨fun | .here => v | .there i => p.get i⟩

@[simp] theorem NTPred.empty_get {ntSig : List Type} {r : Type} (i : Idx ntSig r) :
    (NTPred.empty ntSig).get i = false := rfl

@[simp] theorem NTPred.weaken_here {α : Type} {ntSig : List Type} (p : NTPred ntSig) (v : Bool) :
    (p.weaken (α := α) v).get .here = v := rfl

@[simp] theorem NTPred.weaken_there {α r : Type} {ntSig : List Type}
    (p : NTPred ntSig) (v : Bool) (i : Idx ntSig r) :
    (p.weaken (α := α) v).get (.there i) = p.get i := rfl

-- ---------------------------------------------------------------------------
-- 3. Step-indexed open-state semantics & `matchesOpen_ind`
-- ---------------------------------------------------------------------------

section OpenSemantics
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

/-- Structural semantics of an `NTSeq` given interpretations of NTs and loops. -/
def MatchesSeqN {ntSig loopSig : List Type}
    (MNT : ∀ {r}, Idx ntSig r → TokLang Tok)
    (MLoop : ∀ {acc}, Idx loopSig acc → TokLang Tok) :
    {x y : Type} → NTSeq ntSig loopSig arr x y → TokLang Tok
  | _, _, .nil, w => w = []
  | _, _, .cons nid rest, w =>
    ∃ w1 w2, w = w1 ++ w2 ∧ MNT nid w1 ∧ MatchesSeqN MNT MLoop rest w2
  | _, _, .loop lid rest, w =>
    ∃ w1 w2, w = w1 ++ w2 ∧ MLoop lid w1 ∧ MatchesSeqN MNT MLoop rest w2
  | _, _, .map _ rest, w => MatchesSeqN MNT MLoop rest w

/-- One-step language semantics of an `OpenNTDef`. -/
def OpenNTDef.MatchesDef {ntSig loopSig : List Type}
    (MNT : ∀ {r}, Idx ntSig r → TokLang Tok)
    (MLoop : ∀ {acc}, Idx loopSig acc → TokLang Tok)
    {r : Type} (d : OpenNTDef ntSig loopSig arr Tok Payload r) (w : List Tok) : Prop :=
  (d.eps.isSome = true ∧ w = []) ∨
  (∃ tp ∈ d.terms, ∃ w1, w = tp.tok :: w1 ∧ MatchesSeqN MNT MLoop tp.seq w1) ∨
  (∃ vp ∈ d.vars, ∃ w1 w2, w = w1 ++ w2 ∧ MNT vp.varId w1 ∧ MatchesSeqN MNT MLoop vp.seq w2)

/-- One-step iteration semantics of an `OpenLoopDef` (taking `d` as one parameter avoids `d.elem` casts). -/
def OpenLoopDef.MatchesStep {ntSig loopSig : List Type}
    (MNT : ∀ {r}, Idx ntSig r → TokLang Tok)
    (MLoop : ∀ {acc}, Idx loopSig acc → TokLang Tok)
    {acc : Type} (d : OpenLoopDef ntSig loopSig arr Tok Payload acc) (w : List Tok) : Prop :=
  (∃ tp ∈ d.terms, ∃ w1, w = tp.tok :: w1 ∧ MatchesSeqN MNT MLoop tp.seq w1) ∨
  (∃ vp ∈ d.vars, ∃ w1 w2, w = w1 ++ w2 ∧ MNT vp.varId w1 ∧ MatchesSeqN MNT MLoop vp.seq w2)

/- Fuel-indexed denotational semantics of `OpenState` with placeholder oracle `Φ`. -/
mutual
def MatchesOpenNTN (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    Nat → ∀ {r}, Idx st.ntSig r → TokLang Tok
  | 0, _, _, _ => False
  | n + 1, _, nid, w =>
    (∃ L, Φ.get nid = some L ∧ L w) ∨
    (HList.lookup nid st.nts).MatchesDef (MatchesOpenNTN st Φ n) (MatchesOpenLoopN st Φ n) w

def MatchesOpenLoopN (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    Nat → ∀ {acc}, Idx st.loopSig acc → TokLang Tok
  | 0, _, _, _ => False
  | n + 1, _, lid, w =>
    w = [] ∨
    ∃ w1 w2, w = w1 ++ w2 ∧
      (HList.lookup lid st.loops).MatchesStep (MatchesOpenNTN st Φ n) (MatchesOpenLoopN st Φ n) w1 ∧
      MatchesOpenLoopN st Φ n lid w2
end

def MatchesOpen_NT (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) : Prop :=
  ∃ n, MatchesOpenNTN st Φ n nid w

def MatchesOpen_Loop (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (lid : Idx st.loopSig acc) (w : List Tok) : Prop :=
  ∃ n, MatchesOpenLoopN st Φ n lid w

def MatchesOpen_Seq (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x y : Type} (s : NTSeq st.ntSig st.loopSig arr x y) (w : List Tok) : Prop :=
  MatchesSeqN (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) s w

-- Monotonicity of `MatchesSeqN`, `MatchesDef`, `MatchesStep`, and fuel `n`

theorem matchesSeqN_mono {ntSig loopSig : List Type}
    {MNT1 MNT2 : ∀ {r}, Idx ntSig r → TokLang Tok}
    {MLoop1 MLoop2 : ∀ {acc}, Idx loopSig acc → TokLang Tok}
    (hNT : ∀ {r} (nid : Idx ntSig r) w, MNT1 nid w → MNT2 nid w)
    (hLoop : ∀ {acc} (lid : Idx loopSig acc) w, MLoop1 lid w → MLoop2 lid w) :
    {x y : Type} → (s : NTSeq ntSig loopSig arr x y) → ∀ {w},
    MatchesSeqN MNT1 MLoop1 s w → MatchesSeqN MNT2 MLoop2 s w
  | _, _, .nil, _, h => h
  | _, _, .cons _ rest, _, h => by
    rcases h with ⟨w1, w2, hw, h1, h2⟩
    exact ⟨w1, w2, hw, hNT _ _ h1, matchesSeqN_mono hNT hLoop rest h2⟩
  | _, _, .loop _ rest, _, h => by
    rcases h with ⟨w1, w2, hw, h1, h2⟩
    exact ⟨w1, w2, hw, hLoop _ _ h1, matchesSeqN_mono hNT hLoop rest h2⟩
  | _, _, .map _ rest, _, h => matchesSeqN_mono hNT hLoop rest h

theorem matchesDef_mono {ntSig loopSig : List Type}
    {MNT1 MNT2 : ∀ {r}, Idx ntSig r → TokLang Tok}
    {MLoop1 MLoop2 : ∀ {acc}, Idx loopSig acc → TokLang Tok}
    (hNT : ∀ {r} (nid : Idx ntSig r) w, MNT1 nid w → MNT2 nid w)
    (hLoop : ∀ {acc} (lid : Idx loopSig acc) w, MLoop1 lid w → MLoop2 lid w)
    {r : Type} {d : OpenNTDef ntSig loopSig arr Tok Payload r} {w : List Tok} :
    d.MatchesDef MNT1 MLoop1 w → d.MatchesDef MNT2 MLoop2 w
  | .inl h => .inl h
  | .inr (.inl ⟨tp, hM, w1, hw, hS⟩) =>
    .inr (.inl ⟨tp, hM, w1, hw, matchesSeqN_mono hNT hLoop tp.seq hS⟩)
  | .inr (.inr ⟨vp, hM, w1, w2, hw, hV, hS⟩) =>
    .inr (.inr ⟨vp, hM, w1, w2, hw, hNT _ _ hV, matchesSeqN_mono hNT hLoop vp.seq hS⟩)

theorem matchesStep_mono {ntSig loopSig : List Type}
    {MNT1 MNT2 : ∀ {r}, Idx ntSig r → TokLang Tok}
    {MLoop1 MLoop2 : ∀ {acc}, Idx loopSig acc → TokLang Tok}
    (hNT : ∀ {r} (nid : Idx ntSig r) w, MNT1 nid w → MNT2 nid w)
    (hLoop : ∀ {acc} (lid : Idx loopSig acc) w, MLoop1 lid w → MLoop2 lid w)
    {acc : Type} {d : OpenLoopDef ntSig loopSig arr Tok Payload acc} {w : List Tok} :
    d.MatchesStep MNT1 MLoop1 w → d.MatchesStep MNT2 MLoop2 w
  | .inl ⟨tp, hM, w1, hw, hS⟩ =>
    .inl ⟨tp, hM, w1, hw, matchesSeqN_mono hNT hLoop tp.seq hS⟩
  | .inr ⟨vp, hM, w1, w2, hw, hV, hS⟩ =>
    .inr ⟨vp, hM, w1, w2, hw, hNT _ _ hV, matchesSeqN_mono hNT hLoop vp.seq hS⟩

theorem matchesOpenN_mono (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    ∀ {n m : Nat}, n ≤ m →
    (∀ {r} (nid : Idx st.ntSig r) w, MatchesOpenNTN st Φ n nid w → MatchesOpenNTN st Φ m nid w) ∧
    (∀ {acc} (lid : Idx st.loopSig acc) w, MatchesOpenLoopN st Φ n lid w → MatchesOpenLoopN st Φ m lid w)
  | 0, _, _ => ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
  | n + 1, 0, hLe => by omega
  | n + 1, m + 1, hLe => by
    have ih := matchesOpenN_mono st Φ (Nat.le_of_succ_le_succ hLe)
    refine ⟨fun nid w h => ?_, fun lid w h => ?_⟩
    · rcases h with hO | hD
      · exact .inl hO
      · exact .inr (matchesDef_mono ih.1 ih.2 hD)
    · rcases h with rfl | ⟨w1, w2, hw, hS, hR⟩
      · exact .inl rfl
      · exact .inr ⟨w1, w2, hw, matchesStep_mono ih.1 ih.2 hS, ih.2 lid w2 hR⟩

theorem matchesSeqN_exists_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    {x y : Type} → (s : NTSeq st.ntSig st.loopSig arr x y) → (w : List Tok) →
    MatchesOpen_Seq st Φ s w ↔
    ∃ n, MatchesSeqN (MatchesOpenNTN st Φ n) (MatchesOpenLoopN st Φ n) s w
  | _, _, .nil, w =>
    ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
  | _, _, .cons nid rest, w => by
    constructor
    · rintro ⟨w1, w2, hw, ⟨n1, h1⟩, h2⟩
      rcases (matchesSeqN_exists_iff st Φ rest w2).mp h2 with ⟨n2, h2'⟩
      refine ⟨max n1 n2, w1, w2, hw, ?_, ?_⟩
      · exact (matchesOpenN_mono st Φ (Nat.le_max_left n1 n2)).1 nid w1 h1
      · exact matchesSeqN_mono
          (matchesOpenN_mono st Φ (Nat.le_max_right n1 n2)).1
          (matchesOpenN_mono st Φ (Nat.le_max_right n1 n2)).2 rest h2'
    · rintro ⟨n, w1, w2, hw, h1, h2⟩
      exact ⟨w1, w2, hw, ⟨n, h1⟩, (matchesSeqN_exists_iff st Φ rest w2).mpr ⟨n, h2⟩⟩
  | _, _, .loop lid rest, w => by
    constructor
    · rintro ⟨w1, w2, hw, ⟨n1, h1⟩, h2⟩
      rcases (matchesSeqN_exists_iff st Φ rest w2).mp h2 with ⟨n2, h2'⟩
      refine ⟨max n1 n2, w1, w2, hw, ?_, ?_⟩
      · exact (matchesOpenN_mono st Φ (Nat.le_max_left n1 n2)).2 lid w1 h1
      · exact matchesSeqN_mono
          (matchesOpenN_mono st Φ (Nat.le_max_right n1 n2)).1
          (matchesOpenN_mono st Φ (Nat.le_max_right n1 n2)).2 rest h2'
    · rintro ⟨n, w1, w2, hw, h1, h2⟩
      exact ⟨w1, w2, hw, ⟨n, h1⟩, (matchesSeqN_exists_iff st Φ rest w2).mpr ⟨n, h2⟩⟩
  | _, _, .map _ rest, w => matchesSeqN_exists_iff st Φ rest w

/-- Exact unfolding equation for `MatchesOpen_NT`. -/
theorem matchesOpen_NT_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT st Φ nid w ↔
    (∃ L, Φ.get nid = some L ∧ L w) ∨
    (HList.lookup nid st.nts).MatchesDef (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) w := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ n =>
      rcases hn with hO | hD
      · exact .inl hO
      · exact .inr (matchesDef_mono (fun _ _ h => ⟨n, h⟩) (fun _ _ h => ⟨n, h⟩) hD)
  · rintro (hO | hD)
    · exact ⟨1, .inl hO⟩
    · rcases hD with hE | ⟨tp, hM, w1, hw, hS⟩ | ⟨vp, hM, w1, w2, hw, ⟨n1, h1⟩, h2⟩
      · exact ⟨1, .inr (.inl hE)⟩
      · rcases (matchesSeqN_exists_iff st Φ tp.seq w1).mp hS with ⟨n, hn⟩
        exact ⟨n + 1, .inr (.inr (.inl ⟨tp, hM, w1, hw, hn⟩))⟩
      · rcases (matchesSeqN_exists_iff st Φ vp.seq w2).mp h2 with ⟨n2, h2'⟩
        refine ⟨max n1 n2 + 1, .inr (.inr (.inr ⟨vp, hM, w1, w2, hw, ?_, ?_⟩))⟩
        · exact (matchesOpenN_mono st Φ (Nat.le_max_left n1 n2)).1 _ _ h1
        · exact matchesSeqN_mono
            (matchesOpenN_mono st Φ (Nat.le_max_right n1 n2)).1
            (matchesOpenN_mono st Φ (Nat.le_max_right n1 n2)).2 vp.seq h2'

/-- Exact unfolding equation for `MatchesOpen_Loop`. -/
theorem matchesOpen_Loop_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (lid : Idx st.loopSig acc) (w : List Tok) :
    MatchesOpen_Loop st Φ lid w ↔
    w = [] ∨
    ∃ w1 w2, w = w1 ++ w2 ∧
      (HList.lookup lid st.loops).MatchesStep (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) w1 ∧
      MatchesOpen_Loop st Φ lid w2 := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ n =>
      rcases hn with rfl | ⟨w1, w2, hw, hS, hR⟩
      · exact .inl rfl
      · exact .inr ⟨w1, w2, hw,
          matchesStep_mono (fun _ _ h => ⟨n, h⟩) (fun _ _ h => ⟨n, h⟩) hS, ⟨n, hR⟩⟩
  · rintro (rfl | ⟨w1, w2, hw, hS, ⟨n2, hR⟩⟩)
    · exact ⟨1, .inl rfl⟩
    · rcases hS with ⟨tp, hM, w1', hw1, hSeq⟩ | ⟨vp, hM, u1, u2, hu, ⟨n1, h1⟩, hSeq⟩
      · rcases (matchesSeqN_exists_iff st Φ tp.seq w1').mp hSeq with ⟨n1, h1'⟩
        refine ⟨max n1 n2 + 1, .inr ⟨w1, w2, hw, .inl ⟨tp, hM, w1', hw1, ?_⟩, ?_⟩⟩
        · exact matchesSeqN_mono
            (matchesOpenN_mono st Φ (Nat.le_max_left n1 n2)).1
            (matchesOpenN_mono st Φ (Nat.le_max_left n1 n2)).2 tp.seq h1'
        · exact (matchesOpenN_mono st Φ (Nat.le_max_right n1 n2)).2 lid w2 hR
      · rcases (matchesSeqN_exists_iff st Φ vp.seq u2).mp hSeq with ⟨nS, hS'⟩
        let m := max (max n1 nS) n2
        have hM1 := matchesOpenN_mono st Φ (Nat.le_trans (Nat.le_max_left n1 nS) (Nat.le_max_left _ n2))
        have hMS := matchesOpenN_mono st Φ (Nat.le_trans (Nat.le_max_right n1 nS) (Nat.le_max_left _ n2))
        have hM2 := matchesOpenN_mono st Φ (Nat.le_max_right (max n1 nS) n2)
        exact ⟨m + 1, .inr ⟨w1, w2, hw, .inr ⟨vp, hM, u1, u2, hu,
          hM1.1 _ _ h1, matchesSeqN_mono hMS.1 hMS.2 vp.seq hS'⟩, hM2.2 lid w2 hR⟩⟩

/--
**Master Knaster–Tarski Least Fixed-Point Induction Principle (`matchesOpen_ind`)**:
Proves any property `(P_NT, P_Loop)` for all derivations of `MatchesOpen_NT` and
`MatchesOpen_Loop` in a single fuel induction — replacing all 3-way mutual inductions.
-/
theorem matchesOpen_ind
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    (P_NT : ∀ {r}, Idx st.ntSig r → TokLang Tok)
    (P_Loop : ∀ {acc}, Idx st.loopSig acc → TokLang Tok)
    (hOracle : ∀ {r} (nid : Idx st.ntSig r) L w, Φ.get nid = some L → L w → P_NT nid w)
    (hNT : ∀ {r} (nid : Idx st.ntSig r) w,
      (HList.lookup nid st.nts).MatchesDef P_NT P_Loop w → P_NT nid w)
    (hLoopNil : ∀ {acc} (lid : Idx st.loopSig acc), P_Loop lid [])
    (hLoopStep : ∀ {acc} (lid : Idx st.loopSig acc) w1 w2,
      (HList.lookup lid st.loops).MatchesStep P_NT P_Loop w1 → P_Loop lid w2 → P_Loop lid (w1 ++ w2)) :
    (∀ {r} (nid : Idx st.ntSig r) w, MatchesOpen_NT st Φ nid w → P_NT nid w) ∧
    (∀ {acc} (lid : Idx st.loopSig acc) w, MatchesOpen_Loop st Φ lid w → P_Loop lid w) := by
  have hFuel : ∀ n,
      (∀ {r} (nid : Idx st.ntSig r) w, MatchesOpenNTN st Φ n nid w → P_NT nid w) ∧
      (∀ {acc} (lid : Idx st.loopSig acc) w, MatchesOpenLoopN st Φ n lid w → P_Loop lid w) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
    | succ n ih =>
      refine ⟨fun nid w h => ?_, fun lid w h => ?_⟩
      · rcases h with ⟨L, hO, hL⟩ | hD
        · exact hOracle nid L w hO hL
        · exact hNT nid w (matchesDef_mono ih.1 ih.2 hD)
      · rcases h with rfl | ⟨w1, w2, rfl, hS, hR⟩
        · exact hLoopNil lid
        · exact hLoopStep lid w1 w2 (matchesStep_mono ih.1 ih.2 hS) (ih.2 lid w2 hR)
  exact ⟨fun nid w ⟨n, hn⟩ => (hFuel n).1 nid w hn, fun lid w ⟨n, hn⟩ => (hFuel n).2 lid w hn⟩

theorem matchesOpen_NT_empty_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {r : Type} (nid : Idx st.ntSig r)
    (hEmpty : HList.lookup nid st.nts = OpenNTDef.empty)
    {L : TokLang Tok} (hPhi : Φ.get nid = some L) (w : List Tok) :
    MatchesOpen_NT st Φ nid w ↔ L w := by
  rw [matchesOpen_NT_iff, hEmpty]
  simp [OpenNTDef.MatchesDef, OpenNTDef.empty, hPhi]

-- ---------------------------------------------------------------------------
-- 4. `NTSeq` algebraic lemmas (`append`, `pureMap`, `rename`, singletons)
-- ---------------------------------------------------------------------------

theorem matchesSeqN_append {ntSig loopSig : List Type}
    (MNT : ∀ {r}, Idx ntSig r → TokLang Tok)
    (MLoop : ∀ {acc}, Idx loopSig acc → TokLang Tok)
    [Action arr] :
    {a b c : Type} → (s1 : NTSeq ntSig loopSig arr a b) → (s2 : NTSeq ntSig loopSig arr b c) →
    (w : List Tok) →
    MatchesSeqN MNT MLoop (s1.append s2) w ↔
    ∃ w1 w2, w = w1 ++ w2 ∧ MatchesSeqN MNT MLoop s1 w1 ∧ MatchesSeqN MNT MLoop s2 w2
  | _, _, _, .nil, s2, w => by
    simp only [NTSeq.append, MatchesSeqN]
    constructor
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨w1, w2, rfl, rfl, h⟩; exact h
  | _, _, _, .cons nid rest, s2, w => by
    simp only [NTSeq.append, MatchesSeqN]
    constructor
    · rintro ⟨w1, w2, rfl, hN, hR⟩
      rcases (matchesSeqN_append MNT MLoop rest s2 w2).mp hR with ⟨u1, u2, rfl, h1, h2⟩
      exact ⟨w1 ++ u1, u2, by simp [List.append_assoc], ⟨w1, u1, rfl, hN, h1⟩, h2⟩
    · rintro ⟨u, u2, rfl, ⟨w1, u1, rfl, hN, h1⟩, h2⟩
      exact ⟨w1, u1 ++ u2, by simp [List.append_assoc], hN,
        (matchesSeqN_append MNT MLoop rest s2 (u1 ++ u2)).mpr ⟨u1, u2, rfl, h1, h2⟩⟩
  | _, _, _, .loop lid rest, s2, w => by
    simp only [NTSeq.append, MatchesSeqN]
    constructor
    · rintro ⟨w1, w2, rfl, hL, hR⟩
      rcases (matchesSeqN_append MNT MLoop rest s2 w2).mp hR with ⟨u1, u2, rfl, h1, h2⟩
      exact ⟨w1 ++ u1, u2, by simp [List.append_assoc], ⟨w1, u1, rfl, hL, h1⟩, h2⟩
    · rintro ⟨u, u2, rfl, ⟨w1, u1, rfl, hL, h1⟩, h2⟩
      exact ⟨w1, u1 ++ u2, by simp [List.append_assoc], hL,
        (matchesSeqN_append MNT MLoop rest s2 (u1 ++ u2)).mpr ⟨u1, u2, rfl, h1, h2⟩⟩
  | _, _, _, .map _ .nil, .map _ rest, w => by
    simp only [NTSeq.append, MatchesSeqN]
    constructor
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨w1, w2, rfl, rfl, h⟩; exact h
  | _, _, _, .map _ .nil, .nil, w => by
    simp only [NTSeq.append, MatchesSeqN]
    constructor
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨w1, w2, rfl, rfl, h⟩; exact h
  | _, _, _, .map _ .nil, .cons _ _, w => by
    simp only [NTSeq.append, MatchesSeqN]
    constructor
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨w1, w2, rfl, rfl, h⟩; exact h
  | _, _, _, .map _ .nil, .loop _ _, w => by
    simp only [NTSeq.append, MatchesSeqN]
    constructor
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨w1, w2, rfl, rfl, h⟩; exact h
  | _, _, _, .map _ (.cons nid rest), s2, w => by
    simp only [NTSeq.append, MatchesSeqN]
    exact matchesSeqN_append MNT MLoop (.cons nid rest) s2 w
  | _, _, _, .map _ (.loop lid rest), s2, w => by
    simp only [NTSeq.append, MatchesSeqN]
    exact matchesSeqN_append MNT MLoop (.loop lid rest) s2 w
  | _, _, _, .map _ (.map f rest), s2, w => by
    simp only [NTSeq.append, MatchesSeqN]
    exact matchesSeqN_append MNT MLoop (.map f rest) s2 w

theorem matchesOpen_seq_append [Action arr]
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {a b c : Type} (s1 : NTSeq st.ntSig st.loopSig arr a b) (s2 : NTSeq st.ntSig st.loopSig arr b c)
    (w : List Tok) :
    MatchesOpen_Seq st Φ (s1.append s2) w ↔
    ∃ w1 w2, w = w1 ++ w2 ∧ MatchesOpen_Seq st Φ s1 w1 ∧ MatchesOpen_Seq st Φ s2 w2 :=
  matchesSeqN_append (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) s1 s2 w

theorem matchesSeqN_pureMap {ntSig loopSig : List Type}
    (MNT : ∀ {r}, Idx ntSig r → TokLang Tok)
    (MLoop : ∀ {acc}, Idx loopSig acc → TokLang Tok)
    [Action arr] :
    {a b : Type} → (s : NTSeq ntSig loopSig arr a b) →
    s.extractPureMap.isSome = true →
    ∀ w, MatchesSeqN MNT MLoop s w ↔ w = []
  | _, _, .nil, _, _ => Iff.rfl
  | _, _, .cons _ _, h, _ => by simp [NTSeq.extractPureMap] at h
  | _, _, .loop _ _, h, _ => by simp [NTSeq.extractPureMap] at h
  | _, _, .map _ rest, h, w => by
    simp only [NTSeq.extractPureMap] at h
    cases hr : rest.extractPureMap with
    | none => simp [hr] at h
    | some _ => exact matchesSeqN_pureMap MNT MLoop rest (by simp [hr]) w

theorem matchesOpen_seq_pureMap [Action arr]
    (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {a b : Type} (s : NTSeq st.ntSig st.loopSig arr a b)
    (h : s.extractPureMap.isSome = true) (w : List Tok) :
    MatchesOpen_Seq st Φ s w ↔ w = [] :=
  matchesSeqN_pureMap (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ) s h w

theorem extractPureMap_append_map [Action arr] {ntSig loopSig : List Type} :
    {a b c : Type} → (s : NTSeq ntSig loopSig arr a b) → (f : arr b c) →
    s.extractPureMap.isSome = true →
    (s.append (.map f .nil)).extractPureMap.isSome = true
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons _ _, _, h => by simp [NTSeq.extractPureMap] at h
  | _, _, _, .loop _ _, _, h => by simp [NTSeq.extractPureMap] at h
  | _, _, _, .map _ .nil, _, _ => rfl
  | _, _, _, .map _ (.cons _ _), _, h => by simp [NTSeq.extractPureMap] at h
  | _, _, _, .map _ (.loop _ _), _, h => by simp [NTSeq.extractPureMap] at h
  | _, _, _, .map a (.map g rest), f, h => by
    have h1 : (NTSeq.map g rest).extractPureMap.isSome = true := by
      change ((fun k => Action.actComp k a) <$> (NTSeq.map g rest).extractPureMap).isSome = true at h
      cases h' : (NTSeq.map g rest).extractPureMap with
      | none => rw [h'] at h; cases h
      | some _ => rfl
    have ih := extractPureMap_append_map (.map g rest) f h1
    simp only [NTSeq.append, NTSeq.extractPureMap]
    cases ha : ((NTSeq.map g rest).append (.map f .nil)).extractPureMap with
    | none => rw [ha] at ih; cases ih
    | some _ => rfl

theorem extractPureMap_rename [Action arr] {ntSig ntSig' loopSig loopSig' : List Type}
    (rNT : Ren ntSig ntSig') (rLoop : Ren loopSig loopSig') :
    {a b : Type} → (s : NTSeq ntSig loopSig arr a b) →
    (s.rename rNT rLoop).extractPureMap.isSome = s.extractPureMap.isSome
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl
  | _, _, .loop _ _ => rfl
  | _, _, .map _ rest => by
    have ih := extractPureMap_rename rNT rLoop rest
    simp only [NTSeq.rename, NTSeq.extractPureMap]
    cases h1 : (rest.rename rNT rLoop).extractPureMap <;> cases h2 : rest.extractPureMap <;>
      simp [h1, h2] at ih ⊢

theorem matchesSeqN_rename {ntSig1 ntSig2 loopSig1 loopSig2 : List Type}
    (rNT : Ren ntSig1 ntSig2) (rLoop : Ren loopSig1 loopSig2)
    (MNT : ∀ {r}, Idx ntSig2 r → TokLang Tok)
    (MLoop : ∀ {acc}, Idx loopSig2 acc → TokLang Tok) :
    {x y : Type} → (s : NTSeq ntSig1 loopSig1 arr x y) → (w : List Tok) →
    MatchesSeqN MNT MLoop (s.rename rNT rLoop) w ↔
    MatchesSeqN (fun i => MNT (rNT i)) (fun l => MLoop (rLoop l)) s w
  | _, _, .nil, _ => Iff.rfl
  | _, _, .cons nid rest, w => by
    simp only [NTSeq.rename, MatchesSeqN, matchesSeqN_rename rNT rLoop MNT MLoop rest]
  | _, _, .loop lid rest, w => by
    simp only [NTSeq.rename, MatchesSeqN, matchesSeqN_rename rNT rLoop MNT MLoop rest]
  | _, _, .map _ rest, w => matchesSeqN_rename rNT rLoop MNT MLoop rest w

theorem matchesDef_rename {ntSig1 ntSig2 loopSig1 loopSig2 : List Type}
    (rNT : Ren ntSig1 ntSig2) (rLoop : Ren loopSig1 loopSig2)
    (MNT : ∀ {r}, Idx ntSig2 r → TokLang Tok)
    (MLoop : ∀ {acc}, Idx loopSig2 acc → TokLang Tok)
    {r : Type} (d : OpenNTDef ntSig1 loopSig1 arr Tok Payload r) (w : List Tok) :
    (d.rename rNT rLoop).MatchesDef MNT MLoop w ↔
    d.MatchesDef (fun i => MNT (rNT i)) (fun l => MLoop (rLoop l)) w := by
  simp only [OpenNTDef.MatchesDef, OpenNTDef.rename, List.mem_map]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · constructor
    · rintro ⟨_, ⟨tp, hM, rfl⟩, w1, hw, hS⟩
      exact ⟨tp, hM, w1, hw, (matchesSeqN_rename rNT rLoop MNT MLoop tp.seq w1).mp hS⟩
    · rintro ⟨tp, hM, w1, hw, hS⟩
      exact ⟨tp.rename rNT rLoop, ⟨tp, hM, rfl⟩, w1, hw,
        (matchesSeqN_rename rNT rLoop MNT MLoop tp.seq w1).mpr hS⟩
  · constructor
    · rintro ⟨_, ⟨vp, hM, rfl⟩, w1, w2, hw, hV, hS⟩
      exact ⟨vp, hM, w1, w2, hw, hV, (matchesSeqN_rename rNT rLoop MNT MLoop vp.seq w2).mp hS⟩
    · rintro ⟨vp, hM, w1, w2, hw, hV, hS⟩
      exact ⟨vp.rename rNT rLoop, ⟨vp, hM, rfl⟩, w1, w2, hw, hV,
        (matchesSeqN_rename rNT rLoop MNT MLoop vp.seq w2).mpr hS⟩

theorem matchesStep_rename {ntSig1 ntSig2 loopSig1 loopSig2 : List Type}
    (rNT : Ren ntSig1 ntSig2) (rLoop : Ren loopSig1 loopSig2)
    (MNT : ∀ {r}, Idx ntSig2 r → TokLang Tok)
    (MLoop : ∀ {acc}, Idx loopSig2 acc → TokLang Tok)
    {acc : Type} (d : OpenLoopDef ntSig1 loopSig1 arr Tok Payload acc) (w : List Tok) :
    (d.rename rNT rLoop).MatchesStep MNT MLoop w ↔
    d.MatchesStep (fun i => MNT (rNT i)) (fun l => MLoop (rLoop l)) w := by
  dsimp only [OpenLoopDef.MatchesStep, OpenLoopDef.rename]
  simp only [List.mem_map]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨_, ⟨tp, hM, rfl⟩, w1, hw, hS⟩
      exact ⟨tp, hM, w1, hw, (matchesSeqN_rename rNT rLoop MNT MLoop tp.seq w1).mp hS⟩
    · rintro ⟨tp, hM, w1, hw, hS⟩
      exact ⟨tp.rename rNT rLoop, ⟨tp, hM, rfl⟩, w1, hw,
        (matchesSeqN_rename rNT rLoop MNT MLoop tp.seq w1).mpr hS⟩
  · constructor
    · rintro ⟨_, ⟨vp, hM, rfl⟩, w1, w2, hw, hV, hS⟩
      exact ⟨vp, hM, w1, w2, hw, hV, (matchesSeqN_rename rNT rLoop MNT MLoop vp.seq w2).mp hS⟩
    · rintro ⟨vp, hM, w1, w2, hw, hV, hS⟩
      exact ⟨vp.rename rNT rLoop, ⟨vp, hM, rfl⟩, w1, w2, hw, hV,
        (matchesSeqN_rename rNT rLoop MNT MLoop vp.seq w2).mpr hS⟩

@[simp] theorem matchesOpen_seq_nil (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x : Type} (w : List Tok) :
    MatchesOpen_Seq st Φ (.nil : NTSeq st.ntSig st.loopSig arr x x) w ↔ w = [] := Iff.rfl

theorem matchesOpen_seq_map_nil (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x y : Type} (f : arr x y) (w : List Tok) :
    MatchesOpen_Seq st Φ (.map f .nil) w ↔ w = [] := Iff.rfl

theorem matchesOpen_seq_cons_nil (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x y : Type} (nid : Idx st.ntSig x) (w : List Tok) :
    MatchesOpen_Seq st Φ (.cons nid (.nil : NTSeq st.ntSig st.loopSig arr (y × x) (y × x))) w ↔
    MatchesOpen_NT st Φ nid w := by
  simp [MatchesOpen_Seq, MatchesSeqN]

theorem matchesOpen_seq_loop_nil (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x : Type} (lid : Idx st.loopSig x) (w : List Tok) :
    MatchesOpen_Seq st Φ (.loop lid .nil) w ↔ MatchesOpen_Loop st Φ lid w := by
  simp [MatchesOpen_Seq, MatchesSeqN]

theorem matchesOpen_seq_map_loop_nil (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {x y : Type} (f : arr x y) (lid : Idx st.loopSig y) (w : List Tok) :
    MatchesOpen_Seq st Φ (.map f (.loop lid .nil)) w ↔ MatchesOpen_Loop st Φ lid w := by
  simp [MatchesOpen_Seq, MatchesSeqN]

-- ---------------------------------------------------------------------------
-- 5. Unified State Simulation (`matchesOpen_sim`), `freshNT`, and `freshLoop`
-- ---------------------------------------------------------------------------

/--
General forward simulation between two open states along renamings `(rNT, rLoop)`.
Subsumes oracle monotonicity, `freshNT` forward, and `freshLoop` forward.
-/
theorem matchesOpen_sim
    {st1 st2 : OpenState arr Tok Payload}
    {Φ1 : Oracle Tok st1.ntSig} {Φ2 : Oracle Tok st2.ntSig}
    (rNT : Ren st1.ntSig st2.ntSig) (rLoop : Ren st1.loopSig st2.loopSig)
    (hOracle : ∀ {r} (nid : Idx st1.ntSig r) L w,
      Φ1.get nid = some L → L w → MatchesOpen_NT st2 Φ2 (rNT nid) w)
    (hNT : ∀ {r} (nid : Idx st1.ntSig r),
      HList.lookup (rNT nid) st2.nts = (HList.lookup nid st1.nts).rename rNT rLoop)
    (hLoop : ∀ {acc} (lid : Idx st1.loopSig acc),
      HList.lookup (rLoop lid) st2.loops = (HList.lookup lid st1.loops).rename rNT rLoop) :
    (∀ {r} (nid : Idx st1.ntSig r) w, MatchesOpen_NT st1 Φ1 nid w → MatchesOpen_NT st2 Φ2 (rNT nid) w) ∧
    (∀ {acc} (lid : Idx st1.loopSig acc) w, MatchesOpen_Loop st1 Φ1 lid w → MatchesOpen_Loop st2 Φ2 (rLoop lid) w) := by
  apply matchesOpen_ind st1 Φ1
    (fun i => MatchesOpen_NT st2 Φ2 (rNT i))
    (fun l => MatchesOpen_Loop st2 Φ2 (rLoop l))
  · exact hOracle
  · intro r nid w hD
    rw [matchesOpen_NT_iff, hNT nid, matchesDef_rename]
    exact .inr hD
  · intro acc lid
    rw [matchesOpen_Loop_iff]
    exact .inl rfl
  · intro acc lid w1 w2 hS hR
    rw [matchesOpen_Loop_iff]
    refine .inr ⟨w1, w2, rfl, ?_, hR⟩
    rw [hLoop lid, matchesStep_rename]
    exact hS

theorem matchesOpen_oracle_mono
    (st : OpenState arr Tok Payload) {Φ1 Φ2 : Oracle Tok st.ntSig}
    (hSub : ∀ {r} (nid : Idx st.ntSig r) L w, Φ1.get nid = some L → L w →
      ∃ L', Φ2.get nid = some L' ∧ L' w) :
    (∀ {r} (nid : Idx st.ntSig r) w, MatchesOpen_NT st Φ1 nid w → MatchesOpen_NT st Φ2 nid w) ∧
    (∀ {acc} (lid : Idx st.loopSig acc) w, MatchesOpen_Loop st Φ1 lid w → MatchesOpen_Loop st Φ2 lid w) := by
  apply matchesOpen_ind st Φ1 (MatchesOpen_NT st Φ2) (MatchesOpen_Loop st Φ2)
  · intro r nid L w hO hL
    rw [matchesOpen_NT_iff]
    exact .inl (hSub nid L w hO hL)
  · intro r nid w hD
    rw [matchesOpen_NT_iff]
    exact .inr hD
  · intro acc lid
    rw [matchesOpen_Loop_iff]
    exact .inl rfl
  · intro acc lid w1 w2 hS hR
    rw [matchesOpen_Loop_iff]
    exact .inr ⟨w1, w2, rfl, hS, hR⟩

/-- Adding a fresh NT preserves all existing NT languages (regardless of `Φ'.get .here`). -/
theorem freshNT_NT_iff_any (st : OpenState arr Tok Payload)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (Φ' : Oracle Tok (α :: st.ntSig)) {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st Φ' (.there nid) w ↔
    MatchesOpen_NT st (Φ'.pullback Ren.weaken) nid w := by
  simp only [DGNFNorm.freshNT]
  constructor
  · intro h
    have hBack := matchesOpen_ind
      ({ ntSig := α :: st.ntSig, loopSig := st.loopSig
         nts := .cons (defNT.rename Ren.weaken Ren.id) (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)
         loops := HList.map (OpenLoopDef.rename Ren.weaken Ren.id) st.loops } : OpenState arr Tok Payload)
      Φ'
      (fun {r'} (i : Idx (α :: st.ntSig) r') w' =>
        match i with
        | .here => True
        | .there i' => MatchesOpen_NT st (Φ'.pullback Ren.weaken) i' w')
      (fun {acc} (l : Idx st.loopSig acc) w' =>
        MatchesOpen_Loop st (Φ'.pullback Ren.weaken) l w')
      (by
        intro r' i L w' hO hL
        cases i with
        | here => trivial
        | there i' => exact (matchesOpen_NT_iff _ _ _ _).mpr (.inl ⟨L, hO, hL⟩))
      (by
        intro r' i w' hD
        cases i with
        | here => trivial
        | there i' =>
          simp only [lookup_there, lookup_hlist_map] at hD
          rw [matchesDef_rename] at hD
          exact (matchesOpen_NT_iff _ _ _ _).mpr (.inr hD))
      (by intro acc lid; rw [matchesOpen_Loop_iff]; exact .inl rfl)
      (by
        intro acc lid w1 w2 hS hR
        dsimp only at hS
        rw [lookup_hlist_map, matchesStep_rename] at hS
        rw [matchesOpen_Loop_iff]
        exact .inr ⟨w1, w2, rfl, hS, hR⟩)
    exact hBack.1 (.there nid) w h
  · intro h
    have hFwd := matchesOpen_sim (st1 := st)
      (st2 := ({ ntSig := α :: st.ntSig, loopSig := st.loopSig
                 nts := .cons (defNT.rename Ren.weaken Ren.id) (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)
                 loops := HList.map (OpenLoopDef.rename Ren.weaken Ren.id) st.loops } : OpenState arr Tok Payload))
      (Φ1 := Φ'.pullback Ren.weaken) (Φ2 := Φ') Ren.weaken Ren.id
      (fun i L w' hO hL => (matchesOpen_NT_iff _ _ _ _).mpr (.inl ⟨L, hO, hL⟩))
      (fun i => lookup_hlist_map _ i st.nts)
      (fun l => lookup_hlist_map _ l st.loops)
    exact hFwd.1 nid w h

theorem freshNT_Loop_iff_any (st : OpenState arr Tok Payload)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (Φ' : Oracle Tok (α :: st.ntSig)) {acc : Type} (lid : Idx st.loopSig acc) (w : List Tok) :
    MatchesOpen_Loop (DGNFNorm.freshNT st defNT).st Φ' lid w ↔
    MatchesOpen_Loop st (Φ'.pullback Ren.weaken) lid w := by
  simp only [DGNFNorm.freshNT]
  constructor
  · intro h
    have hBack := matchesOpen_ind
      ({ ntSig := α :: st.ntSig, loopSig := st.loopSig
         nts := .cons (defNT.rename Ren.weaken Ren.id) (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)
         loops := HList.map (OpenLoopDef.rename Ren.weaken Ren.id) st.loops } : OpenState arr Tok Payload)
      Φ'
      (fun {r'} (i : Idx (α :: st.ntSig) r') w' =>
        match i with | .here => True | .there i' => MatchesOpen_NT st (Φ'.pullback Ren.weaken) i' w')
      (fun {acc'} (l : Idx st.loopSig acc') w' => MatchesOpen_Loop st (Φ'.pullback Ren.weaken) l w')
      (fun i L w' hO hL => by cases i with | here => trivial | there i' => exact (matchesOpen_NT_iff _ _ _ _).mpr (.inl ⟨L, hO, hL⟩))
      (fun i w' hD => by
        cases i with
        | here => trivial
        | there i' =>
          simp only [lookup_there, lookup_hlist_map] at hD
          rw [matchesDef_rename] at hD
          exact (matchesOpen_NT_iff _ _ _ _).mpr (.inr hD))
      (fun l => (matchesOpen_Loop_iff _ _ _ _).mpr (.inl rfl))
      (fun l w1 w2 hS hR => by
        dsimp only at hS
        rw [lookup_hlist_map, matchesStep_rename] at hS
        exact (matchesOpen_Loop_iff _ _ _ _).mpr (.inr ⟨w1, w2, rfl, hS, hR⟩))
    exact hBack.2 lid w h
  · intro h
    have hFwd := matchesOpen_sim (st1 := st)
      (st2 := ({ ntSig := α :: st.ntSig, loopSig := st.loopSig
                 nts := .cons (defNT.rename Ren.weaken Ren.id) (HList.map (OpenNTDef.rename Ren.weaken Ren.id) st.nts)
                 loops := HList.map (OpenLoopDef.rename Ren.weaken Ren.id) st.loops } : OpenState arr Tok Payload))
      (Φ1 := Φ'.pullback Ren.weaken) (Φ2 := Φ') Ren.weaken Ren.id
      (fun i L w' hO hL => (matchesOpen_NT_iff _ _ _ _).mpr (.inl ⟨L, hO, hL⟩))
      (fun i => lookup_hlist_map _ i st.nts)
      (fun l => lookup_hlist_map _ l st.loops)
    exact hFwd.2 lid w h

/-- Exact characterization of the newly allocated NT `.here` when `Φ'.get .here = none`. -/
theorem freshNT_here_iff (st : OpenState arr Tok Payload)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (Φ' : Oracle Tok (α :: st.ntSig)) (hHere : Φ'.get .here = none) (w : List Tok) :
    MatchesOpen_NT (DGNFNorm.freshNT st defNT).st Φ' .here w ↔
    defNT.MatchesDef (MatchesOpen_NT st (Φ'.pullback Ren.weaken))
                     (MatchesOpen_Loop st (Φ'.pullback Ren.weaken)) w := by
  simp only [DGNFNorm.freshNT]
  rw [matchesOpen_NT_iff]
  have hNoO : ¬ (∃ L, Φ'.get .here = some L ∧ L w) := by
    rintro ⟨L, hO, _⟩; rw [hHere] at hO; cases hO
  simp only [hNoO, false_or, lookup_here]
  rw [matchesDef_rename]
  constructor
  · exact matchesDef_mono
      (fun i w' h => (freshNT_NT_iff_any st defNT Φ' i w').mp h)
      (fun l w' h => (freshNT_Loop_iff_any st defNT Φ' l w').mp h)
  · exact matchesDef_mono
      (fun i w' h => (freshNT_NT_iff_any st defNT Φ' i w').mpr h)
      (fun l w' h => (freshNT_Loop_iff_any st defNT Φ' l w').mpr h)

/-- Open state produced by prepending a fresh loop definition `defLoop`. -/
abbrev freshLoopState (st : OpenState arr Tok Payload)
    {acc : Type} (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc) :
    OpenState arr Tok Payload :=
  { ntSig := st.ntSig
    loopSig := acc :: st.loopSig
    nts := HList.map (OpenNTDef.rename Ren.id Ren.weaken) st.nts
    loops := .cons (defLoop.rename Ren.id Ren.weaken)
                   (HList.map (OpenLoopDef.rename Ren.id Ren.weaken) st.loops) }

theorem freshLoop_NT_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    {r : Type} (nid : Idx st.ntSig r) (w : List Tok) :
    MatchesOpen_NT (freshLoopState st defLoop) Φ nid w ↔ MatchesOpen_NT st Φ nid w := by
  constructor
  · intro h
    have hBack := matchesOpen_ind (freshLoopState st defLoop) Φ
      (fun i w' => MatchesOpen_NT st Φ i w')
      (fun {acc'} (l : Idx (acc :: st.loopSig) acc') w' =>
        match l with | .here => True | .there l' => MatchesOpen_Loop st Φ l' w')
      (fun i L w' hO hL => (matchesOpen_NT_iff _ _ _ _).mpr (.inl ⟨L, hO, hL⟩))
      (fun i w' hD => by
        dsimp only [freshLoopState] at hD
        rw [lookup_hlist_map, matchesDef_rename] at hD
        exact (matchesOpen_NT_iff _ _ _ _).mpr (.inr hD))
      (fun l => by cases l with | here => trivial | there l' => exact (matchesOpen_Loop_iff _ _ _ _).mpr (.inl rfl))
      (fun l w1 w2 hS hR => by
        cases l with
        | here => trivial
        | there l' =>
          simp only [freshLoopState, lookup_there, lookup_hlist_map] at hS
          rw [matchesStep_rename] at hS
          exact (matchesOpen_Loop_iff _ _ _ _).mpr (.inr ⟨w1, w2, rfl, hS, hR⟩))
    exact hBack.1 nid w h
  · intro h
    have hFwd := matchesOpen_sim (st1 := st) (st2 := freshLoopState st defLoop)
      (Φ1 := Φ) (Φ2 := Φ) Ren.id Ren.weaken
      (fun i L w' hO hL => (matchesOpen_NT_iff _ _ _ _).mpr (.inl ⟨L, hO, hL⟩))
      (fun i => lookup_hlist_map _ i st.nts)
      (fun l => lookup_hlist_map _ l st.loops)
    exact hFwd.1 nid w h

theorem freshLoop_Loop_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    {acc' : Type} (lid : Idx st.loopSig acc') (w : List Tok) :
    MatchesOpen_Loop (freshLoopState st defLoop) Φ (.there lid) w ↔ MatchesOpen_Loop st Φ lid w := by
  constructor
  · intro h
    have hBack := matchesOpen_ind (freshLoopState st defLoop) Φ
      (fun i w' => MatchesOpen_NT st Φ i w')
      (fun {acc''} (l : Idx (acc :: st.loopSig) acc'') w' =>
        match l with | .here => True | .there l' => MatchesOpen_Loop st Φ l' w')
      (fun i L w' hO hL => (matchesOpen_NT_iff _ _ _ _).mpr (.inl ⟨L, hO, hL⟩))
      (fun i w' hD => by
        dsimp only [freshLoopState] at hD
        rw [lookup_hlist_map, matchesDef_rename] at hD
        exact (matchesOpen_NT_iff _ _ _ _).mpr (.inr hD))
      (fun l => by cases l with | here => trivial | there l' => exact (matchesOpen_Loop_iff _ _ _ _).mpr (.inl rfl))
      (fun l w1 w2 hS hR => by
        cases l with
        | here => trivial
        | there l' =>
          simp only [freshLoopState, lookup_there, lookup_hlist_map] at hS
          rw [matchesStep_rename] at hS
          exact (matchesOpen_Loop_iff _ _ _ _).mpr (.inr ⟨w1, w2, rfl, hS, hR⟩))
    exact hBack.2 (.there lid) w h
  · intro h
    have hFwd := matchesOpen_sim (st1 := st) (st2 := freshLoopState st defLoop)
      (Φ1 := Φ) (Φ2 := Φ) Ren.id Ren.weaken
      (fun i L w' hO hL => (matchesOpen_NT_iff _ _ _ _).mpr (.inl ⟨L, hO, hL⟩))
      (fun i => lookup_hlist_map _ i st.nts)
      (fun l => lookup_hlist_map _ l st.loops)
    exact hFwd.2 lid w h

theorem starLang_iff_nil_or_cons {L : TokLang Tok} {w : List Tok} :
    StarLang L w ↔ w = [] ∨ ∃ w1 w2, w = w1 ++ w2 ∧ L w1 ∧ StarLang L w2 := by
  constructor
  · rintro ⟨ws, hEq, hAll⟩
    cases ws with
    | nil => exact .inl hEq
    | cons x xs =>
      exact .inr ⟨x, xs.flatten, hEq, hAll x (List.Mem.head _),
        ⟨xs, rfl, fun y hy => hAll y (List.Mem.tail _ hy)⟩⟩
  · rintro (rfl | ⟨w1, w2, hEq, h1, ⟨ws, hEq2, hAll⟩⟩)
    · exact ⟨[], rfl, fun _ h => by cases h⟩
    · refine ⟨w1 :: ws, by rw [hEq, hEq2]; rfl, fun y hy => ?_⟩
      cases hy with
      | head => exact h1
      | tail _ hIn => exact hAll y hIn

/-- Exact characterization of the newly allocated loop `.here`: Kleene star of its step language. -/
theorem freshLoop_here_iff (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {acc : Type} (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc) (w : List Tok) :
    MatchesOpen_Loop (freshLoopState st defLoop) Φ .here w ↔
    StarLang (defLoop.MatchesStep (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ)) w := by
  let Lstep := defLoop.MatchesStep (MatchesOpen_NT st Φ) (MatchesOpen_Loop st Φ)
  constructor
  · intro h
    have hBack := matchesOpen_ind (freshLoopState st defLoop) Φ
      (fun i w' => MatchesOpen_NT st Φ i w')
      (fun {acc'} (l : Idx (acc :: st.loopSig) acc') w' =>
        match l with
        | .here => StarLang Lstep w'
        | .there l' => MatchesOpen_Loop st Φ l' w')
      (fun i L w' hO hL => (matchesOpen_NT_iff _ _ _ _).mpr (.inl ⟨L, hO, hL⟩))
      (fun i w' hD => by
        dsimp only [freshLoopState] at hD
        rw [lookup_hlist_map, matchesDef_rename] at hD
        exact (matchesOpen_NT_iff _ _ _ _).mpr (.inr hD))
      (fun l => by
        cases l with
        | here => exact starLang_iff_nil_or_cons.mpr (.inl rfl)
        | there l' => exact (matchesOpen_Loop_iff _ _ _ _).mpr (.inl rfl))
      (fun l w1 w2 hS hR => by
        cases l with
        | here =>
          simp only [freshLoopState, lookup_here] at hS
          rw [matchesStep_rename] at hS
          exact starLang_iff_nil_or_cons.mpr (.inr ⟨w1, w2, rfl, hS, hR⟩)
        | there l' =>
          simp only [freshLoopState, lookup_there, lookup_hlist_map] at hS
          rw [matchesStep_rename] at hS
          exact (matchesOpen_Loop_iff _ _ _ _).mpr (.inr ⟨w1, w2, rfl, hS, hR⟩))
    exact hBack.2 .here w h
  · rintro ⟨ws, rfl, hAll⟩
    induction ws with
    | nil => exact (matchesOpen_Loop_iff _ _ _ _).mpr (.inl rfl)
    | cons x xs ih =>
      rw [matchesOpen_Loop_iff]
      refine .inr ⟨x, xs.flatten, rfl, ?_, ih (fun y hy => hAll y (List.Mem.tail _ hy))⟩
      simp only [freshLoopState, lookup_here]
      rw [matchesStep_rename]
      exact matchesStep_mono
        (fun i w' h => (freshLoop_NT_iff st Φ defLoop i w').mpr h)
        (fun l w' h => (freshLoop_Loop_iff st Φ defLoop l w').mpr h)
        (hAll x (List.Mem.head _))

-- ---------------------------------------------------------------------------
-- 6. Syntactic & semantic normalization invariants
-- ---------------------------------------------------------------------------

/-- Sound over-approximation of when NT `nid` can be nullable, plus pure-map guard on nullable vars. -/
def NTNullBound [Action arr] (st : OpenState arr Tok Payload) (isNull : NTPred st.ntSig)
    {r : Type} (nid : Idx st.ntSig r) (b : Bool) : Prop :=
  ((HList.lookup nid st.nts).eps.isSome = true → b = true) ∧
  (∀ vp ∈ (HList.lookup nid st.nts).vars, isNull.get vp.varId = true →
    b = true ∧ vp.seq.extractPureMap.isSome = true)

theorem ntNullBound_mono_pred [Action arr] {st : OpenState arr Tok Payload} {nl1 nl2 : NTPred st.ntSig}
    (hImp : ∀ {r} (nid : Idx st.ntSig r), nl1.get nid = true → nl2.get nid = true)
    {r : Type} {nid : Idx st.ntSig r} {b : Bool}
    (hB : NTNullBound st nl2 nid b) : NTNullBound st nl1 nid b :=
  ⟨hB.1, fun vp hM h1 => hB.2 vp hM (hImp vp.varId h1)⟩

theorem ntNullBound_mono_bool [Action arr] {st : OpenState arr Tok Payload} {nl : NTPred st.ntSig}
    {r : Type} {nid : Idx st.ntSig r} {b1 b2 : Bool}
    (hImp : b1 = true → b2 = true) (hB : NTNullBound st nl nid b1) :
    NTNullBound st nl nid b2 :=
  ⟨fun hE => hImp (hB.1 hE), fun vp hM hN => ⟨hImp (hB.2 vp hM hN).1, (hB.2 vp hM hN).2⟩⟩

/-- Syntactic invariants maintained on every `OpenState` during `DGNFNorm.norm`. -/
structure StateInv [Action arr] (st : OpenState arr Tok Payload)
    (activePh isNull : NTPred st.ntSig) : Prop where
  phEmpty : ∀ {r} (nid : Idx st.ntSig r),
    activePh.get nid = true → HList.lookup nid st.nts = OpenNTDef.empty
  nullImpliesPh : ∀ {r} (nid : Idx st.ntSig r),
    isNull.get nid = true → activePh.get nid = true
  ntPureNull : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
    vp ∈ (HList.lookup nid st.nts).vars → isNull.get vp.varId = true →
    vp.seq.extractPureMap.isSome = true
  loopNoNull : ∀ {acc} (lid : Idx st.loopSig acc)
    (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
    vp ∈ (HList.lookup lid st.loops).vars → isNull.get vp.varId = false
  ntVarsArePh : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
    vp ∈ (HList.lookup nid st.nts).vars → activePh.get vp.varId = true
  loopVarsArePh : ∀ {acc} (lid : Idx st.loopSig acc)
    (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
    vp ∈ (HList.lookup lid st.loops).vars → activePh.get vp.varId = true

/-- An oracle is valid w.r.t. `activePh` if it only assigns languages to active placeholders. -/
def OracleValid {ntSig : List Type} (activePh : NTPred ntSig) (Φ : Oracle Tok ntSig) : Prop :=
  ∀ {r} (nid : Idx ntSig r), activePh.get nid = false → Φ.get nid = none

/-- Syntactic invariant linking `Γ : CtxTp` to `env : NormEnv`. -/
def EnvSynInv [Action arr] (st : OpenState arr Tok Payload) (activePh isNull : NTPred st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx) : Prop :=
  ∀ {α : Type} (i : Idx ctx α),
    match HList.lookup i env with
    | .envFix alpha =>
        activePh.get alpha = true ∧
        isNull.get alpha = (CtxTp.lookup i Γ).nullable ∧
        (CtxTp.lookup i Γ).guarded = false
    | .envLet nid =>
        activePh.get nid = false ∧
        NTNullBound st isNull nid (CtxTp.lookup i Γ).nullable ∧
        ((CtxTp.lookup i Γ).guarded = true → (HList.lookup nid st.nts).vars = [])

/-- Semantic invariant linking `ρ : LangEnv` to `env : NormEnv` under oracle `Φ`. -/
def EnvSemInv (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
    {ctx : List Type} (ρ : LangEnv Tok ctx) (env : NormEnv st.ntSig ctx) : Prop :=
  ∀ {α : Type} (i : Idx ctx α),
    match HList.lookup i env with
    | .envFix alpha => Φ.get alpha = some (HList.lookup i ρ)
    | .envLet nid => ∀ w, MatchesOpen_NT st Φ nid w ↔ HList.lookup i ρ w

theorem freshNT_ntNullBound_pres [Action arr]
    (st : OpenState arr Tok Payload) (nl : NTPred st.ntSig)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α) (v : Bool)
    {r : Type} (nid : Idx st.ntSig r) (b : Bool)
    (hB : NTNullBound st nl nid b) :
    NTNullBound (DGNFNorm.freshNT st defNT).st (nl.weaken v) (.there nid) b := by
  simp only [NTNullBound, DGNFNorm.freshNT, lookup_there, lookup_hlist_map, OpenNTDef.rename]
  refine ⟨fun hE => hB.1 hE, fun vp hM hN => ?_⟩
  rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
  simp only [VarProd.rename, extractPureMap_rename]
  exact hB.2 vp0 hM0 hN

theorem freshNT_ntVarsEmpty_pres
    (st : OpenState arr Tok Payload)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    {r : Type} (nid : Idx st.ntSig r)
    (hE : (HList.lookup nid st.nts).vars = []) :
    (HList.lookup (.there nid) (DGNFNorm.freshNT st defNT).st.nts).vars = [] := by
  simp only [DGNFNorm.freshNT, lookup_there, lookup_hlist_map, OpenNTDef.rename, hE, List.map_nil]

theorem freshNT_stateInv [Action arr]
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    (hSt : StateInv st ph nl)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α)
    (vPh vNl : Bool)
    (hHereEmpty : vPh = true → defNT = OpenNTDef.empty)
    (hHereNullImp : vNl = true → vPh = true)
    (hHerePure : ∀ vp ∈ defNT.vars, nl.get vp.varId = true → vp.seq.extractPureMap.isSome = true)
    (hHereVarsPh : ∀ vp ∈ defNT.vars, ph.get vp.varId = true) :
    StateInv (DGNFNorm.freshNT st defNT).st (ph.weaken vPh) (nl.weaken vNl) := by
  simp only [DGNFNorm.freshNT]
  refine { phEmpty := ?_, nullImpliesPh := ?_, ntPureNull := ?_, loopNoNull := ?_,
           ntVarsArePh := ?_, loopVarsArePh := ?_ }
  · intro r nid hP
    cases nid with
    | here =>
      have hE := hHereEmpty hP
      simp only [lookup_here]; rw [hE]; rfl
    | there nid' =>
      simp only [lookup_there, lookup_hlist_map, hSt.phEmpty nid' hP]; rfl
  · intro r nid hN
    cases nid with
    | here => exact hHereNullImp hN
    | there nid' => exact hSt.nullImpliesPh nid' hN
  · intro r nid vp hM hN
    cases nid with
    | here =>
      simp only [lookup_here, OpenNTDef.rename] at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      simp only [VarProd.rename, extractPureMap_rename]
      exact hHerePure vp0 hM0 hN
    | there nid' =>
      simp only [lookup_there, lookup_hlist_map, OpenNTDef.rename] at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      simp only [VarProd.rename, extractPureMap_rename]
      exact hSt.ntPureNull nid' vp0 hM0 hN
  · intro acc lid vp hM
    have hGo : ∀ (d : OpenLoopDef (α :: st.ntSig) st.loopSig arr Tok Payload acc)
        (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
        d = d0.rename Ren.weaken Ren.id →
        (∀ vp0 ∈ d0.vars, nl.get vp0.varId = false) →
        ∀ vp' : VarProd (α :: st.ntSig) st.loopSig arr d.elem,
          vp' ∈ d.vars → (nl.weaken vNl).get vp'.varId = false := by
      intro d d0 hd h0 vp' hM'
      subst hd
      rcases List.mem_map.mp hM' with ⟨vp0, hM0, rfl⟩
      exact h0 vp0 hM0
    exact hGo _ (HList.lookup lid st.loops) (lookup_hlist_map _ lid st.loops) (hSt.loopNoNull lid) vp hM
  · intro r nid vp hM
    cases nid with
    | here =>
      simp only [lookup_here, OpenNTDef.rename] at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact hHereVarsPh vp0 hM0
    | there nid' =>
      simp only [lookup_there, lookup_hlist_map, OpenNTDef.rename] at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact hSt.ntVarsArePh nid' vp0 hM0
  · intro acc lid vp hM
    have hGo : ∀ (d : OpenLoopDef (α :: st.ntSig) st.loopSig arr Tok Payload acc)
        (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
        d = d0.rename Ren.weaken Ren.id →
        (∀ vp0 ∈ d0.vars, ph.get vp0.varId = true) →
        ∀ vp' : VarProd (α :: st.ntSig) st.loopSig arr d.elem,
          vp' ∈ d.vars → (ph.weaken vPh).get vp'.varId = true := by
      intro d d0 hd h0 vp' hM'
      subst hd
      rcases List.mem_map.mp hM' with ⟨vp0, hM0, rfl⟩
      exact h0 vp0 hM0
    exact hGo _ (HList.lookup lid st.loops) (lookup_hlist_map _ lid st.loops) (hSt.loopVarsArePh lid) vp hM

theorem freshLoop_ntVarsEmpty_pres
    (st : OpenState arr Tok Payload)
    {acc : Type} (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    {r : Type} (nid : Idx st.ntSig r)
    (hE : (HList.lookup nid st.nts).vars = []) :
    (HList.lookup nid (freshLoopState st defLoop).nts).vars = [] := by
  simp only [freshLoopState, lookup_hlist_map, OpenNTDef.rename, hE, List.map_nil]

theorem freshLoop_ntNullBound_pres [Action arr]
    (st : OpenState arr Tok Payload) (nl : NTPred st.ntSig)
    {acc : Type} (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    {r : Type} (nid : Idx st.ntSig r) (b : Bool)
    (hB : NTNullBound st nl nid b) :
    NTNullBound (freshLoopState st defLoop) nl nid b := by
  simp only [NTNullBound, freshLoopState, lookup_hlist_map, OpenNTDef.rename]
  refine ⟨fun hE => hB.1 hE, fun vp hM hN => ?_⟩
  rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
  simp only [VarProd.rename, extractPureMap_rename]
  exact hB.2 vp0 hM0 hN

theorem freshLoop_stateInv [Action arr]
    (st : OpenState arr Tok Payload) (ph nl : NTPred st.ntSig)
    (hSt : StateInv st ph nl)
    {acc : Type} (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc)
    (hDefLoopNoNull : ∀ vp ∈ defLoop.vars, nl.get vp.varId = false)
    (hDefLoopVarsPh : ∀ vp ∈ defLoop.vars, ph.get vp.varId = true) :
    StateInv (freshLoopState st defLoop) ph nl := by
  refine { phEmpty := ?_, nullImpliesPh := hSt.nullImpliesPh, ntPureNull := ?_, loopNoNull := ?_,
           ntVarsArePh := ?_, loopVarsArePh := ?_ }
  · intro r nid hP
    simp only [freshLoopState, lookup_hlist_map, hSt.phEmpty nid hP]; rfl
  · intro r nid vp hM hN
    simp only [freshLoopState, lookup_hlist_map, OpenNTDef.rename] at hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    simp only [VarProd.rename, extractPureMap_rename]
    exact hSt.ntPureNull nid vp0 hM0 hN
  · intro acc' lid vp hM
    cases lid with
    | here =>
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact hDefLoopNoNull vp0 hM0
    | there lid' =>
      have hGo : ∀ (d : OpenLoopDef st.ntSig (acc :: st.loopSig) arr Tok Payload acc')
          (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc'),
          d = d0.rename Ren.id Ren.weaken →
          (∀ vp0 ∈ d0.vars, nl.get vp0.varId = false) →
          ∀ vp' : VarProd st.ntSig (acc :: st.loopSig) arr d.elem,
            vp' ∈ d.vars → nl.get vp'.varId = false := by
        intro d d0 hd h0 vp' hM'
        subst hd
        rcases List.mem_map.mp hM' with ⟨vp0, hM0, rfl⟩
        exact h0 vp0 hM0
      exact hGo _ (HList.lookup lid' st.loops) (lookup_hlist_map _ lid' st.loops) (hSt.loopNoNull lid') vp hM
  · intro r nid vp hM
    simp only [freshLoopState, lookup_hlist_map, OpenNTDef.rename] at hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    exact hSt.ntVarsArePh nid vp0 hM0
  · intro acc' lid vp hM
    cases lid with
    | here =>
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact hDefLoopVarsPh vp0 hM0
    | there lid' =>
      have hGo : ∀ (d : OpenLoopDef st.ntSig (acc :: st.loopSig) arr Tok Payload acc')
          (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc'),
          d = d0.rename Ren.id Ren.weaken →
          (∀ vp0 ∈ d0.vars, ph.get vp0.varId = true) →
          ∀ vp' : VarProd st.ntSig (acc :: st.loopSig) arr d.elem,
            vp' ∈ d.vars → ph.get vp'.varId = true := by
        intro d d0 hd h0 vp' hM'
        subst hd
        rcases List.mem_map.mp hM' with ⟨vp0, hM0, rfl⟩
        exact h0 vp0 hM0
      exact hGo _ (HList.lookup lid' st.loops) (lookup_hlist_map _ lid' st.loops) (hSt.loopVarsArePh lid') vp hM

end OpenSemantics
end Lasp
