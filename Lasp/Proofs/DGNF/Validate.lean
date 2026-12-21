import Lasp.Proofs.DGNF.RecFix
import Lasp.Proofs.DGNF.Elim
import Lasp.Proofs.DGNF.NormPost

/-!
# Lasp.Proofs.DGNF.Validate

Machine-checked formalization of `flap` **Theorem 3.7** (PLDI 2023) and **Lemma 3.4 / Theorem 3.3**
extended to **full unrestricted LL(1)** (including nullable-left sequencing `seq g1 g2`):
normalizing any closed, well-typed `CheckedGrammar` produces a valid, placeholder-free
Deterministic Greibach Normal Form (DGNF) grammar satisfying:
1. **No leftover placeholders (`norm_no_leftover_vars`)**: every nonterminal and loop has
   `vars = []` after `DGNFNorm.norm`, justifying the totality of `DGNFNorm.normalize`.
2. **Determinism (`normalize_dgnf_nodup`)**: every nonterminal and loop has pairwise
   distinct leading terminal tokens (`(d.terms.map (·.tok)).Nodup`).
3. **Guarded ε-productions (`normalize_dgnf_guarded_eps`)**: in every production
   sequence, whenever a nullable nonterminal or loop appears, its `FIRST` set is
   disjoint from the `FIRST` set of the continuation sequence.
4. **Validator soundness (`normalize_validate_nil`)**:
   `DGNF.validate (DGNFNorm.normalize cg) = []`.
-/

namespace Lasp

section ValidateSection
variable {arr : Type → Type → Type} {Tok : Type} [DecidableEq Tok] {Payload : Tok → Type}

-- ---------------------------------------------------------------------------
-- 1. Context Helper (`TpLe`, `TpEquiv`, monotonicity live in `Lasp.Proofs.Types`)
-- ---------------------------------------------------------------------------

theorem tpEquiv_unmarkGuarded_lookup :
    {recs : List Type} → {tps tps' : CtxTp Tok recs} →
    ctxTpEq tps tps' = true →
    {α : Type} → (i : Idx recs α) →
    TpEquiv (CtxTp.lookup i tps') (CtxTp.lookup i (unmarkGuarded tps))
  | _ :: _, .cons t1 _, .cons t2 _, hEq, _, .here => by
    simp only [ctxTpEq, Bool.and_eq_true] at hEq
    have h := tpEquiv_of_tpEq hEq.1
    exact ⟨⟨h.2.null, h.2.first, h.2.flast⟩, ⟨h.1.null, h.1.first, h.1.flast⟩⟩
  | _ :: _, .cons _ _, .cons _ _, hEq, _, .there i' => by
    simp only [ctxTpEq, Bool.and_eq_true] at hEq
    exact tpEquiv_unmarkGuarded_lookup hEq.2 i'

/-- Every `.cons nid` in `s` has `minBound ≤ nid.toNat`.
    For `minBound = k + 1` this is equivalent to `s.consGt k`; for `minBound = 0` it holds trivially. -/
private def consGe {ns ls : List Type} (minBound : Nat) :
    {x y : Type} → NTSeq ns ls arr x y → Prop
  | _, _, .nil => True
  | _, _, .map _ rest => consGe minBound rest
  | _, _, .cons nid rest => minBound ≤ nid.toNat ∧ consGe minBound rest
  | _, _, .loop _ rest => consGe minBound rest

private theorem consGe_zero {ns ls : List Type} :
    {x y : Type} → (s : NTSeq ns ls arr x y) → consGe 0 s
  | _, _, .nil => trivial
  | _, _, .map _ rest => consGe_zero rest
  | _, _, .cons _ rest => ⟨Nat.zero_le _, consGe_zero rest⟩
  | _, _, .loop _ rest => consGe_zero rest

private theorem consGe_of_consGt {ns ls : List Type} {k : Nat} :
    {x y : Type} → (s : NTSeq ns ls arr x y) → s.consGt k → consGe (k + 1) s
  | _, _, .nil, _ => trivial
  | _, _, .map _ rest, h => consGe_of_consGt rest h
  | _, _, .cons _ rest, h => ⟨h.1, consGe_of_consGt rest h.2⟩
  | _, _, .loop _ rest, h => consGe_of_consGt rest h

private theorem consGt_of_consGe_succ {ns ls : List Type} {k : Nat} :
    {x y : Type} → (s : NTSeq ns ls arr x y) → consGe (k + 1) s → s.consGt k
  | _, _, .nil, _ => trivial
  | _, _, .map _ rest, h => consGt_of_consGe_succ rest h
  | _, _, .cons _ rest, h => ⟨h.1, consGt_of_consGe_succ rest h.2⟩
  | _, _, .loop _ rest, h => consGt_of_consGe_succ rest h

private theorem consGe_mono {ns ls : List Type} {b1 b2 : Nat} (hle : b1 ≤ b2) :
    {x y : Type} → (s : NTSeq ns ls arr x y) → consGe b2 s → consGe b1 s
  | _, _, .nil, _ => trivial
  | _, _, .map _ rest, h => consGe_mono hle rest h
  | _, _, .cons _ rest, h => ⟨Nat.le_trans hle h.1, consGe_mono hle rest h.2⟩
  | _, _, .loop _ rest, h => consGe_mono hle rest h

private theorem consGe_append [Action arr] {ns ls : List Type} {b : Nat} :
    {x y z : Type} → (s1 : NTSeq ns ls arr x y) → (s2 : NTSeq ns ls arr y z) →
    consGe b s1 → consGe b s2 → consGe b (NTSeq.append s1 s2)
  | _, _, _, .nil, _, _, h2 => h2
  | _, _, _, .cons _ rest, s2, h1, h2 => ⟨h1.1, consGe_append rest s2 h1.2 h2⟩
  | _, _, _, .loop _ rest, s2, h1, h2 => consGe_append rest s2 h1 h2
  | _, _, _, .map _ .nil, .nil, _, _ => trivial
  | _, _, _, .map _ .nil, .cons _ _, _, h2 => h2
  | _, _, _, .map _ .nil, .loop _ _, _, h2 => h2
  | _, _, _, .map _ .nil, .map _ _, _, h2 => h2
  | _, _, _, .map _ (.cons n rest), s2, h1, h2 => consGe_append (.cons n rest) s2 h1 h2
  | _, _, _, .map _ (.loop l rest), s2, h1, h2 => consGe_append (.loop l rest) s2 h1 h2
  | _, _, _, .map _ (.map g rest), s2, h1, h2 => consGe_append (.map g rest) s2 h1 h2

-- ---------------------------------------------------------------------------
-- 2. Type Maps, `seqValid`, `seqEndTp`, `ProdsWellTyped`, `StateTyped`
-- ---------------------------------------------------------------------------

abbrev NTTypeMap (Tok : Type) (ntSig : List Type) := SigMap ntSig (Tp Tok)
abbrev LoopTypeMap (Tok : Type) (loopSig : List Type) := SigMap loopSig (Tp Tok)

abbrev NTTypeMap.empty : NTTypeMap Tok [] := SigMap.empty
abbrev LoopTypeMap.empty : LoopTypeMap Tok [] := SigMap.empty

abbrev NTTypeMap.weaken {ntSig : List Type} {α : Type}
    (m : NTTypeMap Tok ntSig) (t : Tp Tok) : NTTypeMap Tok (α :: ntSig) :=
  SigMap.cons t m

abbrev LoopTypeMap.weaken {loopSig : List Type} {acc : Type}
    (m : LoopTypeMap Tok loopSig) (t : Tp Tok) : LoopTypeMap Tok (acc :: loopSig) :=
  SigMap.cons t m

/-- Every step in an `NTSeq` is non-empty and LL(1)-separable from the accumulated prefix type:
    `.cons` uses full LL(1) `Tp.seqSeparable` (allowing nullable prefix when `FIRST` sets are
    disjoint), while `.loop` retains `Tp.separable` (prefix must be non-nullable). -/
def seqValid {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    Tp Tok → {x y : Type} → NTSeq ntSig loopSig arr x y → Prop
  | _, _, _, .nil => True
  | p, _, _, .map _ rest => seqValid ntT lpT p rest
  | p, _, _, .cons nid rest =>
      Tp.isEmptyType (ntT.get nid) = false ∧
      Tp.seqSeparable p (ntT.get nid) = true ∧
      seqValid ntT lpT (Tp.tConcat p (ntT.get nid)) rest
  | p, _, _, .loop lid rest =>
      Tp.separable p (Tp.tStar (lpT.get lid)) = true ∧
      seqValid ntT lpT (Tp.tConcat p (Tp.tStar (lpT.get lid))) rest

/-- Resulting algebraic type after concatenating `NTSeq` onto `p`. -/
def seqEndTp {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    Tp Tok → {x y : Type} → NTSeq ntSig loopSig arr x y → Tp Tok
  | p, _, _, .nil => p
  | p, _, _, .map _ rest => seqEndTp ntT lpT p rest
  | p, _, _, .cons nid rest => seqEndTp ntT lpT (Tp.tConcat p (ntT.get nid)) rest
  | p, _, _, .loop lid rest => seqEndTp ntT lpT (Tp.tConcat p (Tp.tStar (lpT.get lid))) rest

theorem seqValid_of_le {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    {x y : Type} → (s : NTSeq ntSig loopSig arr x y) →
    ∀ {p1 p2 : Tp Tok}, TpLe p1 p2 → seqValid ntT lpT p2 s →
    seqValid ntT lpT p1 s ∧ TpLe (seqEndTp ntT lpT p1 s) (seqEndTp ntT lpT p2 s)
  | _, _, .nil, _, _, hLe, _ => ⟨trivial, hLe⟩
  | _, _, .map _ rest, _, _, hLe, hV => seqValid_of_le ntT lpT rest hLe hV
  | _, _, .cons nid rest, _, _, hLe, hV => by
    rcases hV with ⟨hNe, hSep, hRest⟩
    have hSep1 := tpLe_seqSeparable_left hLe hSep
    have hSub := tpLe_tConcat hLe (tpLe_refl (ntT.get nid))
    have ⟨hV1, hEnd⟩ := seqValid_of_le ntT lpT rest hSub hRest
    exact ⟨⟨hNe, hSep1, hV1⟩, hEnd⟩
  | _, _, .loop lid rest, _, _, hLe, hV => by
    rcases hV with ⟨hSep, hRest⟩
    have hSep1 := tpLe_separable_left hLe hSep
    have hSub := tpLe_tConcat hLe (tpLe_refl (Tp.tStar (lpT.get lid)))
    have ⟨hV1, hEnd⟩ := seqValid_of_le ntT lpT rest hSub hRest
    exact ⟨⟨hSep1, hV1⟩, hEnd⟩

theorem seqValid_append [Action arr] {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    {x y z : Type} → (s1 : NTSeq ntSig loopSig arr x y) → (s2 : NTSeq ntSig loopSig arr y z) →
    ∀ {p : Tp Tok}, seqValid ntT lpT p s1 → seqValid ntT lpT (seqEndTp ntT lpT p s1) s2 →
    seqValid ntT lpT p (NTSeq.append s1 s2) ∧
    seqEndTp ntT lpT p (NTSeq.append s1 s2) = seqEndTp ntT lpT (seqEndTp ntT lpT p s1) s2
  | _, _, _, .nil, _, _, _, h2 => ⟨h2, rfl⟩
  | _, _, _, .map _ .nil, .map _ _, _, _, h2 => ⟨h2, rfl⟩
  | _, _, _, .map _ .nil, .nil, _, _, _ => ⟨trivial, rfl⟩
  | _, _, _, .map _ .nil, .cons _ _, _, _, h2 => ⟨h2, rfl⟩
  | _, _, _, .map _ .nil, .loop _ _, _, _, h2 => ⟨h2, rfl⟩
  | _, _, _, .map _ (.cons nid rest), s2, _, h1, h2 =>
    seqValid_append ntT lpT (.cons nid rest) s2 h1 h2
  | _, _, _, .map _ (.map f rest), s2, _, h1, h2 =>
    seqValid_append ntT lpT (.map f rest) s2 h1 h2
  | _, _, _, .map _ (.loop lid rest), s2, _, h1, h2 =>
    seqValid_append ntT lpT (.loop lid rest) s2 h1 h2
  | _, _, _, .cons _ rest, s2, _, h1, h2 => by
    rcases h1 with ⟨hNe, hSep, hR⟩
    have ⟨hV, hE⟩ := seqValid_append ntT lpT rest s2 hR h2
    exact ⟨⟨hNe, hSep, hV⟩, hE⟩
  | _, _, _, .loop _ rest, s2, _, h1, h2 => by
    rcases h1 with ⟨hSep, hR⟩
    have ⟨hV, hE⟩ := seqValid_append ntT lpT rest s2 hR h2
    exact ⟨⟨hSep, hV⟩, hE⟩

theorem seqValid_rename {s1 s2 l1 l2 : List Type}
    (rN : Ren s1 s2) (rL : Ren l1 l2)
    (ntT1 : NTTypeMap Tok s1) (lpT1 : LoopTypeMap Tok l1)
    (ntT2 : NTTypeMap Tok s2) (lpT2 : LoopTypeMap Tok l2)
    (hN : ∀ {r} (nid : Idx s1 r), TpEquiv (ntT2.get (rN nid)) (ntT1.get nid))
    (hL : ∀ {acc} (lid : Idx l1 acc), TpEquiv (lpT2.get (rL lid)) (lpT1.get lid)) :
    {x y : Type} → (s : NTSeq s1 l1 arr x y) →
    ∀ {p1 p2 : Tp Tok}, TpEquiv p2 p1 → seqValid ntT1 lpT1 p1 s →
    seqValid ntT2 lpT2 p2 (s.rename rN rL) ∧
    TpEquiv (seqEndTp ntT2 lpT2 p2 (s.rename rN rL)) (seqEndTp ntT1 lpT1 p1 s)
  | _, _, .nil, _, _, hP, _ => ⟨trivial, hP⟩
  | _, _, .map _ rest, _, _, hP, hV => seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL rest hP hV
  | _, _, .cons nid rest, _, _, hP, hV => by
    rcases hV with ⟨hNe, hSep, hR⟩
    have hNe2 : Tp.isEmptyType (ntT2.get (rN nid)) = false :=
      tpLe_not_isEmpty_of_left (hN nid).2 hNe
    have hSep2 : Tp.seqSeparable _ (ntT2.get (rN nid)) = true :=
      tpLe_seqSeparable_left hP.1 (tpLe_seqSeparable_right (hN nid).1 hSep)
    have hP' : TpEquiv (Tp.tConcat _ (ntT2.get (rN nid))) (Tp.tConcat _ (ntT1.get nid)) :=
      ⟨tpLe_tConcat hP.1 (hN nid).1, tpLe_tConcat hP.2 (hN nid).2⟩
    have ⟨hV2, hE2⟩ := seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL rest hP' hR
    exact ⟨⟨hNe2, hSep2, hV2⟩, hE2⟩
  | _, _, .loop lid rest, _, _, hP, hV => by
    rcases hV with ⟨hSep, hR⟩
    have hStar := tpEquiv_tStar_congr (hL lid)
    have hSep2 : Tp.separable _ (Tp.tStar (lpT2.get (rL lid))) = true :=
      tpLe_separable_left hP.1 (tpLe_separable_right hStar.1 hSep)
    have hP' : TpEquiv (Tp.tConcat _ (Tp.tStar (lpT2.get (rL lid))))
                       (Tp.tConcat _ (Tp.tStar (lpT1.get lid))) :=
      ⟨tpLe_tConcat hP.1 hStar.1, tpLe_tConcat hP.2 hStar.2⟩
    have ⟨hV2, hE2⟩ := seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL rest hP' hR
    exact ⟨⟨hSep2, hV2⟩, hE2⟩

theorem seqEndTp_first_sub {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    {x y : Type} → (s : NTSeq ntSig loopSig arr x y) →
    ∀ {p : Tp Tok} {t : Tok}, seqValid ntT lpT p s →
    TokSet.mem t p.first = true → TokSet.mem t (seqEndTp ntT lpT p s).first = true
  | _, _, .nil, _, _, _, ht => ht
  | _, _, .map _ rest, _, _, hV, ht => seqEndTp_first_sub ntT lpT rest hV ht
  | _, _, .cons nid rest, _, _, hV, ht => by
    rcases hV with ⟨hNe, _, hR⟩
    exact seqEndTp_first_sub ntT lpT rest hR (mem_first_tConcat ht hNe)
  | _, _, .loop lid rest, _, _, hV, ht => by
    rcases hV with ⟨_, hR⟩
    have hEs : Tp.isEmptyType (Tp.tStar (lpT.get lid)) = false := by simp [Tp.isEmptyType, Tp.tStar]
    exact seqEndTp_first_sub ntT lpT rest hR (mem_first_tConcat ht hEs)

/-- When prefix `p` is non-nullable, appending any valid `NTSeq` keeps `nullable = false`
    and preserves `first` membership identically. -/
theorem seqEndTp_not_null_first {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    {x y : Type} → (s : NTSeq ntSig loopSig arr x y) →
    ∀ {p : Tp Tok}, p.nullable = false → seqValid ntT lpT p s →
    (seqEndTp ntT lpT p s).nullable = false ∧
    ∀ t, TokSet.mem t (seqEndTp ntT lpT p s).first = TokSet.mem t p.first
  | _, _, .nil, _, hN, _ => ⟨hN, fun _ => rfl⟩
  | _, _, .map _ rest, _, hN, hV => seqEndTp_not_null_first ntT lpT rest hN hV
  | _, _, .cons nid rest, p, hN, hV => by
    rcases hV with ⟨hNe, _, hR⟩
    have hC_null : (Tp.tConcat p (ntT.get nid)).nullable = false := by
      unfold Tp.tConcat
      cases hEp : Tp.isEmptyType p <;> simp [Tp.tBot, hNe, hN]
    have hC_first : ∀ t, TokSet.mem t (Tp.tConcat p (ntT.get nid)).first = TokSet.mem t p.first := by
      intro t
      unfold Tp.tConcat
      cases hEp : Tp.isEmptyType p with
      | true =>
        rcases Tp.isEmptyType_iff.mp hEp with ⟨_, hPF, _⟩
        simp [Tp.tBot, hPF]
      | false =>
        simp [hNe, hN]
    have ⟨hRN, hRF⟩ := seqEndTp_not_null_first ntT lpT rest hC_null hR
    exact ⟨hRN, fun t => (hRF t).trans (hC_first t)⟩
  | _, _, .loop lid rest, p, hN, hV => by
    rcases hV with ⟨_, hR⟩
    have hEs : Tp.isEmptyType (Tp.tStar (lpT.get lid)) = false := by simp [Tp.isEmptyType, Tp.tStar]
    have hC_null : (Tp.tConcat p (Tp.tStar (lpT.get lid))).nullable = false := by
      unfold Tp.tConcat
      cases hEp : Tp.isEmptyType p <;> simp [Tp.tBot, hEs, hN]
    have hC_first : ∀ t, TokSet.mem t (Tp.tConcat p (Tp.tStar (lpT.get lid))).first = TokSet.mem t p.first := by
      intro t
      unfold Tp.tConcat
      cases hEp : Tp.isEmptyType p with
      | true =>
        rcases Tp.isEmptyType_iff.mp hEp with ⟨_, hPF, _⟩
        simp [Tp.tBot, hPF]
      | false =>
        simp [hEs, hN]
    have ⟨hRN, hRF⟩ := seqEndTp_not_null_first ntT lpT rest hC_null hR
    exact ⟨hRN, fun t => (hRF t).trans (hC_first t)⟩

theorem seqEndTp_null_imp {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    {x y : Type} (s : NTSeq ntSig loopSig arr x y) {p : Tp Tok}
    (hV : seqValid ntT lpT p s) (hN : (seqEndTp ntT lpT p s).nullable = true) :
    p.nullable = true := by
  cases hp : p.nullable with
  | true => rfl
  | false =>
    rw [(seqEndTp_not_null_first ntT lpT s hp hV).1] at hN; cases hN

/-- Any new head token contributed by a valid suffix `s` (i.e. in `(seqEndTp p1 s).first`
    but not in `p1.first`) requires `p1.nullable = true` and is disjoint from `p2.first`
    for any upper bound `p2 ≥ p1` on which `s` is valid. -/
theorem seqEndTp_first_of_le_disj {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig) :
    {x y : Type} → (s : NTSeq ntSig loopSig arr x y) →
    ∀ {p1 p2 : Tp Tok} {t : Tok}, TpLe p1 p2 → seqValid ntT lpT p2 s →
    TokSet.mem t (seqEndTp ntT lpT p1 s).first = true →
    TokSet.mem t p1.first = false →
    p1.nullable = true ∧ TokSet.mem t p2.first = false
  | _, _, .nil, _, _, _, _, _, ht, hNot => by simp only [seqEndTp] at ht; rw [hNot] at ht; cases ht
  | _, _, .map _ rest, _, _, _, hLe, hV2, ht, hNot =>
    seqEndTp_first_of_le_disj ntT lpT rest hLe hV2 ht hNot
  | _, _, .cons nid rest, p1, p2, t, hLe, hV2, ht, hNot => by
    have hV1 := (seqValid_of_le ntT lpT (.cons nid rest) hLe hV2).1
    have hN1 : p1.nullable = true := by
      cases hp : p1.nullable with
      | true => rfl
      | false =>
        have hEq := (seqEndTp_not_null_first ntT lpT (.cons nid rest) hp hV1).2 t
        rw [hEq, hNot] at ht; cases ht
    have hN2 : p2.nullable = true := hLe.null hN1
    rcases hV2 with ⟨hNe, hSep2, hRest2⟩
    have hDisj2 := Tp.seqSeparable_disjoint_first_of_nullable hSep2 hN2
    refine ⟨hN1, ?_⟩
    cases hM1' : TokSet.mem t (Tp.tConcat p1 (ntT.get nid)).first with
    | true =>
      have hEp1 : Tp.isEmptyType p1 = false := by simp [Tp.isEmptyType, hN1]
      simp only [Tp.tConcat, hEp1, hNe, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        hN1, TokSet.mem_union, Bool.or_eq_true] at hM1'
      rcases hM1' with hIn1 | hInQ
      · rw [hNot] at hIn1; cases hIn1
      · cases hM2 : TokSet.mem t p2.first with
        | false => rfl
        | true => exact False.elim (hDisj2 t ⟨hM2, hInQ⟩)
    | false =>
      have hLe' := tpLe_tConcat hLe (tpLe_refl (ntT.get nid))
      have ⟨_, hNot2'⟩ := seqEndTp_first_of_le_disj ntT lpT rest hLe' hRest2 ht hM1'
      cases hM2 : TokSet.mem t p2.first with
      | false => rfl
      | true =>
        rw [mem_first_tConcat hM2 hNe] at hNot2'; cases hNot2'
  | _, _, .loop lid rest, p1, p2, t, hLe, hV2, ht, hNot => by
    rcases hV2 with ⟨hSep2, _⟩
    have hN2 : p2.nullable = false := Tp.separable_not_left_nullable hSep2
    have hN1 : p1.nullable = false := by
      cases hp : p1.nullable with
      | false => rfl
      | true => rw [hLe.null hp] at hN2; cases hN2
    have hV1 := (seqValid_of_le ntT lpT (.loop lid rest) hLe ⟨hSep2, ‹_›⟩).1
    have hEq := (seqEndTp_not_null_first ntT lpT (.loop lid rest) hN1 hV1).2 t
    rw [hEq, hNot] at ht; cases ht

/-- Well-typedness, pairwise head-token disjointness (using full `seqEndTp.first` for
    nullable-left LL(1) `VarProd`s), and at-most-one nullable `VarProd` invariant. -/
structure ProdsWellTyped {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    {r : Type} (terms : List (TermProd ntSig loopSig arr Tok Payload r))
    (vars : List (VarProd ntSig loopSig arr r))
    (bound : Tp Tok) : Prop where
  termsNodup : (terms.map (·.tok)).Nodup
  termsValid : ∀ tp ∈ terms,
    seqValid ntT lpT (Tp.tTok tp.tok) tp.seq ∧
    TpLe (seqEndTp ntT lpT (Tp.tTok tp.tok) tp.seq) bound
  varsValid : ∀ vp ∈ vars,
    seqValid ntT lpT (ntT.get vp.varId) vp.seq ∧
    TpLe (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq) bound
  termsVarsDisj : ∀ tp ∈ terms, ∀ vp ∈ vars,
    TokSet.mem tp.tok (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).first = false
  varsPairwiseDisj : List.Pairwise
    (fun vp1 vp2 => ∀ t,
      TokSet.mem t (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).first = true →
      TokSet.mem t (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first = true → False) vars
  varsAtMostOneNull : List.Pairwise
    (fun vp1 vp2 =>
      (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).nullable = true →
      (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).nullable = true → False) vars

theorem prodsWellTyped_term_mem_first {ntSig loopSig : List Type}
    {ntT : NTTypeMap Tok ntSig} {lpT : LoopTypeMap Tok loopSig}
    {r : Type} {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {vars : List (VarProd ntSig loopSig arr r)} {bound : Tp Tok}
    (hP : ProdsWellTyped ntT lpT terms vars bound)
    {tp : TermProd ntSig loopSig arr Tok Payload r} (hM : tp ∈ terms) :
    TokSet.mem tp.tok bound.first = true := by
  have ⟨hV, hLe⟩ := hP.termsValid tp hM
  exact hLe.first tp.tok (seqEndTp_first_sub ntT lpT tp.seq hV (by simp [Tp.tTok, TokSet.mem]))

theorem prodsWellTyped_var_end_first_sub {ntSig loopSig : List Type}
    {ntT : NTTypeMap Tok ntSig} {lpT : LoopTypeMap Tok loopSig}
    {r : Type} {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {vars : List (VarProd ntSig loopSig arr r)} {bound : Tp Tok}
    (hP : ProdsWellTyped ntT lpT terms vars bound)
    {vp : VarProd ntSig loopSig arr r} (hM : vp ∈ vars)
    {t : Tok} (ht : TokSet.mem t (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).first = true) :
    TokSet.mem t bound.first = true :=
  (hP.varsValid vp hM).2.first t ht

theorem prodsWellTyped_mono_bound {ntSig loopSig : List Type}
    {ntT : NTTypeMap Tok ntSig} {lpT : LoopTypeMap Tok loopSig}
    {r : Type} {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {vars : List (VarProd ntSig loopSig arr r)} {b1 b2 : Tp Tok}
    (hLe : TpLe b1 b2) (hP : ProdsWellTyped ntT lpT terms vars b1) :
    ProdsWellTyped ntT lpT terms vars b2 :=
  { termsNodup := hP.termsNodup
    termsValid := fun tp hM => ⟨(hP.termsValid tp hM).1, tpLe_trans (hP.termsValid tp hM).2 hLe⟩
    varsValid := fun vp hM => ⟨(hP.varsValid vp hM).1, tpLe_trans (hP.varsValid vp hM).2 hLe⟩
    termsVarsDisj := hP.termsVarsDisj
    varsPairwiseDisj := hP.varsPairwiseDisj
    varsAtMostOneNull := hP.varsAtMostOneNull }

theorem prodsWellTyped_empty {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    {r : Type} (bound : Tp Tok) :
    ProdsWellTyped (arr := arr) (Payload := Payload) (r := r) ntT lpT [] [] bound :=
  { termsNodup := List.nodup_nil
    termsValid := fun _ h => by cases h
    varsValid := fun _ h => by cases h
    termsVarsDisj := fun _ h => by cases h
    varsPairwiseDisj := List.Pairwise.nil
    varsAtMostOneNull := List.Pairwise.nil }

theorem prodsWellTyped_rename {s1 s2 l1 l2 : List Type}
    (rN : Ren s1 s2) (rL : Ren l1 l2)
    (ntT1 : NTTypeMap Tok s1) (lpT1 : LoopTypeMap Tok l1)
    (ntT2 : NTTypeMap Tok s2) (lpT2 : LoopTypeMap Tok l2)
    (hN : ∀ {r} (nid : Idx s1 r), TpEquiv (ntT2.get (rN nid)) (ntT1.get nid))
    (hL : ∀ {acc} (lid : Idx l1 acc), TpEquiv (lpT2.get (rL lid)) (lpT1.get lid))
    {r : Type} {terms : List (TermProd s1 l1 arr Tok Payload r)}
    {vars : List (VarProd s1 l1 arr r)} {b1 b2 : Tp Tok}
    (hB : TpLe b1 b2) (hP : ProdsWellTyped ntT1 lpT1 terms vars b1) :
    ProdsWellTyped ntT2 lpT2
      (terms.map (TermProd.rename rN rL)) (vars.map (VarProd.rename rN rL)) b2 := by
  refine { termsNodup := ?_, termsValid := ?_, varsValid := ?_,
           termsVarsDisj := ?_, varsPairwiseDisj := ?_, varsAtMostOneNull := ?_ }
  · have hEq : (terms.map (TermProd.rename rN rL)).map (·.tok) = terms.map (·.tok) := by
      rw [List.map_map]; rfl
    rw [hEq]; exact hP.termsNodup
  · intro tp hM
    rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
    have ⟨hV0, hLe0⟩ := hP.termsValid tp0 hM0
    have ⟨hV1, hE1⟩ := seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL tp0.seq (tpEquiv_refl _) hV0
    exact ⟨hV1, tpLe_trans hE1.1 (tpLe_trans hLe0 hB)⟩
  · intro vp hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    have ⟨hV0, hLe0⟩ := hP.varsValid vp0 hM0
    have ⟨hV1, hE1⟩ := seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL vp0.seq (hN vp0.varId) hV0
    exact ⟨hV1, tpLe_trans hE1.1 (tpLe_trans hLe0 hB)⟩
  · intro tp hMt vp hMv
    rcases List.mem_map.mp hMt with ⟨tp0, hMt0, rfl⟩
    rcases List.mem_map.mp hMv with ⟨vp0, hMv0, rfl⟩
    have ⟨hV0, _⟩ := hP.varsValid vp0 hMv0
    have ⟨_, hE1⟩ := seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL vp0.seq (hN vp0.varId) hV0
    dsimp only [TermProd.rename, VarProd.rename]
    cases h : TokSet.mem tp0.tok (seqEndTp ntT2 lpT2 (ntT2.get (rN vp0.varId)) (vp0.seq.rename rN rL)).first with
    | false => rfl
    | true =>
      have h1 := hE1.1.first tp0.tok h
      rw [hP.termsVarsDisj tp0 hMt0 vp0 hMv0] at h1; cases h1
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hP.varsPairwiseDisj
    intro vp1 vp2 hM1 hM2 hDisj t h1 h2
    have hE1 := (seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL vp1.seq (hN vp1.varId) (hP.varsValid vp1 hM1).1).2
    have hE2 := (seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL vp2.seq (hN vp2.varId) (hP.varsValid vp2 hM2).1).2
    exact hDisj t (hE1.1.first t h1) (hE2.1.first t h2)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hP.varsAtMostOneNull
    intro vp1 vp2 hM1 hM2 hNoBoth h1 h2
    have hE1 := (seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL vp1.seq (hN vp1.varId) (hP.varsValid vp1 hM1).1).2
    have hE2 := (seqValid_rename rN rL ntT1 lpT1 ntT2 lpT2 hN hL vp2.seq (hN vp2.varId) (hP.varsValid vp2 hM2).1).2
    exact hNoBoth (hE1.1.null h1) (hE2.1.null h2)

/-- Well-typedness, placeholder tracking, and DAG ordering of every NT and loop in an `OpenState`. -/
structure StateTyped (st : OpenState arr Tok Payload)
    (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig) : Prop where
  ntsTyped : ∀ {r} (nid : Idx st.ntSig r),
    ((HList.lookup nid st.nts).eps.isSome = true → (ntT.get nid).nullable = true) ∧
    ((HList.lookup nid st.nts).eps.isSome = true →
      ∀ vp ∈ (HList.lookup nid st.nts).vars,
        (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) ∧
    ProdsWellTyped ntT lpT (HList.lookup nid st.nts).terms (HList.lookup nid st.nts).vars (ntT.get nid)
  loopsTyped : ∀ {acc} (lid : Idx st.loopSig acc),
    ProdsWellTyped ntT lpT (HList.lookup lid st.loops).terms (HList.lookup lid st.loops).vars (lpT.get lid)
  ntVarsArePh : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
    vp ∈ (HList.lookup nid st.nts).vars → ph.get vp.varId = true
  loopVarsArePh : ∀ {acc} (lid : Idx st.loopSig acc)
    (vp : VarProd st.ntSig st.loopSig arr (HList.lookup lid st.loops).elem),
    vp ∈ (HList.lookup lid st.loops).vars → ph.get vp.varId = true
  ntVarsDag : ∀ {r} (nid : Idx st.ntSig r) (vp : VarProd st.ntSig st.loopSig arr r),
    vp ∈ (HList.lookup nid st.nts).vars → vp.seq.consGt nid.toNat

theorem freshNT_stateTyped
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    (hSt : StateTyped st ph ntT lpT)
    {α : Type} (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α) (vPh : Bool) (tpNew : Tp Tok)
    (hEps : defNT.eps.isSome = true → tpNew.nullable = true)
    (hEpsNoNull : defNT.eps.isSome = true → ∀ vp ∈ defNT.vars,
      (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false)
    (hProds : ProdsWellTyped ntT lpT defNT.terms defNT.vars tpNew)
    (hVarsPh : ∀ vp ∈ defNT.vars, ph.get vp.varId = true) :
    StateTyped (DGNFNorm.freshNT st defNT).st (ph.weaken vPh) (ntT.weaken tpNew) lpT := by
  have hN : ∀ {r} (nid : Idx st.ntSig r), TpEquiv ((ntT.weaken (α := α) tpNew).get (.there nid)) (ntT.get nid) :=
    fun {_} nid => tpEquiv_refl (ntT.get nid)
  have hL : ∀ {acc} (lid : Idx st.loopSig acc), TpEquiv (lpT.get lid) (lpT.get lid) :=
    fun {_} lid => tpEquiv_refl (lpT.get lid)
  have hEpsNoNullRename : ∀ {r : Type} (d0 : OpenNTDef st.ntSig st.loopSig arr Tok Payload r) (b : Tp Tok),
      ProdsWellTyped ntT lpT d0.terms d0.vars b →
      (d0.eps.isSome = true → ∀ vp ∈ d0.vars, (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) →
      (d0.rename (ntSig' := α :: st.ntSig) Ren.weaken Ren.id).eps.isSome = true →
      ∀ vp ∈ (d0.rename (ntSig' := α :: st.ntSig) Ren.weaken Ren.id).vars,
        (seqEndTp (ntT.weaken (α := α) tpNew) lpT ((ntT.weaken tpNew).get vp.varId) vp.seq).nullable = false := by
    intro r d0 b hP0 hEN0 hE vp hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    have hE1 := (seqValid_rename Ren.weaken Ren.id ntT lpT (ntT.weaken tpNew) lpT hN hL
      vp0.seq (hN vp0.varId) (hP0.varsValid vp0 hM0).1).2
    dsimp only [VarProd.rename]
    cases hN' : (seqEndTp (ntT.weaken tpNew) lpT ((ntT.weaken tpNew).get (.there vp0.varId))
        (vp0.seq.rename Ren.weaken Ren.id)).nullable with
    | false => exact hN'
    | true =>
      have h0 := hE1.1.null hN'
      rw [hEN0 hE vp0 hM0] at h0; cases h0
  refine { ntsTyped := ?_, loopsTyped := ?_, ntVarsArePh := ?_, loopVarsArePh := ?_, ntVarsDag := ?_ }
  · intro r nid
    cases nid with
    | here =>
      simp only [DGNFNorm.freshNT, lookup_here, NTTypeMap.weaken]
      exact ⟨hEps, hEpsNoNullRename defNT tpNew hProds hEpsNoNull,
             prodsWellTyped_rename Ren.weaken Ren.id ntT lpT (ntT.weaken tpNew) lpT hN hL (tpLe_refl _) hProds⟩
    | there nid' =>
      simp only [DGNFNorm.freshNT, lookup_there, lookup_hlist_map, NTTypeMap.weaken]
      have ⟨hE, hEN, hP⟩ := hSt.ntsTyped nid'
      exact ⟨hE, hEpsNoNullRename _ _ hP hEN,
             prodsWellTyped_rename Ren.weaken Ren.id ntT lpT (ntT.weaken tpNew) lpT hN hL (tpLe_refl _) hP⟩
  · intro acc lid
    have hGo : ∀ (d : OpenLoopDef (α :: st.ntSig) st.loopSig arr Tok Payload acc)
        (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
        d = d0.rename Ren.weaken Ren.id →
        ProdsWellTyped ntT lpT d0.terms d0.vars (lpT.get lid) →
        ProdsWellTyped (ntT.weaken tpNew) lpT d.terms d.vars (lpT.get lid) := by
      intro d d0 hd h0; subst hd
      exact prodsWellTyped_rename Ren.weaken Ren.id ntT lpT (ntT.weaken tpNew) lpT hN hL (tpLe_refl _) h0
    exact hGo _ (HList.lookup lid st.loops) (lookup_hlist_map _ lid st.loops) (hSt.loopsTyped lid)
  · intro r nid vp hM
    cases nid with
    | here =>
      simp only [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact hVarsPh vp0 hM0
    | there nid' =>
      simp only [DGNFNorm.freshNT, lookup_there, lookup_hlist_map, OpenNTDef.rename] at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact hSt.ntVarsArePh nid' vp0 hM0
  · intro acc lid vp hM
    have hGo : ∀ (d : OpenLoopDef (α :: st.ntSig) st.loopSig arr Tok Payload acc)
        (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc),
        d = d0.rename Ren.weaken Ren.id →
        (∀ vp0 ∈ d0.vars, ph.get vp0.varId = true) →
        ∀ vp' : VarProd (α :: st.ntSig) st.loopSig arr d.elem,
          vp' ∈ d.vars → (ph.weaken vPh).get vp'.varId = true := by
      intro d d0 hd h0 vp' hM'; subst hd
      rcases List.mem_map.mp hM' with ⟨vp0, hM0, rfl⟩
      exact h0 vp0 hM0
    exact hGo _ (HList.lookup lid st.loops) (lookup_hlist_map _ lid st.loops) (hSt.loopVarsArePh lid) vp hM
  · intro r nid vp hM
    cases nid with
    | here =>
      simp only [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename] at hM
      rcases List.mem_map.mp hM with ⟨vp0, _, rfl⟩
      exact NTSeq.consGt_rename_weaken_zero vp0.seq
    | there nid' =>
      simp only [DGNFNorm.freshNT, lookup_there, lookup_hlist_map, OpenNTDef.rename] at hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact NTSeq.consGt_rename_weaken nid'.toNat vp0.seq (hSt.ntVarsDag nid' vp0 hM0)

theorem freshLoop_stateTyped
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    (hSt : StateTyped st ph ntT lpT)
    {acc : Type} (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc) (tpB : Tp Tok)
    (hProds : ProdsWellTyped ntT lpT defLoop.terms defLoop.vars tpB)
    (hVarsPh : ∀ vp ∈ defLoop.vars, ph.get vp.varId = true) :
    StateTyped (freshLoopState st defLoop) ph ntT (lpT.weaken tpB) := by
  have hN : ∀ {r} (nid : Idx st.ntSig r), TpEquiv (ntT.get nid) (ntT.get nid) :=
    fun {_} nid => tpEquiv_refl (ntT.get nid)
  have hL : ∀ {acc'} (lid : Idx st.loopSig acc'), TpEquiv ((lpT.weaken (acc := acc) tpB).get (.there lid)) (lpT.get lid) :=
    fun {_} lid => tpEquiv_refl (lpT.get lid)
  refine { ntsTyped := ?_, loopsTyped := ?_, ntVarsArePh := ?_, loopVarsArePh := ?_, ntVarsDag := ?_ }
  · intro r nid
    simp only [freshLoopState, lookup_hlist_map]
    have ⟨hE, hEN, hP⟩ := hSt.ntsTyped nid
    refine ⟨hE, ?_, prodsWellTyped_rename Ren.id Ren.weaken ntT lpT ntT (lpT.weaken tpB) hN hL (tpLe_refl _) hP⟩
    intro hEps vp hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    have hE1 := (seqValid_rename Ren.id Ren.weaken ntT lpT ntT (lpT.weaken tpB) hN hL
      vp0.seq (hN vp0.varId) (hP.varsValid vp0 hM0).1).2
    dsimp only [VarProd.rename]
    cases hN' : (seqEndTp ntT (lpT.weaken tpB) (ntT.get vp0.varId) (vp0.seq.rename Ren.id Ren.weaken)).nullable with
    | false => exact hN'
    | true =>
      have h0 := hE1.1.null hN'
      rw [hEN hEps vp0 hM0] at h0; cases h0
  · intro acc' lid
    cases lid with
    | here =>
      simp only [freshLoopState, lookup_here, OpenLoopDef.rename, LoopTypeMap.weaken]
      exact prodsWellTyped_rename Ren.id Ren.weaken ntT lpT ntT (lpT.weaken tpB) hN hL (tpLe_refl _) hProds
    | there lid' =>
      have hGo : ∀ (d : OpenLoopDef st.ntSig (acc :: st.loopSig) arr Tok Payload acc')
          (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc'),
          d = d0.rename Ren.id Ren.weaken →
          ProdsWellTyped ntT lpT d0.terms d0.vars (lpT.get lid') →
          ProdsWellTyped ntT (lpT.weaken tpB) d.terms d.vars (lpT.get lid') := by
        intro d d0 hd h0; subst hd
        exact prodsWellTyped_rename Ren.id Ren.weaken ntT lpT ntT (lpT.weaken tpB) hN hL (tpLe_refl _) h0
      exact hGo _ (HList.lookup lid' st.loops) (lookup_hlist_map _ lid' st.loops) (hSt.loopsTyped lid')
  · intro r nid vp hM
    simp only [freshLoopState, lookup_hlist_map, OpenNTDef.rename] at hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    exact hSt.ntVarsArePh nid vp0 hM0
  · intro acc' lid vp hM
    cases lid with
    | here =>
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      exact hVarsPh vp0 hM0
    | there lid' =>
      have hGo : ∀ (d : OpenLoopDef st.ntSig (acc :: st.loopSig) arr Tok Payload acc')
          (d0 : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc'),
          d = d0.rename Ren.id Ren.weaken →
          (∀ vp0 ∈ d0.vars, ph.get vp0.varId = true) →
          ∀ vp' : VarProd st.ntSig (acc :: st.loopSig) arr d.elem,
            vp' ∈ d.vars → ph.get vp'.varId = true := by
        intro d d0 hd h0 vp' hM'; subst hd
        rcases List.mem_map.mp hM' with ⟨vp0, hM0, rfl⟩
        exact h0 vp0 hM0
      exact hGo _ (HList.lookup lid' st.loops) (lookup_hlist_map _ lid' st.loops) (hSt.loopVarsArePh lid') vp hM
  · intro r nid vp hM
    simp only [freshLoopState, lookup_hlist_map, OpenNTDef.rename] at hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    exact NTSeq.consGt_rename_loop Ren.weaken nid.toNat vp0.seq (hSt.ntVarsDag nid vp0 hM0)

-- ---------------------------------------------------------------------------
-- 3. Appending a Suffix & Merging Disjoint Production Lists
-- ---------------------------------------------------------------------------

theorem list_nodup_append_of_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hDisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun a ha _ hb hEq => hDisj a ha (hEq ▸ hb)⟩

/-- Helper: appending a suffix `sfx` to every `TermProd` and `VarProd` of a well-typed NT. -/
private theorem prodsWellTyped_append_suffix [Action arr]
    {ntSig loopSig : List Type}
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    {r r' : Type} {terms : List (TermProd ntSig loopSig arr Tok Payload r)}
    {vars : List (VarProd ntSig loopSig arr r)} {b1 b2 : Tp Tok}
    (hP : ProdsWellTyped ntT lpT terms vars b1)
    (sfx : NTSeq ntSig loopSig arr r r')
    (hSfxV : seqValid ntT lpT b1 sfx)
    (hSfxLe : TpLe (seqEndTp ntT lpT b1 sfx) b2) :
    ProdsWellTyped ntT lpT
      (terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq sfx⟩)
      (vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq sfx⟩)
      b2 := by
  refine { termsNodup := ?_, termsValid := ?_, varsValid := ?_,
           termsVarsDisj := ?_, varsPairwiseDisj := ?_, varsAtMostOneNull := ?_ }
  · have hEq : (terms.map fun tp => (⟨tp.tok, NTSeq.append tp.seq sfx⟩ : TermProd _ _ _ _ _ _)).map (·.tok) =
        terms.map (·.tok) := by rw [List.map_map]; rfl
    rw [hEq]; exact hP.termsNodup
  · intro tp hM
    rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
    have ⟨hV0, hLe0⟩ := hP.termsValid tp0 hM0
    have ⟨hVS, hLeS⟩ := seqValid_of_le ntT lpT sfx hLe0 hSfxV
    have ⟨hVA, hEqA⟩ := seqValid_append ntT lpT tp0.seq sfx hV0 hVS
    exact ⟨hVA, by rw [hEqA]; exact tpLe_trans hLeS hSfxLe⟩
  · intro vp hM
    rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
    have ⟨hV0, hLe0⟩ := hP.varsValid vp0 hM0
    have ⟨hVS, hLeS⟩ := seqValid_of_le ntT lpT sfx hLe0 hSfxV
    have ⟨hVA, hEqA⟩ := seqValid_append ntT lpT vp0.seq sfx hV0 hVS
    exact ⟨hVA, by rw [hEqA]; exact tpLe_trans hLeS hSfxLe⟩
  · intro tp hMt vp hMv
    rcases List.mem_map.mp hMt with ⟨tp0, hMt0, rfl⟩
    rcases List.mem_map.mp hMv with ⟨vp0, hMv0, rfl⟩
    have ⟨hV0, hLe0⟩ := hP.varsValid vp0 hMv0
    have ⟨hVS, _⟩ := seqValid_of_le ntT lpT sfx hLe0 hSfxV
    have ⟨_, hEqA⟩ := seqValid_append ntT lpT vp0.seq sfx hV0 hVS
    rw [hEqA]
    cases hM : TokSet.mem tp0.tok (seqEndTp ntT lpT (seqEndTp ntT lpT (ntT.get vp0.varId) vp0.seq) sfx).first with
    | false => rfl
    | true =>
      have ⟨_, hNotB1⟩ := seqEndTp_first_of_le_disj ntT lpT sfx hLe0 hSfxV hM (hP.termsVarsDisj tp0 hMt0 vp0 hMv0)
      rw [prodsWellTyped_term_mem_first hP hMt0] at hNotB1; cases hNotB1
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.and hP.varsPairwiseDisj hP.varsAtMostOneNull)
    intro vp1 vp2 hM1 hM2 ⟨hDisj, hNoBoth⟩ t ht1 ht2
    have ⟨hV1, hLe1⟩ := hP.varsValid vp1 hM1
    have ⟨hV2, hLe2⟩ := hP.varsValid vp2 hM2
    have hEq1 := (seqValid_append ntT lpT vp1.seq sfx hV1 (seqValid_of_le ntT lpT sfx hLe1 hSfxV).1).2
    have hEq2 := (seqValid_append ntT lpT vp2.seq sfx hV2 (seqValid_of_le ntT lpT sfx hLe2 hSfxV).1).2
    rw [hEq1] at ht1; rw [hEq2] at ht2
    cases hm1 : TokSet.mem t (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).first with
    | true =>
      cases hm2 : TokSet.mem t (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first with
      | true => exact hDisj t hm1 hm2
      | false =>
        have ⟨_, hNotB1⟩ := seqEndTp_first_of_le_disj ntT lpT sfx hLe2 hSfxV ht2 hm2
        rw [hLe1.first t hm1] at hNotB1; cases hNotB1
    | false =>
      cases hm2 : TokSet.mem t (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first with
      | true =>
        have ⟨_, hNotB1⟩ := seqEndTp_first_of_le_disj ntT lpT sfx hLe1 hSfxV ht1 hm1
        rw [hLe2.first t hm2] at hNotB1; cases hNotB1
      | false =>
        have ⟨hN1, _⟩ := seqEndTp_first_of_le_disj ntT lpT sfx hLe1 hSfxV ht1 hm1
        have ⟨hN2, _⟩ := seqEndTp_first_of_le_disj ntT lpT sfx hLe2 hSfxV ht2 hm2
        exact hNoBoth hN1 hN2
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hP.varsAtMostOneNull
    intro vp1 vp2 hM1 hM2 hNoBoth hN1 hN2
    have ⟨hV1, hLe1⟩ := hP.varsValid vp1 hM1
    have ⟨hV2, hLe2⟩ := hP.varsValid vp2 hM2
    have hVS1 := (seqValid_of_le ntT lpT sfx hLe1 hSfxV).1
    have hVS2 := (seqValid_of_le ntT lpT sfx hLe2 hSfxV).1
    rw [(seqValid_append ntT lpT vp1.seq sfx hV1 hVS1).2] at hN1
    rw [(seqValid_append ntT lpT vp2.seq sfx hV2 hVS2).2] at hN2
    exact hNoBoth (seqEndTp_null_imp ntT lpT sfx hVS1 hN1) (seqEndTp_null_imp ntT lpT sfx hVS2 hN2)

/-- Merge two `ProdsWellTyped` lists whose head tokens are mutually disjoint and whose
    `vars` cannot simultaneously be nullable. -/
private theorem prodsWellTyped_merge
    {ntSig loopSig : List Type}
    {ntT : NTTypeMap Tok ntSig} {lpT : LoopTypeMap Tok loopSig}
    {r : Type}
    {t1 t2 : List (TermProd ntSig loopSig arr Tok Payload r)}
    {v1 v2 : List (VarProd ntSig loopSig arr r)} {bound : Tp Tok}
    (hP1 : ProdsWellTyped ntT lpT t1 v1 bound)
    (hP2 : ProdsWellTyped ntT lpT t2 v2 bound)
    (hTT : ∀ tp1 ∈ t1, ∀ tp2 ∈ t2, tp1.tok ≠ tp2.tok)
    (hTV12 : ∀ tp1 ∈ t1, ∀ vp2 ∈ v2,
      TokSet.mem tp1.tok (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first = false)
    (hTV21 : ∀ tp2 ∈ t2, ∀ vp1 ∈ v1,
      TokSet.mem tp2.tok (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).first = false)
    (hVV : ∀ vp1 ∈ v1, ∀ vp2 ∈ v2, ∀ t,
      TokSet.mem t (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).first = true →
      TokSet.mem t (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first = true → False)
    (hVNull : ∀ vp1 ∈ v1, ∀ vp2 ∈ v2,
      (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).nullable = true →
      (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).nullable = true → False) :
    ProdsWellTyped ntT lpT (t1 ++ t2) (v1 ++ v2) bound :=
  { termsNodup := by
      rw [List.map_append]
      apply list_nodup_append_of_disj hP1.termsNodup hP2.termsNodup
      intro tok h1 h2
      rcases List.mem_map.mp h1 with ⟨tp1, hm1, rfl⟩
      rcases List.mem_map.mp h2 with ⟨tp2, hm2, hEq⟩
      exact hTT tp1 hm1 tp2 hm2 hEq.symm
    termsValid := fun tp hM => (List.mem_append.mp hM).elim (hP1.termsValid tp) (hP2.termsValid tp)
    varsValid := fun vp hM => (List.mem_append.mp hM).elim (hP1.varsValid vp) (hP2.varsValid vp)
    termsVarsDisj := fun tp hMt vp hMv => by
      rcases List.mem_append.mp hMt with ht1 | ht2 <;> rcases List.mem_append.mp hMv with hv1 | hv2
      · exact hP1.termsVarsDisj tp ht1 vp hv1
      · exact hTV12 tp ht1 vp hv2
      · exact hTV21 tp ht2 vp hv1
      · exact hP2.termsVarsDisj tp ht2 vp hv2
    varsPairwiseDisj := List.pairwise_append.mpr ⟨hP1.varsPairwiseDisj, hP2.varsPairwiseDisj, hVV⟩
    varsAtMostOneNull := List.pairwise_append.mpr ⟨hP1.varsAtMostOneNull, hP2.varsAtMostOneNull, hVNull⟩ }

-- ---------------------------------------------------------------------------
-- 4. Preservation across `expandNullSeq`, `expandVars`, `elimNTsAux`, `eliminatePlaceholders`
-- ---------------------------------------------------------------------------

/-- Well-typedness of `expandNullSeq` for any valid `NTSeq` starting from a nullable prefix `p`.
    Parameterized by `minBound` (`minBound = nid.toNat + 1` in `elimNTsAux`, `minBound = 0` in
    `substLoopDef`). The `.loop` case is vacuously dead by `Tp.separable`. -/
private theorem expandNullSeq_wellTyped [Action arr]
    {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    (boundIds : List Nat) (ph : NTPred ntSig) (minBound : Nat)
    (hNTs : ∀ {r} (nid : Idx ntSig r),
      ((HList.lookup nid nts).eps.isSome = true → (ntT.get nid).nullable = true) ∧
      ((HList.lookup nid nts).eps.isSome = true →
        ∀ vp ∈ (HList.lookup nid nts).vars,
          (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) ∧
      ProdsWellTyped ntT lpT (HList.lookup nid nts).terms (HList.lookup nid nts).vars (ntT.get nid))
    (hNTVarsElim : ∀ {r} (nid : Idx ntSig r), minBound ≤ nid.toNat →
      ∀ vp ∈ (HList.lookup nid nts).vars,
        boundIds.contains vp.varId.toNat = false ∧ ph.get vp.varId = true ∧ vp.seq.consGt nid.toNat) :
    {x r : Type} → (e : arr Unit x) → (s : NTSeq ntSig loopSig arr x r) →
    ∀ {p : Tp Tok}, p.nullable = true → seqValid ntT lpT p s → consGe minBound s →
    let res := DGNFNorm.expandNullSeq nts loops e s
    let endTp := seqEndTp ntT lpT p s
    ProdsWellTyped ntT lpT res.1 res.2.1 endTp ∧
    (res.2.2.isSome = true → endTp.nullable = true) ∧
    (res.2.2.isSome = true → ∀ vp ∈ res.2.1,
      (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) ∧
    (∀ tp ∈ res.1, TokSet.mem tp.tok p.first = false) ∧
    (∀ vp ∈ res.2.1, ∀ t,
      TokSet.mem t (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).first = true →
      TokSet.mem t p.first = false) ∧
    (∀ vp ∈ res.2.1,
      boundIds.contains vp.varId.toNat = false ∧ ph.get vp.varId = true ∧ consGe minBound vp.seq)
  | _, _, e, .nil, p, hpN, _, _ => by
    simp only [DGNFNorm.expandNullSeq, seqEndTp]
    exact ⟨prodsWellTyped_empty ntT lpT p, fun _ => hpN, (fun _ _ h => by cases h),
           (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | _, _, e, .map f rest, p, hpN, hSV, hGe =>
    expandNullSeq_wellTyped nts loops ntT lpT boundIds ph minBound hNTs hNTVarsElim
      (Action.actComp f e) rest hpN hSV hGe
  | _, _, e, .loop lid rest, p, hpN, hSV, _ => by
    rcases hSV with ⟨hSep, _⟩
    rw [Tp.separable_not_left_nullable hSep] at hpN; cases hpN
  | _, _, e, .cons nid rest, p, hpN, hSV, hGe => by
    rcases hSV with ⟨hNe, hSep, hRestSV⟩
    rcases hGe with ⟨hNidGe, hRestGe⟩
    have hDisjPQ := Tp.seqSeparable_disjoint_first_of_nullable hSep hpN
    let q := ntT.get nid
    let p' := Tp.tConcat p q
    let endTp := seqEndTp ntT lpT p' rest
    have hQLeP' : TpLe q p' := tpLe_right_tConcat_of_nullable hpN hNe
    have ⟨hRestSVQ, hEndLeQ⟩ := seqValid_of_le ntT lpT rest hQLeP' hRestSV
    have ⟨hDEps, hDEpsNoNull, hDP⟩ := hNTs nid
    let d := HList.lookup nid nts
    let pairSfx := NTSeq.map (Action.actPair (Action.actConst e) Action.actId) rest
    have hP1 : ProdsWellTyped ntT lpT
        (d.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq pairSfx⟩)
        (d.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq pairSfx⟩)
        endTp :=
      prodsWellTyped_append_suffix ntT lpT hDP pairSfx hRestSVQ hEndLeQ
    have hT1DisjP : ∀ tp ∈ d.terms.map (fun tp => (⟨tp.tok, NTSeq.append tp.seq pairSfx⟩ : TermProd _ _ _ _ _ _)),
        TokSet.mem tp.tok p.first = false := by
      intro tp hM
      rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
      cases hm : TokSet.mem tp0.tok p.first with
      | false => rfl
      | true => exact False.elim (hDisjPQ tp0.tok ⟨hm, prodsWellTyped_term_mem_first hDP hM0⟩)
    have hV1DisjP : ∀ vp ∈ d.vars.map (fun vp => (⟨vp.targetType, vp.varId, NTSeq.append vp.seq pairSfx⟩ : VarProd _ _ _ _)),
        ∀ t, TokSet.mem t (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).first = true →
             TokSet.mem t p.first = false := by
      intro vp hM t ht
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      have ⟨hV0, hLe0⟩ := hDP.varsValid vp0 hM0
      have hV0P' : TpLe (seqEndTp ntT lpT (ntT.get vp0.varId) vp0.seq) p' := tpLe_trans hLe0 hQLeP'
      have hVS := (seqValid_of_le ntT lpT pairSfx hLe0 hRestSVQ).1
      rw [(seqValid_append ntT lpT vp0.seq pairSfx hV0 hVS).2] at ht
      cases hm0 : TokSet.mem t (seqEndTp ntT lpT (ntT.get vp0.varId) vp0.seq).first with
      | true =>
        cases hmp : TokSet.mem t p.first with
        | false => rfl
        | true => exact False.elim (hDisjPQ t ⟨hmp, hLe0.first t hm0⟩)
      | false =>
        have ⟨_, hNotP'⟩ := seqEndTp_first_of_le_disj ntT lpT pairSfx hV0P' hRestSV ht hm0
        cases hmp : TokSet.mem t p.first with
        | false => rfl
        | true => rw [mem_first_tConcat hmp hNe] at hNotP'; cases hNotP'
    have hV1Elim : ∀ vp ∈ d.vars.map (fun vp => (⟨vp.targetType, vp.varId, NTSeq.append vp.seq pairSfx⟩ : VarProd _ _ _ _)),
        boundIds.contains vp.varId.toNat = false ∧ ph.get vp.varId = true ∧ consGe minBound vp.seq := by
      intro vp hM
      rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
      have ⟨hB0, hPh0, hGt0⟩ := hNTVarsElim nid hNidGe vp0 hM0
      exact ⟨hB0, hPh0, consGe_append vp0.seq pairSfx
        (consGe_mono (Nat.le_trans hNidGe (Nat.le_succ _)) vp0.seq (consGe_of_consGt vp0.seq hGt0)) hRestGe⟩
    unfold DGNFNorm.expandNullSeq; dsimp only
    cases hEpsD : d.eps with
    | none =>
      exact ⟨hP1, (fun h => by cases h), (fun h => by cases h), hT1DisjP, hV1DisjP, hV1Elim⟩
    | some e2 =>
      have hQN : q.nullable = true := hDEps (by simp [d, hEpsD])
      have hP'N : p'.nullable = true := by
        simp [p', Tp.tConcat, Tp.isEmptyType, hpN, hQN]
      have hV1NoNull : ∀ vp ∈ d.vars.map (fun vp => (⟨vp.targetType, vp.varId, NTSeq.append vp.seq pairSfx⟩ : VarProd _ _ _ _)),
          (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false := by
        intro vp hM
        rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
        have ⟨hV0, hLe0⟩ := hDP.varsValid vp0 hM0
        have hVS := (seqValid_of_le ntT lpT pairSfx hLe0 hRestSVQ).1
        rw [(seqValid_append ntT lpT vp0.seq pairSfx hV0 hVS).2]
        exact (seqEndTp_not_null_first ntT lpT pairSfx (hDEpsNoNull (by simp [d, hEpsD]) vp0 hM0) hVS).1
      have hV1InP' : ∀ vp ∈ d.vars.map (fun vp => (⟨vp.targetType, vp.varId, NTSeq.append vp.seq pairSfx⟩ : VarProd _ _ _ _)),
          ∀ t, TokSet.mem t (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).first = true →
               TokSet.mem t p'.first = true := by
        intro vp hM t ht
        rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
        have ⟨hV0, hLe0⟩ := hDP.varsValid vp0 hM0
        have hVS := (seqValid_of_le ntT lpT pairSfx hLe0 hRestSVQ).1
        rw [(seqValid_append ntT lpT vp0.seq pairSfx hV0 hVS).2] at ht
        rw [(seqEndTp_not_null_first ntT lpT pairSfx (hDEpsNoNull (by simp [d, hEpsD]) vp0 hM0) hVS).2 t] at ht
        exact hQLeP'.first t (hLe0.first t ht)
      have hT1InP' : ∀ tp ∈ d.terms.map (fun tp => (⟨tp.tok, NTSeq.append tp.seq pairSfx⟩ : TermProd _ _ _ _ _ _)),
          TokSet.mem tp.tok p'.first = true := by
        intro tp hM
        rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
        exact hQLeP'.first tp0.tok (prodsWellTyped_term_mem_first hDP hM0)
      have ⟨hP2, hE2N, hE2NoNull, hT2DisjP', hV2DisjP', hV2Elim⟩ :=
        expandNullSeq_wellTyped nts loops ntT lpT boundIds ph minBound hNTs hNTVarsElim
          (Action.actPair e e2) rest hP'N hRestSV hRestGe
      refine ⟨prodsWellTyped_merge hP1 hP2 ?_ ?_ ?_ ?_ ?_, hE2N, ?_, ?_, ?_, ?_⟩
      · intro tp1 h1 tp2 h2 hEq
        have hIn := hT1InP' tp1 h1; rw [hEq, hT2DisjP' tp2 h2] at hIn; cases hIn
      · intro tp1 h1 vp2 h2
        cases hm : TokSet.mem tp1.tok (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first with
        | false => rfl
        | true =>
          have hNot := hV2DisjP' vp2 h2 tp1.tok hm
          rw [hT1InP' tp1 h1] at hNot; cases hNot
      · intro tp2 h2 vp1 h1
        cases hm : TokSet.mem tp2.tok (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).first with
        | false => rfl
        | true =>
          have hIn := hV1InP' vp1 h1 tp2.tok hm
          rw [hT2DisjP' tp2 h2] at hIn; cases hIn
      · intro vp1 h1 vp2 h2 t ht1 ht2
        have hIn := hV1InP' vp1 h1 t ht1
        rw [hV2DisjP' vp2 h2 t ht2] at hIn; cases hIn
      · intro vp1 h1 _ _ hN1 _
        rw [hV1NoNull vp1 h1] at hN1; cases hN1
      · intro hEps vp hM
        rcases List.mem_append.mp hM with h1 | h2
        · exact hV1NoNull vp h1
        · exact hE2NoNull hEps vp h2
      · intro tp hM
        rcases List.mem_append.mp hM with h1 | h2
        · exact hT1DisjP tp h1
        · cases hm : TokSet.mem tp.tok p.first with
          | false => rfl
          | true =>
            have hIn := mem_first_tConcat hm hNe
            rw [hT2DisjP' tp h2] at hIn; cases hIn
      · intro vp hM t ht
        rcases List.mem_append.mp hM with h1 | h2
        · exact hV1DisjP vp h1 t ht
        · cases hm : TokSet.mem t p.first with
          | false => rfl
          | true =>
            have hIn := mem_first_tConcat hm hNe
            rw [hV2DisjP' vp h2 t ht] at hIn; cases hIn
      · intro vp hM
        rcases List.mem_append.mp hM with h1 | h2
        · exact hV1Elim vp h1
        · exact hV2Elim vp h2

/-- Well-typedness & elimination invariant for `expandVars` under full unrestricted LL(1). -/
private theorem expandVars_wellTyped [Action arr]
    {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    (boundIds : List Nat) (ph : NTPred ntSig) (minBound : Nat)
    (hNTs : ∀ {r} (nid : Idx ntSig r),
      ((HList.lookup nid nts).eps.isSome = true → (ntT.get nid).nullable = true) ∧
      ((HList.lookup nid nts).eps.isSome = true →
        ∀ vp ∈ (HList.lookup nid nts).vars,
          (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) ∧
      ProdsWellTyped ntT lpT (HList.lookup nid nts).terms (HList.lookup nid nts).vars (ntT.get nid))
    (hBoundVarsNil : ∀ {r} (nid : Idx ntSig r), boundIds.contains nid.toNat = true →
      (HList.lookup nid nts).vars = [])
    (hNTVarsElim : ∀ {r} (nid : Idx ntSig r), minBound ≤ nid.toNat →
      ∀ vp ∈ (HList.lookup nid nts).vars,
        boundIds.contains vp.varId.toNat = false ∧ ph.get vp.varId = true ∧ vp.seq.consGt nid.toNat) :
    {r : Type} → (vars : List (VarProd ntSig loopSig arr r)) → {bound : Tp Tok} →
    (∀ vp ∈ vars, seqValid ntT lpT (ntT.get vp.varId) vp.seq ∧
                  TpLe (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq) bound) →
    List.Pairwise
      (fun vp1 vp2 => ∀ t,
        TokSet.mem t (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).first = true →
        TokSet.mem t (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first = true → False) vars →
    List.Pairwise
      (fun vp1 vp2 =>
        (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).nullable = true →
        (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).nullable = true → False) vars →
    (∀ vp ∈ vars, ph.get vp.varId = true) →
    (∀ vp ∈ vars, consGe minBound vp.seq) →
    let res := DGNFNorm.expandVars nts loops boundIds vars
    ProdsWellTyped ntT lpT res.1 res.2.1 bound ∧
    (∀ tp ∈ res.1, ∃ vp ∈ vars,
      TokSet.mem tp.tok (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).first = true) ∧
    (∀ vp' ∈ res.2.1, ∃ vp ∈ vars,
      TpLe (seqEndTp ntT lpT (ntT.get vp'.varId) vp'.seq)
           (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq)) ∧
    (∀ vp' ∈ res.2.1,
      boundIds.contains vp'.varId.toNat = false ∧ ph.get vp'.varId = true ∧ consGe minBound vp'.seq) ∧
    (res.2.2.isSome = true → ∃ vp ∈ vars, (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = true) ∧
    (res.2.2.isSome = true → ∀ vp' ∈ res.2.1,
      (seqEndTp ntT lpT (ntT.get vp'.varId) vp'.seq).nullable = false)
  | _, [], bound, _, _, _, _, _ => by
    simp only [DGNFNorm.expandVars]
    exact ⟨prodsWellTyped_empty ntT lpT bound,
           (fun _ h => by cases h), (fun _ h => by cases h),
           (fun _ h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | _, vp :: rest, bound, hVarsValid, hPwDisj, hPwNull, hVarsPh, hVarsGe => by
    have ⟨hVpRestDisj, hRestPwDisj⟩ := List.pairwise_cons.mp hPwDisj
    have ⟨hVpRestNull, hRestPwNull⟩ := List.pairwise_cons.mp hPwNull
    have ⟨hVpValid, hVpLe⟩ := hVarsValid vp (List.Mem.head _)
    have hVpPh := hVarsPh vp (List.Mem.head _)
    have hVpGe := hVarsGe vp (List.Mem.head _)
    have ⟨hAccP, hAccT, hAccV, hAccVElim, hAccEps, hAccEpsNoNull⟩ :=
      expandVars_wellTyped nts loops ntT lpT boundIds ph minBound hNTs hBoundVarsNil hNTVarsElim rest
        (fun vp' hm => hVarsValid vp' (List.Mem.tail _ hm))
        hRestPwDisj hRestPwNull
        (fun vp' hm => hVarsPh vp' (List.Mem.tail _ hm))
        (fun vp' hm => hVarsGe vp' (List.Mem.tail _ hm))
    unfold DGNFNorm.expandVars; dsimp only
    cases hB : boundIds.contains vp.varId.toNat with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hOne : ProdsWellTyped (Payload := Payload) ntT lpT [] [vp] bound :=
        { termsNodup := List.nodup_nil
          termsValid := fun _ h => by cases h
          varsValid := fun vp' hm => by simp only [List.mem_singleton] at hm; subst hm; exact ⟨hVpValid, hVpLe⟩
          termsVarsDisj := fun _ h => by cases h
          varsPairwiseDisj := List.pairwise_singleton _ _
          varsAtMostOneNull := List.pairwise_singleton _ _ }
      have hMerged : ProdsWellTyped ntT lpT ([] ++ (DGNFNorm.expandVars nts loops boundIds rest).1)
          ([vp] ++ (DGNFNorm.expandVars nts loops boundIds rest).2.1) bound :=
        prodsWellTyped_merge hOne hAccP
          (fun _ h => by cases h) (fun _ h => by cases h)
          (fun tp2 ht2 vp1 hv1 => by
            simp only [List.mem_singleton] at hv1; subst hv1
            rcases hAccT tp2 ht2 with ⟨vp0, hm0, hf0⟩
            cases hm : TokSet.mem tp2.tok (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).first with
            | false => rfl
            | true => exact False.elim (hVpRestDisj vp0 hm0 tp2.tok hm hf0))
          (fun vp1 hv1 vp2 hv2 t ht1 ht2 => by
            simp only [List.mem_singleton] at hv1; subst hv1
            rcases hAccV vp2 hv2 with ⟨vp0, hm0, hle0⟩
            exact hVpRestDisj vp0 hm0 t ht1 (hle0.first t ht2))
          (fun vp1 hv1 vp2 hv2 hN1 hN2 => by
            simp only [List.mem_singleton] at hv1; subst hv1
            rcases hAccV vp2 hv2 with ⟨vp0, hm0, hle0⟩
            exact hVpRestNull vp0 hm0 hN1 (hle0.null hN2))
      refine ⟨hMerged, ?_, ?_, ?_, ?_, ?_⟩
      · intro tp hM; rcases hAccT tp hM with ⟨vp0, hm0, hf0⟩; exact ⟨vp0, List.Mem.tail _ hm0, hf0⟩
      · intro vp' hM
        cases hM with
        | head => exact ⟨vp, List.Mem.head _, tpLe_refl _⟩
        | tail _ hin => rcases hAccV vp' hin with ⟨vp0, hm0, hle0⟩; exact ⟨vp0, List.Mem.tail _ hm0, hle0⟩
      · intro vp' hM
        cases hM with
        | head => exact ⟨hB, hVpPh, hVpGe⟩
        | tail _ hin => exact hAccVElim vp' hin
      · intro hE; rcases hAccEps hE with ⟨vp0, hm0, hn0⟩; exact ⟨vp0, List.Mem.tail _ hm0, hn0⟩
      · intro hE vp' hM
        cases hM with
        | head =>
          rcases hAccEps hE with ⟨vp0, hm0, hn0⟩
          cases hn : (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable with
          | false => rfl
          | true => exact False.elim (hVpRestNull vp0 hm0 hn hn0)
        | tail _ hin => exact hAccEpsNoNull hE vp' hin
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ⟨hAlphaEps, _, hAlphaProds⟩ := hNTs vp.varId
      have hAlphaVarsNil := hBoundVarsNil vp.varId hB
      let alphaDef := HList.lookup vp.varId nts
      have hNewVarsNil : (alphaDef.vars.map fun av =>
          (⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩ : VarProd _ _ _ _)) = [] := by
        simp [alphaDef, hAlphaVarsNil]
      rw [hNewVarsNil, List.nil_append]
      let endVp := seqEndTp ntT lpT (ntT.get vp.varId) vp.seq
      let newTerms := alphaDef.terms.map fun tp0 =>
        (⟨tp0.tok, NTSeq.append tp0.seq vp.seq⟩ : TermProd _ _ _ _ _ _)
      have hPNew : ProdsWellTyped ntT lpT newTerms [] endVp := by
        have hS := prodsWellTyped_append_suffix ntT lpT hAlphaProds vp.seq hVpValid (tpLe_refl endVp)
        rw [hNewVarsNil] at hS; exact hS
      have hNewInAlphaFirst : ∀ tp ∈ newTerms, TokSet.mem tp.tok (ntT.get vp.varId).first = true := by
        intro tp hM
        rcases List.mem_map.mp hM with ⟨tp0, hM0, rfl⟩
        exact prodsWellTyped_term_mem_first hAlphaProds hM0
      let nullTriple := match alphaDef.eps with
        | none => ([], [], none)
        | some epsAct => DGNFNorm.expandNullSeq nts loops epsAct vp.seq
      have hVpBundle :
          ProdsWellTyped ntT lpT (newTerms ++ nullTriple.1) nullTriple.2.1 endVp ∧
          (nullTriple.2.2.isSome = true → endVp.nullable = true) ∧
          (nullTriple.2.2.isSome = true → ∀ vp' ∈ nullTriple.2.1,
            (seqEndTp ntT lpT (ntT.get vp'.varId) vp'.seq).nullable = false) ∧
          (∀ vp' ∈ nullTriple.2.1,
            boundIds.contains vp'.varId.toNat = false ∧ ph.get vp'.varId = true ∧ consGe minBound vp'.seq) := by
        dsimp only [nullTriple]
        cases hAE : alphaDef.eps with
        | none =>
          rw [List.append_nil]
          exact ⟨hPNew, (fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
        | some epsAct =>
          have hAlphaNull : (ntT.get vp.varId).nullable = true := hAlphaEps (by simp [alphaDef, hAE])
          have ⟨hPN, hNEps, hNEpsNoNull, hNTDisj, hNVDisj, hNVElim⟩ :=
            expandNullSeq_wellTyped nts loops ntT lpT boundIds ph minBound hNTs hNTVarsElim
              epsAct vp.seq hAlphaNull hVpValid hVpGe
          refine ⟨?_, hNEps, hNEpsNoNull, hNVElim⟩
          have hM := prodsWellTyped_merge hPNew hPN
            (fun tp1 h1 tp2 h2 hEq => by
              have hIn := hNewInAlphaFirst tp1 h1; rw [hEq, hNTDisj tp2 h2] at hIn; cases hIn)
            (fun tp1 h1 vp2 h2 => by
              cases hm : TokSet.mem tp1.tok (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first with
              | false => rfl
              | true =>
                have hNot := hNVDisj vp2 h2 tp1.tok hm
                rw [hNewInAlphaFirst tp1 h1] at hNot; cases hNot)
            (fun _ _ _ h => by cases h)
            (fun _ h => by cases h)
            (fun _ h => by cases h)
          simpa using hM
      rcases hVpBundle with ⟨hPB, hBEps, hBEpsNoNull, hBVElim⟩
      have hPB_bound := prodsWellTyped_mono_bound hVpLe hPB
      have hAllMerged : ProdsWellTyped ntT lpT
          ((newTerms ++ nullTriple.1) ++ (DGNFNorm.expandVars nts loops boundIds rest).1)
          (nullTriple.2.1 ++ (DGNFNorm.expandVars nts loops boundIds rest).2.1) bound :=
        prodsWellTyped_merge hPB_bound hAccP
          (fun tp1 h1 tp2 h2 hEq => by
            rcases hAccT tp2 h2 with ⟨vp0, hm0, hf0⟩
            rw [← hEq] at hf0
            exact hVpRestDisj vp0 hm0 tp1.tok (prodsWellTyped_term_mem_first hPB h1) hf0)
          (fun tp1 h1 vp2 h2 => by
            rcases hAccV vp2 h2 with ⟨vp0, hm0, hle0⟩
            cases hm : TokSet.mem tp1.tok (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first with
            | false => rfl
            | true =>
              exact False.elim (hVpRestDisj vp0 hm0 tp1.tok (prodsWellTyped_term_mem_first hPB h1) (hle0.first _ hm)))
          (fun tp2 h2 vp1 h1 => by
            rcases hAccT tp2 h2 with ⟨vp0, hm0, hf0⟩
            cases hm : TokSet.mem tp2.tok (seqEndTp ntT lpT (ntT.get vp1.varId) vp1.seq).first with
            | false => rfl
            | true =>
              exact False.elim (hVpRestDisj vp0 hm0 tp2.tok (prodsWellTyped_var_end_first_sub hPB h1 hm) hf0))
          (fun vp1 h1 vp2 h2 t ht1 ht2 => by
            rcases hAccV vp2 h2 with ⟨vp0, hm0, hle0⟩
            exact hVpRestDisj vp0 hm0 t (prodsWellTyped_var_end_first_sub hPB h1 ht1) (hle0.first t ht2))
          (fun vp1 h1 vp2 h2 hN1 hN2 => by
            rcases hAccV vp2 h2 with ⟨vp0, hm0, hle0⟩
            exact hVpRestNull vp0 hm0 ((hPB.varsValid vp1 h1).2.null hN1) (hle0.null hN2))
      refine ⟨hAllMerged, ?_, ?_, ?_, ?_, ?_⟩
      · intro tp hM
        rcases List.mem_append.mp hM with h1 | h2
        · exact ⟨vp, List.Mem.head _, prodsWellTyped_term_mem_first hPB h1⟩
        · rcases hAccT tp h2 with ⟨vp0, hm0, hf0⟩; exact ⟨vp0, List.Mem.tail _ hm0, hf0⟩
      · intro vp' hM
        rcases List.mem_append.mp hM with h1 | h2
        · exact ⟨vp, List.Mem.head _, (hPB.varsValid vp' h1).2⟩
        · rcases hAccV vp' h2 with ⟨vp0, hm0, hle0⟩; exact ⟨vp0, List.Mem.tail _ hm0, hle0⟩
      · intro vp' hM
        rcases List.mem_append.mp hM with h1 | h2
        · exact hBVElim vp' h1
        · exact hAccVElim vp' h2
      · intro hE
        rcases (option_orElse_isSome _ _).mp hE with h1 | h2
        · exact ⟨vp, List.Mem.head _, hBEps h1⟩
        · rcases hAccEps h2 with ⟨vp0, hm0, hn0⟩; exact ⟨vp0, List.Mem.tail _ hm0, hn0⟩
      · intro hE vp' hM
        rcases (option_orElse_isSome _ _).mp hE with h1 | h2
        · rcases List.mem_append.mp hM with hv1 | hv2
          · exact hBEpsNoNull h1 vp' hv1
          · rcases hAccV vp' hv2 with ⟨vp0, hm0, hle0⟩
            cases hn : (seqEndTp ntT lpT (ntT.get vp'.varId) vp'.seq).nullable with
            | false => rfl
            | true => exact False.elim (hVpRestNull vp0 hm0 (hBEps h1) (hle0.null hn))
        · rcases List.mem_append.mp hM with hv1 | hv2
          · rcases hAccEps h2 with ⟨vp0, hm0, hn0⟩
            cases hn : (seqEndTp ntT lpT (ntT.get vp'.varId) vp'.seq).nullable with
            | false => rfl
            | true => exact False.elim (hVpRestNull vp0 hm0 ((hPB.varsValid vp' hv1).2.null hn) hn0)
          · exact hAccEpsNoNull h2 vp' hv2

private theorem substNTDef_wellTyped [Action arr]
    {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    (boundIds : List Nat) (ph : NTPred ntSig) (minBound : Nat)
    (hNTs : ∀ {r} (nid : Idx ntSig r),
      ((HList.lookup nid nts).eps.isSome = true → (ntT.get nid).nullable = true) ∧
      ((HList.lookup nid nts).eps.isSome = true →
        ∀ vp ∈ (HList.lookup nid nts).vars,
          (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) ∧
      ProdsWellTyped ntT lpT (HList.lookup nid nts).terms (HList.lookup nid nts).vars (ntT.get nid))
    (hBoundVarsNil : ∀ {r} (nid : Idx ntSig r), boundIds.contains nid.toNat = true →
      (HList.lookup nid nts).vars = [])
    (hNTVarsElim : ∀ {r} (nid : Idx ntSig r), minBound ≤ nid.toNat →
      ∀ vp ∈ (HList.lookup nid nts).vars,
        boundIds.contains vp.varId.toNat = false ∧ ph.get vp.varId = true ∧ vp.seq.consGt nid.toNat)
    {r : Type} (d : OpenNTDef ntSig loopSig arr Tok Payload r) (bound : Tp Tok)
    (hEps : d.eps.isSome = true → bound.nullable = true)
    (hEpsNoNull : d.eps.isSome = true → ∀ vp ∈ d.vars,
      (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false)
    (hP : ProdsWellTyped ntT lpT d.terms d.vars bound)
    (hVarsPh : ∀ vp ∈ d.vars, ph.get vp.varId = true)
    (hVarsGe : ∀ vp ∈ d.vars, consGe minBound vp.seq) :
    let d' := DGNFNorm.substNTDef nts loops boundIds d
    (d'.eps.isSome = true → bound.nullable = true) ∧
    (d'.eps.isSome = true → ∀ vp ∈ d'.vars,
      (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) ∧
    ProdsWellTyped ntT lpT d'.terms d'.vars bound ∧
    (∀ vp ∈ d'.vars, boundIds.contains vp.varId.toNat = false ∧ ph.get vp.varId = true ∧ consGe minBound vp.seq) ∧
    (d.vars = [] → d'.vars = []) := by
  have ⟨hExP, hExT, hExV, hExVElim, hExEps, hExEpsNoNull⟩ :=
    expandVars_wellTyped nts loops ntT lpT boundIds ph minBound hNTs hBoundVarsNil hNTVarsElim
      d.vars hP.varsValid hP.varsPairwiseDisj hP.varsAtMostOneNull hVarsPh hVarsGe
  dsimp only [DGNFNorm.substNTDef]
  refine ⟨fun hE => ?_, fun hE vp hM => ?_, ?_, hExVElim, fun hNil => by simp [hNil, DGNFNorm.expandVars]⟩
  · rcases (option_orElse_isSome _ _).mp hE with h1 | h2
    · exact hEps h1
    · rcases hExEps h2 with ⟨vp0, hm0, hn0⟩
      exact (hP.varsValid vp0 hm0).2.null hn0
  · rcases (option_orElse_isSome _ _).mp hE with h1 | h2
    · rcases hExV vp hM with ⟨vp0, hm0, hle0⟩
      cases hn : (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable with
      | false => rfl
      | true =>
        have h0 := hle0.null hn
        rw [hEpsNoNull h1 vp0 hm0] at h0; cases h0
    · exact hExEpsNoNull h2 vp hM
  · have hTOnly : ProdsWellTyped ntT lpT d.terms [] bound :=
      { termsNodup := hP.termsNodup
        termsValid := hP.termsValid
        varsValid := fun _ h => by cases h
        termsVarsDisj := fun _ _ _ h => by cases h
        varsPairwiseDisj := List.Pairwise.nil
        varsAtMostOneNull := List.Pairwise.nil }
    have hM := prodsWellTyped_merge hTOnly hExP
      (fun tp1 h1 tp2 h2 hEq => by
        rcases hExT tp2 h2 with ⟨vp0, hm0, hf0⟩
        rw [← hEq, hP.termsVarsDisj tp1 h1 vp0 hm0] at hf0; cases hf0)
      (fun tp1 h1 vp2 h2 => by
        rcases hExV vp2 h2 with ⟨vp0, hm0, hle0⟩
        cases hm : TokSet.mem tp1.tok (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first with
        | false => rfl
        | true =>
          have h0 := hle0.first tp1.tok hm
          rw [hP.termsVarsDisj tp1 h1 vp0 hm0] at h0; cases h0)
      (fun _ _ _ h => by cases h)
      (fun _ h => by cases h)
      (fun _ h => by cases h)
    simpa using hM

private theorem substLoopDef_wellTyped [Action arr]
    {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (ntT : NTTypeMap Tok ntSig) (lpT : LoopTypeMap Tok loopSig)
    (boundIds : List Nat) (ph : NTPred ntSig)
    (hNTs : ∀ {r} (nid : Idx ntSig r),
      ((HList.lookup nid nts).eps.isSome = true → (ntT.get nid).nullable = true) ∧
      ((HList.lookup nid nts).eps.isSome = true →
        ∀ vp ∈ (HList.lookup nid nts).vars,
          (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) ∧
      ProdsWellTyped ntT lpT (HList.lookup nid nts).terms (HList.lookup nid nts).vars (ntT.get nid))
    (hBoundVarsNil : ∀ {r} (nid : Idx ntSig r), boundIds.contains nid.toNat = true →
      (HList.lookup nid nts).vars = [])
    (hAllNTVarsElim : ∀ {r} (nid : Idx ntSig r) (vp : VarProd ntSig loopSig arr r),
      vp ∈ (HList.lookup nid nts).vars →
      boundIds.contains vp.varId.toNat = false ∧ ph.get vp.varId = true ∧ vp.seq.consGt nid.toNat)
    {acc : Type} (d : OpenLoopDef ntSig loopSig arr Tok Payload acc) (bound : Tp Tok)
    (hP : ProdsWellTyped ntT lpT d.terms d.vars bound)
    (hVarsPh : ∀ vp ∈ d.vars, ph.get vp.varId = true) :
    let d' := DGNFNorm.substLoopDef nts loops boundIds d
    ProdsWellTyped ntT lpT d'.terms d'.vars bound ∧
    (∀ vp ∈ d'.vars, boundIds.contains vp.varId.toNat = false ∧ ph.get vp.varId = true) := by
  have ⟨hExP, hExT, hExV, hExVElim, _, _⟩ :=
    expandVars_wellTyped nts loops ntT lpT boundIds ph 0 hNTs hBoundVarsNil
      (fun nid _ vp hM => hAllNTVarsElim nid vp hM)
      d.vars hP.varsValid hP.varsPairwiseDisj hP.varsAtMostOneNull hVarsPh
      (fun vp _ => consGe_zero vp.seq)
  dsimp only [DGNFNorm.substLoopDef]
  refine ⟨?_, fun vp hM => ⟨(hExVElim vp hM).1, (hExVElim vp hM).2.1⟩⟩
  have hTOnly : ProdsWellTyped ntT lpT d.terms [] bound :=
    { termsNodup := hP.termsNodup
      termsValid := hP.termsValid
      varsValid := fun _ h => by cases h
      termsVarsDisj := fun _ _ _ h => by cases h
      varsPairwiseDisj := List.Pairwise.nil
      varsAtMostOneNull := List.Pairwise.nil }
  have hM := prodsWellTyped_merge hTOnly hExP
    (fun tp1 h1 tp2 h2 hEq => by
      rcases hExT tp2 h2 with ⟨vp0, hm0, hf0⟩
      rw [← hEq, hP.termsVarsDisj tp1 h1 vp0 hm0] at hf0; cases hf0)
    (fun tp1 h1 vp2 h2 => by
      rcases hExV vp2 h2 with ⟨vp0, hm0, hle0⟩
      cases hm : TokSet.mem tp1.tok (seqEndTp ntT lpT (ntT.get vp2.varId) vp2.seq).first with
      | false => rfl
      | true =>
        have h0 := hle0.first tp1.tok hm
        rw [hP.termsVarsDisj tp1 h1 vp0 hm0] at h0; cases h0)
    (fun _ _ _ h => by cases h)
    (fun _ h => by cases h)
    (fun _ h => by cases h)
  simpa using hM

private theorem idx_toNat_lt_length {sig : List Type} :
    {r : Type} → (i : Idx sig r) → i.toNat < sig.length
  | _, .here => Nat.zero_lt_succ _
  | _, .there i' => Nat.succ_lt_succ (idx_toNat_lt_length i')

/-- Right-to-left invariant for `DGNFNorm.elimNTsAux`: after processing indices `≥ k`
    (where `ShiftRen k f` and `sub.length + k = fullSig.length`), every NT stays well-typed,
    every NT with `nid.toNat ≥ k` has all `boundIds` eliminated, and `vars = []` is preserved. -/
private theorem elimNTsAux_typed [Action arr]
    {fullSig loopSig : List Type}
    (boundIds : List Nat) (ph : NTPred fullSig)
    (ntT : NTTypeMap Tok fullSig) (lpT : LoopTypeMap Tok loopSig)
    (loops : HList (OpenLoopDef fullSig loopSig arr Tok Payload) loopSig)
    (cur : HList (OpenNTDef fullSig loopSig arr Tok Payload) fullSig)
    (hCurTyped : ∀ {r} (nid : Idx fullSig r),
      ((HList.lookup nid cur).eps.isSome = true → (ntT.get nid).nullable = true) ∧
      ((HList.lookup nid cur).eps.isSome = true →
        ∀ vp ∈ (HList.lookup nid cur).vars,
          (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) ∧
      ProdsWellTyped ntT lpT (HList.lookup nid cur).terms (HList.lookup nid cur).vars (ntT.get nid))
    (hCurPh : ∀ {r} (nid : Idx fullSig r) (vp : VarProd fullSig loopSig arr r),
      vp ∈ (HList.lookup nid cur).vars → ph.get vp.varId = true)
    (hCurDag : ∀ {r} (nid : Idx fullSig r) (vp : VarProd fullSig loopSig arr r),
      vp ∈ (HList.lookup nid cur).vars → vp.seq.consGt nid.toNat)
    (hCurBoundNil : ∀ {r} (nid : Idx fullSig r), boundIds.contains nid.toNat = true →
      (HList.lookup nid cur).vars = []) :
    {sub : List Type} → (k : Nat) → (f : Ren sub fullSig) →
    ShiftRen k f → sub.length + k = fullSig.length →
    let nts' := DGNFNorm.elimNTsAux boundIds loops cur f
    (∀ {r} (nid : Idx fullSig r),
      ((HList.lookup nid nts').eps.isSome = true → (ntT.get nid).nullable = true) ∧
      ((HList.lookup nid nts').eps.isSome = true →
        ∀ vp ∈ (HList.lookup nid nts').vars,
          (seqEndTp ntT lpT (ntT.get vp.varId) vp.seq).nullable = false) ∧
      ProdsWellTyped ntT lpT (HList.lookup nid nts').terms (HList.lookup nid nts').vars (ntT.get nid)) ∧
    (∀ {r} (nid : Idx fullSig r) (vp : VarProd fullSig loopSig arr r),
      vp ∈ (HList.lookup nid nts').vars → ph.get vp.varId = true) ∧
    (∀ {r} (nid : Idx fullSig r) (vp : VarProd fullSig loopSig arr r),
      vp ∈ (HList.lookup nid nts').vars → vp.seq.consGt nid.toNat) ∧
    (∀ {r} (nid : Idx fullSig r), k ≤ nid.toNat →
      ∀ vp ∈ (HList.lookup nid nts').vars, boundIds.contains vp.varId.toNat = false) ∧
    (∀ {r} (nid : Idx fullSig r), (HList.lookup nid cur).vars = [] → (HList.lookup nid nts').vars = [])
  | [], k, _, _, hLen => by
    simp only [DGNFNorm.elimNTsAux]
    refine ⟨hCurTyped, hCurPh, hCurDag, fun nid hGe => ?_, fun _ h => h⟩
    have hLt := idx_toNat_lt_length nid
    simp only [List.length_nil, Nat.zero_add] at hLen
    omega
  | _ :: sub', k, f, hSh, hLen => by
    have hSh' : ShiftRen (k + 1) (fun i => f (.there i)) := fun i => by
      dsimp only; have := hSh (.there i); simp only [Idx.toNat] at this; omega
    have hLen' : sub'.length + (k + 1) = fullSig.length := by
      simp only [List.length_cons] at hLen; omega
    have ⟨hT', hPh', hDag', hElim', hNil'⟩ :=
      elimNTsAux_typed boundIds ph ntT lpT loops cur hCurTyped hCurPh hCurDag hCurBoundNil
        (k + 1) (fun i => f (.there i)) hSh' hLen'
    let cur' := DGNFNorm.elimNTsAux boundIds loops cur (fun i => f (.there i))
    let target := f .here
    have hTargetNat : target.toNat = k := by
      have := hSh .here; simp only [Idx.toNat, Nat.zero_add] at this; exact this
    have hBoundNil' : ∀ {r} (nid : Idx fullSig r), boundIds.contains nid.toNat = true →
        (HList.lookup nid cur').vars = [] :=
      fun nid hB => hNil' nid (hCurBoundNil nid hB)
    have hSub := substNTDef_wellTyped cur' loops ntT lpT boundIds ph (k + 1) hT' hBoundNil'
      (fun nid hGe vp hM => ⟨hElim' nid hGe vp hM, hPh' nid vp hM, hDag' nid vp hM⟩)
      (HList.lookup target cur') (ntT.get target)
      (hT' target).1 (hT' target).2.1 (hT' target).2.2
      (hPh' target)
      (fun vp hM => consGe_of_consGt vp.seq (hTargetNat ▸ hDag' target vp hM))
    rcases hSub with ⟨hSubE, hSubEN, hSubP, hSubV, hSubNil⟩
    unfold DGNFNorm.elimNTsAux; dsimp only
    refine ⟨fun nid => ?_, fun nid vp hM => ?_, fun nid vp hM => ?_, fun nid hGe vp hM => ?_, fun nid hNil => ?_⟩
    · by_cases hEq : nid.toNat = target.toNat
      · rcases idx_toNat_eq nid target hEq with ⟨rfl, rfl⟩
        rw [lookup_hupdate_same]; exact ⟨hSubE, hSubEN, hSubP⟩
      · rw [lookup_hupdate_ne target nid (Ne.symm hEq)]; exact hT' nid
    · by_cases hEq : nid.toNat = target.toNat
      · rcases idx_toNat_eq nid target hEq with ⟨rfl, rfl⟩
        rw [lookup_hupdate_same] at hM; exact (hSubV vp hM).2.1
      · rw [lookup_hupdate_ne target nid (Ne.symm hEq)] at hM; exact hPh' nid vp hM
    · by_cases hEq : nid.toNat = target.toNat
      · rcases idx_toNat_eq nid target hEq with ⟨rfl, rfl⟩
        rw [lookup_hupdate_same] at hM
        rw [hTargetNat]; exact consGt_of_consGe_succ vp.seq (hSubV vp hM).2.2
      · rw [lookup_hupdate_ne target nid (Ne.symm hEq)] at hM; exact hDag' nid vp hM
    · by_cases hEq : nid.toNat = target.toNat
      · rcases idx_toNat_eq nid target hEq with ⟨rfl, rfl⟩
        rw [lookup_hupdate_same] at hM; exact (hSubV vp hM).1
      · rw [lookup_hupdate_ne target nid (Ne.symm hEq)] at hM
        exact hElim' nid (by omega) vp hM
    · by_cases hEq : nid.toNat = target.toNat
      · rcases idx_toNat_eq nid target hEq with ⟨rfl, rfl⟩
        rw [lookup_hupdate_same]; exact hSubNil (hNil' target hNil)
      · rw [lookup_hupdate_ne target nid (Ne.symm hEq)]; exact hNil' nid hNil

-- ---------------------------------------------------------------------------
-- 5. Typed Normalization Invariant (`norm_typed`)
-- ---------------------------------------------------------------------------

def EnvTyped (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig)
    {ctx : List Type} (Γ : CtxTp Tok ctx) (env : NormEnv st.ntSig ctx) : Prop :=
  ∀ {α : Type} (i : Idx ctx α),
    match HList.lookup i env with
    | .envFix alpha =>
        ph.get alpha = true ∧
        TpEquiv (ntT.get alpha) (CtxTp.lookup i Γ) ∧
        (CtxTp.lookup i Γ).guarded = false
    | .envLet nid =>
        ph.get nid = false ∧
        TpEquiv (ntT.get nid) (CtxTp.lookup i Γ) ∧
        ((CtxTp.lookup i Γ).guarded = true → (HList.lookup nid st.nts).vars = [])

structure NormTypedPostData
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    {α : Type} (tp : Tp Tok)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α))
    (k : Nat) (ph' : NTPred res.st.ntSig)
    (ntT' : NTTypeMap Tok res.st.ntSig) (lpT' : LoopTypeMap Tok res.st.loopSig) : Prop where
  hShift          : ShiftRen k res.ren
  hTyped          : StateTyped res.st ph' ntT' lpT'
  phPres          : ∀ {r} (nid : Idx st.ntSig r), ph'.get (res.ren nid) = ph.get nid
  phFresh         : ∀ {r} (nid : Idx res.st.ntSig r), ph'.get nid = true → ∃ old : Idx st.ntSig r, res.ren old = nid
  ntTpPres        : ∀ {r} (nid : Idx st.ntSig r), TpEquiv (ntT'.get (res.ren nid)) (ntT.get nid)
  ntVarsEmptyPres : ∀ {r} (nid : Idx st.ntSig r),
    (HList.lookup nid st.nts).vars = [] → (HList.lookup (res.ren nid) res.st.nts).vars = []
  valNotPh        : ph'.get res.val = false
  valTpEquiv      : TpEquiv (ntT'.get res.val) tp
  valGuarded      : tp.guarded = true → (HList.lookup res.val res.st.nts).vars = []

def NormTypedPost
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    {α : Type} (tp : Tp Tok)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)) : Prop :=
  ∃ (k : Nat) (ph' : NTPred res.st.ntSig)
    (ntT' : NTTypeMap Tok res.st.ntSig) (lpT' : LoopTypeMap Tok res.st.loopSig),
    NormTypedPostData st ph ntT lpT tp res k ph' ntT' lpT'

structure NormRecTypedPostData
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    {recs : List Type} (tps : CtxTp Tok recs)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs))
    (k : Nat) (ph' : NTPred res.st.ntSig)
    (ntT' : NTTypeMap Tok res.st.ntSig) (lpT' : LoopTypeMap Tok res.st.loopSig) : Prop where
  hShift          : ShiftRen k res.ren
  hTyped          : StateTyped res.st ph' ntT' lpT'
  phPres          : ∀ {r} (nid : Idx st.ntSig r), ph'.get (res.ren nid) = ph.get nid
  phFresh         : ∀ {r} (nid : Idx res.st.ntSig r), ph'.get nid = true → ∃ old : Idx st.ntSig r, res.ren old = nid
  ntTpPres        : ∀ {r} (nid : Idx st.ntSig r), TpEquiv (ntT'.get (res.ren nid)) (ntT.get nid)
  ntVarsEmptyPres : ∀ {r} (nid : Idx st.ntSig r),
    (HList.lookup nid st.nts).vars = [] → (HList.lookup (res.ren nid) res.st.nts).vars = []
  valNotPh        : ∀ {α} (i : Idx recs α), ph'.get (HList.lookup i res.val) = false
  valTpEquiv      : ∀ {α} (i : Idx recs α), TpEquiv (ntT'.get (HList.lookup i res.val)) (CtxTp.lookup i tps)
  valGuarded      : ∀ {α} (i : Idx recs α), (CtxTp.lookup i tps).guarded = true →
    (HList.lookup (HList.lookup i res.val) res.st.nts).vars = []

def NormRecTypedPost
    (st : OpenState arr Tok Payload) (ph : NTPred st.ntSig)
    (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    {recs : List Type} (tps : CtxTp Tok recs)
    (res : NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs)) : Prop :=
  ∃ (k : Nat) (ph' : NTPred res.st.ntSig)
    (ntT' : NTTypeMap Tok res.st.ntSig) (lpT' : LoopTypeMap Tok res.st.loopSig),
    NormRecTypedPostData st ph ntT lpT tps res k ph' ntT' lpT'

private theorem envTyped_lift
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    {ctx : List Type} {Γ : CtxTp Tok ctx} {env : NormEnv st.ntSig ctx}
    {α : Type} {tp : Tp Tok}
    {res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)}
    {k : Nat} {ph' : NTPred res.st.ntSig}
    {ntT' : NTTypeMap Tok res.st.ntSig} {lpT' : LoopTypeMap Tok res.st.loopSig}
    (hEnv : EnvTyped st ph ntT Γ env)
    (hPost : NormTypedPostData st ph ntT lpT tp res k ph' ntT' lpT') :
    EnvTyped res.st ph' ntT' Γ (HList.map (EnvBind.rename res.ren) env) := by
  intro β idx
  rw [lookup_hlist_map]
  have hI := hEnv idx
  cases hLk : HList.lookup idx env with
  | envFix alpha =>
    rw [hLk] at hI
    exact ⟨(hPost.phPres alpha).trans hI.1, tpEquiv_trans (hPost.ntTpPres alpha) hI.2.1, hI.2.2⟩
  | envLet nid =>
    rw [hLk] at hI
    exact ⟨(hPost.phPres nid).trans hI.1, tpEquiv_trans (hPost.ntTpPres nid) hI.2.1,
           fun hG => hPost.ntVarsEmptyPres nid (hI.2.2 hG)⟩

-- `allocNTTypeMap` for `allocPlaceholders`

private def allocNTTypeMap (st : OpenState arr Tok Payload) (ntT : NTTypeMap Tok st.ntSig) :
    {recs : List Type} → CtxTp Tok recs → NTTypeMap Tok (DGNFNorm.allocPlaceholders st recs).st.ntSig
  | [], .nil => ntT
  | α :: _, .cons tp tps =>
    allocNTTypeMap (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st (ntT.weaken tp) tps

omit [DecidableEq Tok] in
private theorem allocNTTypeMap_ren (st : OpenState arr Tok Payload) (ntT : NTTypeMap Tok st.ntSig) :
    {recs : List Type} → (tps : CtxTp Tok recs) → {r : Type} → (nid : Idx st.ntSig r) →
    (allocNTTypeMap st ntT tps).get ((DGNFNorm.allocPlaceholders st recs).ren nid) = ntT.get nid
  | [], .nil, _, _ => rfl
  | α :: _, .cons tp tps, _, nid => by
    simp only [allocNTTypeMap, DGNFNorm.allocPlaceholders, Ren.comp]
    exact allocNTTypeMap_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (ntT.weaken tp) tps (.there nid)

omit [DecidableEq Tok] in
private theorem allocNTTypeMap_val (st : OpenState arr Tok Payload) (ntT : NTTypeMap Tok st.ntSig) :
    {recs : List Type} → (tps : CtxTp Tok recs) → {α : Type} → (i : Idx recs α) →
    (allocNTTypeMap st ntT tps).get (HList.lookup i (DGNFNorm.allocPlaceholders st recs).val) =
    CtxTp.lookup i tps
  | α :: _, .cons tp tps, _, .here => by
    simp only [allocNTTypeMap, DGNFNorm.allocPlaceholders, lookup_here, CtxTp.lookup]
    exact allocNTTypeMap_ren (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (ntT.weaken tp) tps .here
  | α :: _, .cons tp tps, _, .there i' => by
    simp only [allocNTTypeMap, DGNFNorm.allocPlaceholders, lookup_there, CtxTp.lookup]
    exact allocNTTypeMap_val (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st
      (ntT.weaken tp) tps i'

private def allocLoopTypeMap (st : OpenState arr Tok Payload) (lpT : LoopTypeMap Tok st.loopSig) :
    (recs : List Type) → LoopTypeMap Tok (DGNFNorm.allocPlaceholders st recs).st.loopSig
  | [] => lpT
  | α :: rest =>
    allocLoopTypeMap (DGNFNorm.freshNT st (OpenNTDef.empty (r := α))).st lpT rest

private theorem allocPlaceholders_stateTyped
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ph ntT lpT) :
    {recs : List Type} → (tps : CtxTp Tok recs) →
    StateTyped (DGNFNorm.allocPlaceholders st recs).st
      (allocPh st ph recs) (allocNTTypeMap st ntT tps) (allocLoopTypeMap st lpT recs)
  | [], .nil => hSt
  | α :: _, .cons tp tps => by
    simp only [DGNFNorm.allocPlaceholders, allocPh, allocNTTypeMap, allocLoopTypeMap]
    have hStep := freshNT_stateTyped st ph ntT lpT hSt (OpenNTDef.empty (r := α)) true tp
      (fun h => by simp [OpenNTDef.empty] at h) (fun h => by simp [OpenNTDef.empty] at h)
      (prodsWellTyped_empty ntT lpT tp) (fun _ h => by cases h)
    exact allocPlaceholders_stateTyped hStep tps

/-- Reusable monotonic typed state-extension invariant from `(st, ph, ntT, lpT)` to
    `(st', ph', ntT', lpT')`, mirroring `StateExt` in `NormPost.lean`. -/
private structure TypedStateExt
    (st st' : OpenState arr Tok Payload)
    (ph : NTPred st.ntSig) (ntT : NTTypeMap Tok st.ntSig) (lpT : LoopTypeMap Tok st.loopSig)
    (ph' : NTPred st'.ntSig) (ntT' : NTTypeMap Tok st'.ntSig) (lpT' : LoopTypeMap Tok st'.loopSig)
    (k : Nat) (ren : Ren st.ntSig st'.ntSig) : Prop where
  hShift          : ShiftRen k ren
  hTyped          : StateTyped st' ph' ntT' lpT'
  phPres          : ∀ {r} (nid : Idx st.ntSig r), ph'.get (ren nid) = ph.get nid
  phFresh         : ∀ {r} (nid : Idx st'.ntSig r), ph'.get nid = true → ∃ old : Idx st.ntSig r, ren old = nid
  ntTpPres        : ∀ {r} (nid : Idx st.ntSig r), TpEquiv (ntT'.get (ren nid)) (ntT.get nid)
  ntVarsEmptyPres : ∀ {r} (nid : Idx st.ntSig r),
    (HList.lookup nid st.nts).vars = [] → (HList.lookup (ren nid) st'.nts).vars = []

private theorem TypedStateExt.refl
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ph ntT lpT) :
    TypedStateExt st st ph ntT lpT ph ntT lpT 0 Ren.id :=
  ⟨shiftRen_id, hSt, fun _ => rfl, fun nid _ => ⟨nid, rfl⟩, fun _ => tpEquiv_refl _, fun _ h => h⟩

private theorem TypedStateExt.comp
    {st st1 st2 : OpenState arr Tok Payload}
    {ph : NTPred st.ntSig} {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    {ph1 : NTPred st1.ntSig} {ntT1 : NTTypeMap Tok st1.ntSig} {lpT1 : LoopTypeMap Tok st1.loopSig}
    {ph2 : NTPred st2.ntSig} {ntT2 : NTTypeMap Tok st2.ntSig} {lpT2 : LoopTypeMap Tok st2.loopSig}
    {k1 k2 : Nat} {ren1 : Ren st.ntSig st1.ntSig} {ren2 : Ren st1.ntSig st2.ntSig}
    (e1 : TypedStateExt st st1 ph ntT lpT ph1 ntT1 lpT1 k1 ren1)
    (e2 : TypedStateExt st1 st2 ph1 ntT1 lpT1 ph2 ntT2 lpT2 k2 ren2) :
    TypedStateExt st st2 ph ntT lpT ph2 ntT2 lpT2 (k1 + k2) (Ren.comp ren2 ren1) :=
  ⟨shiftRen_comp e1.hShift e2.hShift, e2.hTyped,
   fun nid => (e2.phPres (ren1 nid)).trans (e1.phPres nid),
   fun nid hP => by
     rcases e2.phFresh nid hP with ⟨old1, rfl⟩
     have hP1 : ph1.get old1 = true := (e2.phPres old1).symm.trans hP
     rcases e1.phFresh old1 hP1 with ⟨old0, rfl⟩
     exact ⟨old0, rfl⟩,
   fun nid => tpEquiv_trans (e2.ntTpPres (ren1 nid)) (e1.ntTpPres nid),
   fun nid hE => e2.ntVarsEmptyPres (ren1 nid) (e1.ntVarsEmptyPres nid hE)⟩

private theorem TypedStateExt.thenFreshLoop
    {st stMid : OpenState arr Tok Payload}
    {ph : NTPred st.ntSig} {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    {phMid : NTPred stMid.ntSig} {ntTMid : NTTypeMap Tok stMid.ntSig} {lpTMid : LoopTypeMap Tok stMid.loopSig}
    {k : Nat} {ren : Ren st.ntSig stMid.ntSig}
    (ext : TypedStateExt st stMid ph ntT lpT phMid ntTMid lpTMid k ren) {acc : Type}
    (defLoop : OpenLoopDef stMid.ntSig stMid.loopSig arr Tok Payload acc) (tpB : Tp Tok)
    (hProds : ProdsWellTyped ntTMid lpTMid defLoop.terms defLoop.vars tpB)
    (hVarsPh : ∀ vp ∈ defLoop.vars, phMid.get vp.varId = true) :
    TypedStateExt st (freshLoopState stMid defLoop) ph ntT lpT phMid ntTMid (lpTMid.weaken tpB) k ren :=
  ⟨ext.hShift, freshLoop_stateTyped stMid phMid ntTMid lpTMid ext.hTyped defLoop tpB hProds hVarsPh,
   ext.phPres, ext.phFresh, ext.ntTpPres,
   fun nid hE => freshLoop_ntVarsEmpty_pres stMid defLoop (ren nid) (ext.ntVarsEmptyPres nid hE)⟩

private theorem NormTypedPostData.toTypedExt
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    {α : Type} {tp : Tp Tok}
    {res : NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)}
    {k : Nat} {ph' : NTPred res.st.ntSig}
    {ntT' : NTTypeMap Tok res.st.ntSig} {lpT' : LoopTypeMap Tok res.st.loopSig}
    (h : NormTypedPostData st ph ntT lpT tp res k ph' ntT' lpT') :
    TypedStateExt st res.st ph ntT lpT ph' ntT' lpT' k res.ren :=
  ⟨h.hShift, h.hTyped, h.phPres, h.phFresh, h.ntTpPres, h.ntVarsEmptyPres⟩

/-- Assemble a `NormTypedPost` for any `TypedStateExt` followed by `DGNFNorm.freshNT`. -/
private theorem TypedStateExt.mkFreshNT
    {st stMid : OpenState arr Tok Payload}
    {ph : NTPred st.ntSig} {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    {phMid : NTPred stMid.ntSig} {ntTMid : NTTypeMap Tok stMid.ntSig} {lpTMid : LoopTypeMap Tok stMid.loopSig}
    {k : Nat} {ren : Ren st.ntSig stMid.ntSig}
    (ext : TypedStateExt st stMid ph ntT lpT phMid ntTMid lpTMid k ren)
    {α : Type} (defNew : OpenNTDef stMid.ntSig stMid.loopSig arr Tok Payload α) (tp : Tp Tok)
    (hEps : defNew.eps.isSome = true → tp.nullable = true)
    (hEpsNoNull : defNew.eps.isSome = true → ∀ vp ∈ defNew.vars,
      (seqEndTp ntTMid lpTMid (ntTMid.get vp.varId) vp.seq).nullable = false)
    (hProds : ProdsWellTyped ntTMid lpTMid defNew.terms defNew.vars tp)
    (hVarsPh : ∀ vp ∈ defNew.vars, phMid.get vp.varId = true)
    (hGuard : tp.guarded = true → defNew.vars = []) :
    let sNew := DGNFNorm.freshNT stMid defNew
    NormTypedPost st ph ntT lpT tp ⟨sNew.st, Ren.comp sNew.ren ren, sNew.val⟩ :=
  ⟨k + 1, phMid.weaken false, ntTMid.weaken tp, lpTMid,
    { hShift := shiftRen_comp ext.hShift shiftRen_weaken
      hTyped := freshNT_stateTyped stMid phMid ntTMid lpTMid ext.hTyped defNew false tp hEps hEpsNoNull hProds hVarsPh
      phPres := fun nid => ext.phPres nid
      phFresh := fun nid hP => by
        cases nid with
        | here => cases hP
        | there nid' =>
          rcases ext.phFresh nid' hP with ⟨old, rfl⟩
          exact ⟨old, rfl⟩
      ntTpPres := fun nid => ext.ntTpPres nid
      ntVarsEmptyPres := fun nid hE =>
        freshNT_ntVarsEmpty_pres stMid defNew (ren nid) (ext.ntVarsEmptyPres nid hE)
      valNotPh := rfl
      valTpEquiv := tpEquiv_refl _
      valGuarded := fun hGu => by
        simp [DGNFNorm.freshNT, lookup_here, OpenNTDef.rename, hGuard hGu] }⟩

/-- Special case of `TypedStateExt.mkFreshNT` for empty-productions leaf rules. -/
private theorem mkFreshNTTyped_empty
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ph ntT lpT)
    {α : Type} (eps : Option (arr Unit α)) (tp : Tp Tok)
    (hEps : eps.isSome = true → tp.nullable = true) :
    NormTypedPost st ph ntT lpT tp (DGNFNorm.freshNT st ⟨none, [], [], eps⟩) :=
  (TypedStateExt.refl hSt).mkFreshNT ⟨none, [], [], eps⟩ tp hEps
    (fun _ _ h => by cases h) (prodsWellTyped_empty ntT lpT tp)
    (fun _ h => by cases h) (fun _ => rfl)

mutual
/-- Typed normalization preservation (`flap` Lemma C / Appendix C, extended to full LL(1)):
    normalizing any `AnnChecked` grammar preserves `StateTyped` (pairwise distinct head tokens,
    valid LL(1)-separable `NTSeq`s, placeholder tracking, and DAG ordering). -/
theorem norm_typed [Action arr] :
    {ctx : List Type} → {Γ : CtxTp Tok ctx} →
    {α : Type} → {g : Grammar arr Tok Payload ctx α} →
    {a : AnnGrammar arr Tok Payload ctx α} →
    AnnChecked Γ g a →
    (st : OpenState arr Tok Payload) → (ph : NTPred st.ntSig) →
    (ntT : NTTypeMap Tok st.ntSig) → (lpT : LoopTypeMap Tok st.loopSig) →
    (env : NormEnv st.ntSig ctx) →
    StateTyped st ph ntT lpT → EnvTyped st ph ntT Γ env →
    NormTypedPost st ph ntT lpT a.tp (DGNFNorm.norm st env a)
  | _, _, _, _, _, .eps (v := v), st, ph, ntT, lpT, _, hSt, _ =>
    mkFreshNTTyped_empty hSt (some v) Tp.tEps (fun _ => rfl)
  | _, _, _, _, _, .tok (t := t), st, ph, ntT, lpT, _, hSt, _ =>
    (TypedStateExt.refl hSt).mkFreshNT ⟨none, [⟨t, .nil⟩], [], none⟩ (Tp.tTok t)
      (fun h => by cases h) (fun h => by cases h)
      { termsNodup := by simp
        termsValid := fun tp hM => by simp only [List.mem_singleton] at hM; subst hM; exact ⟨trivial, tpLe_refl _⟩
        varsValid := fun _ h => by cases h
        termsVarsDisj := fun _ _ _ h => by cases h
        varsPairwiseDisj := List.Pairwise.nil
        varsAtMostOneNull := List.Pairwise.nil }
      (fun _ h => by cases h) (fun _ => rfl)
  | _, _, _, _, _, .bot, st, ph, ntT, lpT, _, hSt, _ =>
    mkFreshNTTyped_empty hSt none Tp.tBot (fun h => by cases h)
  | _, Γ, _, _, _, .map (f := f) (a := a) hG, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let s1 := DGNFNorm.norm st env a
    rcases norm_typed hG st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    let d1 := HList.lookup s1.val s1.st.nts
    have ⟨hE1, hEN1, hP1⟩ := h1.hTyped.ntsTyped s1.val
    exact h1.toTypedExt.mkFreshNT
      ⟨d1.label,
       d1.terms.map fun p => ⟨p.tok, NTSeq.append p.seq (.map f .nil)⟩,
       d1.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map f .nil)⟩,
       d1.eps.map (Action.actComp f)⟩ a.tp
      (fun hE => by simp only [Option.isSome_map] at hE; exact h1.valTpEquiv.1.null (hE1 hE))
      (fun hE vp hM => by
        simp only [Option.isSome_map] at hE
        rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
        rw [(seqValid_append ntT1 lpT1 vp0.seq (.map f .nil) (hP1.varsValid vp0 hM0).1 trivial).2]
        exact hEN1 hE vp0 hM0)
      (prodsWellTyped_append_suffix ntT1 lpT1 hP1 (.map f .nil) trivial h1.valTpEquiv.1)
      (fun vp hM => by
        rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
        exact h1.hTyped.ntVarsArePh s1.val vp0 hM0)
      (fun hGu => by have hD1 : d1.vars = [] := h1.valGuarded hGu; simp [hD1])
  | _, Γ, _, _, _, .seq (α := α1) (β := β1) (a1 := a1) (a2 := a2) h1Ann h2Ann hSep, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm]
    cases hEmp : Tp.isEmptyType a1.tp || Tp.isEmptyType a2.tp with
    | true =>
      simp only [↓reduceIte]
      exact mkFreshNTTyped_empty hSt none (Tp.tConcat a1.tp a2.tp) (fun h => by cases h)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hEmp1 : Tp.isEmptyType a1.tp = false := by cases h : Tp.isEmptyType a1.tp <;> simp [h] at hEmp ⊢
      have hEmp2 : Tp.isEmptyType a2.tp = false := by cases h : Tp.isEmptyType a2.tp <;> simp [h] at hEmp ⊢
      let s1 := DGNFNorm.norm st env a1
      rcases norm_typed h1Ann st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
      let env1 := HList.map (EnvBind.rename s1.ren) env
      let s2 := DGNFNorm.norm s1.st env1 a2
      rcases norm_typed h2Ann s1.st ph1 ntT1 lpT1 env1 h1.hTyped (envTyped_lift hEnv h1) with
        ⟨k2, ph2, ntT2, lpT2, h2⟩
      let n1 := s2.ren s1.val; let n2 := s2.val
      let d1 := HList.lookup n1 s2.st.nts; let d2 := HList.lookup n2 s2.st.nts
      have hN1Eq : TpEquiv (ntT2.get n1) a1.tp := tpEquiv_trans (h2.ntTpPres s1.val) h1.valTpEquiv
      have ⟨hE1, hEN1, hP1⟩ := h2.hTyped.ntsTyped n1
      have ⟨hE2, hEN2, hP2⟩ := h2.hTyped.ntsTyped n2
      have hConsValid : seqValid ntT2 lpT2 (ntT2.get n1) (.cons n2 .nil : NTSeq _ _ arr α1 (α1 × β1)) := by
        dsimp only [seqValid]
        exact ⟨tpLe_not_isEmpty_of_left h2.valTpEquiv.2 hEmp2,
               tpLe_seqSeparable_left hN1Eq.1 (tpLe_seqSeparable_right h2.valTpEquiv.1 hSep), trivial⟩
      have hPSeq := prodsWellTyped_append_suffix ntT2 lpT2 hP1 (.cons n2 .nil) hConsValid
        (tpLe_tConcat hN1Eq.1 h2.valTpEquiv.1)
      have hGuSplit : (Tp.tConcat a1.tp a2.tp).guarded = true →
          a1.tp.guarded = true ∧ (a1.tp.nullable = false ∨ a2.tp.guarded = true) := by
        intro hGu
        simp only [Tp.tConcat, hEmp1, hEmp2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hGu
        exact hGu
      refine (h1.toTypedExt.comp h2.toTypedExt).mkFreshNT
        (DGNFNorm.mkSeqDef d1 n2 d2) (Tp.tConcat a1.tp a2.tp) ?_ ?_ ?_ ?_ ?_
      · intro hE
        dsimp only [DGNFNorm.mkSeqDef] at hE
        cases hDE1 : d1.eps with
        | none => simp [hDE1] at hE
        | some e1 =>
          simp only [hDE1, Option.isSome_map] at hE
          have hD1Eps : (HList.lookup n1 s2.st.nts).eps.isSome = true := by
            change d1.eps.isSome = true; rw [hDE1]; rfl
          have hN1 : a1.tp.nullable = true := hN1Eq.1.null (hE1 hD1Eps)
          have hN2 : a2.tp.nullable = true := h2.valTpEquiv.1.null (hE2 hE)
          simp [Tp.tConcat, hEmp1, hEmp2, hN1, hN2]
      · intro hE vp hM
        dsimp only [DGNFNorm.mkSeqDef] at hE hM
        cases hDE1 : d1.eps with
        | none => simp [hDE1] at hE
        | some e1 =>
          simp only [hDE1, Option.isSome_map] at hE hM
          have hD1Eps : (HList.lookup n1 s2.st.nts).eps.isSome = true := by
            change d1.eps.isSome = true; rw [hDE1]; rfl
          rcases List.mem_append.mp hM with hm1 | hm2
          · rcases List.mem_map.mp hm1 with ⟨vp0, hM0, rfl⟩
            have ⟨hV0, hLe0⟩ := hP1.varsValid vp0 hM0
            have hVS := (seqValid_of_le ntT2 lpT2 (.cons n2 .nil) hLe0 hConsValid).1
            rw [(seqValid_append ntT2 lpT2 vp0.seq (.cons n2 .nil) hV0 hVS).2]
            exact (seqEndTp_not_null_first ntT2 lpT2 (.cons n2 .nil) (hEN1 hD1Eps vp0 hM0) hVS).1
          · rcases List.mem_map.mp hm2 with ⟨vp0, hM0, rfl⟩
            let pairAct : arr β1 (α1 × β1) := Action.actPair (Action.actConst e1) Action.actId
            rw [(seqValid_append ntT2 lpT2 vp0.seq (.map pairAct .nil) (hP2.varsValid vp0 hM0).1 trivial).2]
            exact hEN2 hE vp0 hM0
      · dsimp only [DGNFNorm.mkSeqDef]
        cases hDE1 : d1.eps with
        | none => exact hPSeq
        | some e1 =>
          have hD1Eps : (HList.lookup n1 s2.st.nts).eps.isSome = true := by
            change d1.eps.isSome = true; rw [hDE1]; rfl
          have hA1N : a1.tp.nullable = true := hN1Eq.1.null (hE1 hD1Eps)
          have hDisj12 := Tp.seqSeparable_disjoint_first_of_nullable hSep hA1N
          let pairAct : arr β1 (α1 × β1) := Action.actPair (Action.actConst e1) Action.actId
          have hPEps : ProdsWellTyped ntT2 lpT2
              (d2.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.map pairAct .nil)⟩)
              (d2.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map pairAct .nil)⟩)
              (Tp.tConcat a1.tp a2.tp) :=
            prodsWellTyped_append_suffix ntT2 lpT2 hP2 (.map pairAct .nil) trivial
              (tpLe_trans h2.valTpEquiv.1 (tpLe_right_tConcat_of_nullable hA1N hEmp2))
          have hT1InA1 : ∀ tp ∈ d1.terms.map (fun tp => (⟨tp.tok, NTSeq.append tp.seq (.cons n2 .nil)⟩ : TermProd _ _ _ _ _ _)),
              TokSet.mem tp.tok a1.tp.first = true := by
            intro tp hm; rcases List.mem_map.mp hm with ⟨tp0, hm0, rfl⟩
            exact hN1Eq.1.first tp0.tok (prodsWellTyped_term_mem_first hP1 hm0)
          have hT2InA2 : ∀ tp ∈ d2.terms.map (fun tp => (⟨tp.tok, NTSeq.append tp.seq (.map pairAct .nil)⟩ : TermProd _ _ _ _ _ _)),
              TokSet.mem tp.tok a2.tp.first = true := by
            intro tp hm; rcases List.mem_map.mp hm with ⟨tp0, hm0, rfl⟩
            exact h2.valTpEquiv.1.first tp0.tok (prodsWellTyped_term_mem_first hP2 hm0)
          have hV1NoNull : ∀ vp ∈ d1.vars.map (fun vp => (⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.cons n2 .nil)⟩ : VarProd _ _ _ _)),
              (seqEndTp ntT2 lpT2 (ntT2.get vp.varId) vp.seq).nullable = false := by
            intro vp hm; rcases List.mem_map.mp hm with ⟨vp0, hm0, rfl⟩
            have ⟨hV0, hLe0⟩ := hP1.varsValid vp0 hm0
            have hVS := (seqValid_of_le ntT2 lpT2 (.cons n2 .nil) hLe0 hConsValid).1
            rw [(seqValid_append ntT2 lpT2 vp0.seq (.cons n2 .nil) hV0 hVS).2]
            exact (seqEndTp_not_null_first ntT2 lpT2 (.cons n2 .nil) (hEN1 hD1Eps vp0 hm0) hVS).1
          have hV1InA1 : ∀ vp ∈ d1.vars.map (fun vp => (⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.cons n2 .nil)⟩ : VarProd _ _ _ _)),
              ∀ t, TokSet.mem t (seqEndTp ntT2 lpT2 (ntT2.get vp.varId) vp.seq).first = true →
                   TokSet.mem t a1.tp.first = true := by
            intro vp hm t ht; rcases List.mem_map.mp hm with ⟨vp0, hm0, rfl⟩
            have ⟨hV0, hLe0⟩ := hP1.varsValid vp0 hm0
            have hVS := (seqValid_of_le ntT2 lpT2 (.cons n2 .nil) hLe0 hConsValid).1
            rw [(seqValid_append ntT2 lpT2 vp0.seq (.cons n2 .nil) hV0 hVS).2] at ht
            rw [(seqEndTp_not_null_first ntT2 lpT2 (.cons n2 .nil) (hEN1 hD1Eps vp0 hm0) hVS).2 t] at ht
            exact hN1Eq.1.first t (hLe0.first t ht)
          have hV2InA2 : ∀ vp ∈ d2.vars.map (fun vp => (⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map pairAct .nil)⟩ : VarProd _ _ _ _)),
              ∀ t, TokSet.mem t (seqEndTp ntT2 lpT2 (ntT2.get vp.varId) vp.seq).first = true →
                   TokSet.mem t a2.tp.first = true := by
            intro vp hm t ht; rcases List.mem_map.mp hm with ⟨vp0, hm0, rfl⟩
            have ⟨hV0, hLe0⟩ := hP2.varsValid vp0 hm0
            rw [(seqValid_append ntT2 lpT2 vp0.seq (.map pairAct .nil) hV0 trivial).2] at ht
            exact h2.valTpEquiv.1.first t (hLe0.first t ht)
          exact prodsWellTyped_merge hPSeq hPEps
            (fun tp1 h1 tp2 h2 hEq => hDisj12 tp1.tok ⟨hT1InA1 tp1 h1, hEq ▸ hT2InA2 tp2 h2⟩)
            (fun tp1 h1 vp2 h2 => by
              cases hm : TokSet.mem tp1.tok (seqEndTp ntT2 lpT2 (ntT2.get vp2.varId) vp2.seq).first with
              | false => rfl
              | true => exact False.elim (hDisj12 tp1.tok ⟨hT1InA1 tp1 h1, hV2InA2 vp2 h2 tp1.tok hm⟩))
            (fun tp2 h2 vp1 h1 => by
              cases hm : TokSet.mem tp2.tok (seqEndTp ntT2 lpT2 (ntT2.get vp1.varId) vp1.seq).first with
              | false => rfl
              | true => exact False.elim (hDisj12 tp2.tok ⟨hV1InA1 vp1 h1 tp2.tok hm, hT2InA2 tp2 h2⟩))
            (fun vp1 h1 vp2 h2 t ht1 ht2 => hDisj12 t ⟨hV1InA1 vp1 h1 t ht1, hV2InA2 vp2 h2 t ht2⟩)
            (fun vp1 h1 _ _ hN1 _ => by rw [hV1NoNull vp1 h1] at hN1; cases hN1)
      · intro vp hM
        dsimp only [DGNFNorm.mkSeqDef] at hM
        cases hDE1 : d1.eps with
        | none =>
          simp only [hDE1] at hM
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          exact h2.hTyped.ntVarsArePh n1 vp0 hM0
        | some e1 =>
          simp only [hDE1] at hM
          rcases List.mem_append.mp hM with hm1 | hm2
          · rcases List.mem_map.mp hm1 with ⟨vp0, hM0, rfl⟩
            exact h2.hTyped.ntVarsArePh n1 vp0 hM0
          · rcases List.mem_map.mp hm2 with ⟨vp0, hM0, rfl⟩
            exact h2.hTyped.ntVarsArePh n2 vp0 hM0
      · intro hGu
        have ⟨hG1, hN1orG2⟩ := hGuSplit hGu
        have hD1 : d1.vars = [] := h2.ntVarsEmptyPres s1.val (h1.valGuarded hG1)
        dsimp only [DGNFNorm.mkSeqDef]
        cases hDE1 : d1.eps with
        | none => simp [hD1]
        | some e1 =>
          have hD1Eps : (HList.lookup n1 s2.st.nts).eps.isSome = true := by
            change d1.eps.isSome = true; rw [hDE1]; rfl
          have hA1N : a1.tp.nullable = true := hN1Eq.1.null (hE1 hD1Eps)
          have hG2 : a2.tp.guarded = true := hN1orG2.resolve_left (by simp [hA1N])
          have hD2 : d2.vars = [] := h2.valGuarded hG2
          simp [hD1, hD2]
  | _, Γ, _, _, _, .alt (a1 := a1) (a2 := a2) h1Ann h2Ann hApart, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let s1 := DGNFNorm.norm st env a1
    rcases norm_typed h1Ann st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    let env1 := HList.map (EnvBind.rename s1.ren) env
    let s2 := DGNFNorm.norm s1.st env1 a2
    rcases norm_typed h2Ann s1.st ph1 ntT1 lpT1 env1 h1.hTyped (envTyped_lift hEnv h1) with
      ⟨k2, ph2, ntT2, lpT2, h2⟩
    let n1 := s2.ren s1.val; let n2 := s2.val
    let d1 := HList.lookup n1 s2.st.nts; let d2 := HList.lookup n2 s2.st.nts
    have hN1Eq : TpEquiv (ntT2.get n1) a1.tp := tpEquiv_trans (h2.ntTpPres s1.val) h1.valTpEquiv
    have ⟨hE1, hEN1, hP1raw⟩ := h2.hTyped.ntsTyped n1
    have ⟨hE2, hEN2, hP2raw⟩ := h2.hTyped.ntsTyped n2
    have hP1 := prodsWellTyped_mono_bound hN1Eq.1 hP1raw
    have hP2 := prodsWellTyped_mono_bound h2.valTpEquiv.1 hP2raw
    have hDisj12 := Tp.apart_disjoint_first hApart
    have hNoBothNull := Tp.apart_not_both_nullable hApart
    refine (h1.toTypedExt.comp h2.toTypedExt).mkFreshNT
      ⟨none, d1.terms ++ d2.terms, d1.vars ++ d2.vars, d1.eps.orElse (fun _ => d2.eps)⟩
      (Tp.tDisj a1.tp a2.tp)
      (fun hE => by
        rcases (option_orElse_isSome _ _).mp hE with h1e | h2e
        · exact (tpLe_tDisj_left a1.tp a2.tp).null (hN1Eq.1.null (hE1 h1e))
        · exact (tpLe_tDisj_right a1.tp a2.tp).null (h2.valTpEquiv.1.null (hE2 h2e)))
      (fun hE vp hM => by
        rcases (option_orElse_isSome _ _).mp hE with h1e | h2e
        · have hA1N : a1.tp.nullable = true := hN1Eq.1.null (hE1 h1e)
          rcases List.mem_append.mp hM with hv1 | hv2
          · exact hEN1 h1e vp hv1
          · cases hn : (seqEndTp ntT2 lpT2 (ntT2.get vp.varId) vp.seq).nullable with
            | false => rfl
            | true => exact False.elim (hNoBothNull ⟨hA1N, (hP2.varsValid vp hv2).2.null hn⟩)
        · have hA2N : a2.tp.nullable = true := h2.valTpEquiv.1.null (hE2 h2e)
          rcases List.mem_append.mp hM with hv1 | hv2
          · cases hn : (seqEndTp ntT2 lpT2 (ntT2.get vp.varId) vp.seq).nullable with
            | false => rfl
            | true => exact False.elim (hNoBothNull ⟨(hP1.varsValid vp hv1).2.null hn, hA2N⟩)
          · exact hEN2 h2e vp hv2)
      (prodsWellTyped_merge
        (prodsWellTyped_mono_bound (tpLe_tDisj_left a1.tp a2.tp) hP1)
        (prodsWellTyped_mono_bound (tpLe_tDisj_right a1.tp a2.tp) hP2)
        (fun tp1 h1 tp2 h2 hEq => hDisj12 tp1.tok ⟨prodsWellTyped_term_mem_first hP1 h1,
          hEq ▸ prodsWellTyped_term_mem_first hP2 h2⟩)
        (fun tp1 h1 vp2 h2 => by
          cases hm : TokSet.mem tp1.tok (seqEndTp ntT2 lpT2 (ntT2.get vp2.varId) vp2.seq).first with
          | false => rfl
          | true => exact False.elim (hDisj12 tp1.tok ⟨prodsWellTyped_term_mem_first hP1 h1,
              prodsWellTyped_var_end_first_sub hP2 h2 hm⟩))
        (fun tp2 h2 vp1 h1 => by
          cases hm : TokSet.mem tp2.tok (seqEndTp ntT2 lpT2 (ntT2.get vp1.varId) vp1.seq).first with
          | false => rfl
          | true => exact False.elim (hDisj12 tp2.tok ⟨prodsWellTyped_var_end_first_sub hP1 h1 hm,
              prodsWellTyped_term_mem_first hP2 h2⟩))
        (fun vp1 hv1 vp2 hv2 t ht1 ht2 =>
          hDisj12 t ⟨prodsWellTyped_var_end_first_sub hP1 hv1 ht1, prodsWellTyped_var_end_first_sub hP2 hv2 ht2⟩)
        (fun vp1 hv1 vp2 hv2 hN1 hN2 =>
          hNoBothNull ⟨(hP1.varsValid vp1 hv1).2.null hN1, (hP2.varsValid vp2 hv2).2.null hN2⟩))
      (fun vp hM => (List.mem_append.mp hM).elim (h2.hTyped.ntVarsArePh n1 vp) (h2.hTyped.ntVarsArePh n2 vp))
      (fun hGu => by
        simp only [Tp.tDisj, Bool.and_eq_true] at hGu
        have hD1 : d1.vars = [] := h2.ntVarsEmptyPres s1.val (h1.valGuarded hGu.1)
        have hD2 : d2.vars = [] := h2.valGuarded hGu.2
        simp [hD1, hD2])
  | _, Γ, _, _, _, .var (i := idx), st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    have hI := hEnv idx
    cases hLk : HList.lookup idx env with
    | envLet nid =>
      rw [hLk] at hI
      exact ⟨0, ph, ntT, lpT,
        { hShift := shiftRen_id, hTyped := hSt,
          phPres := fun _ => rfl, phFresh := fun nid _ => ⟨nid, rfl⟩,
          ntTpPres := fun _ => tpEquiv_refl _,
          ntVarsEmptyPres := fun _ hE => hE,
          valNotPh := hI.1, valTpEquiv := hI.2.1, valGuarded := hI.2.2 }⟩
    | envFix alpha =>
      rw [hLk] at hI
      exact (TypedStateExt.refl hSt).mkFreshNT ⟨none, [], [⟨_, alpha, .nil⟩], none⟩ (CtxTp.lookup idx Γ)
        (fun h => by cases h) (fun h => by cases h)
        { termsNodup := List.nodup_nil
          termsValid := fun _ h => by cases h
          varsValid := fun vp hM => by simp only [List.mem_singleton] at hM; subst hM; exact ⟨trivial, hI.2.1.1⟩
          termsVarsDisj := fun _ h => by cases h
          varsPairwiseDisj := List.pairwise_singleton _ _
          varsAtMostOneNull := List.pairwise_singleton _ _ }
        (fun vp hM => by simp only [List.mem_singleton] at hM; subst hM; exact hI.1)
        (fun hGu => by rw [hI.2.2] at hGu; cases hGu)
  | _, Γ, _, _, _, .letIn (ag := ag) (ab := ab) hG hB, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let s1 := DGNFNorm.norm st env ag
    rcases norm_typed hG st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    let env1 : NormEnv s1.st.ntSig (_ :: _) := .cons (.envLet s1.val) (HList.map (EnvBind.rename s1.ren) env)
    have hEnv1 : EnvTyped s1.st ph1 ntT1 (.cons ag.tp Γ) env1 := by
      intro β idx
      cases idx with
      | here => exact ⟨h1.valNotPh, h1.valTpEquiv, h1.valGuarded⟩
      | there idx' => exact envTyped_lift hEnv h1 idx'
    rcases norm_typed hB s1.st ph1 ntT1 lpT1 env1 h1.hTyped hEnv1 with ⟨k2, ph2, ntT2, lpT2, h2⟩
    have ext := h1.toTypedExt.comp h2.toTypedExt
    exact ⟨k1 + k2, ph2, ntT2, lpT2,
      { hShift := ext.hShift, hTyped := ext.hTyped,
        phPres := ext.phPres, phFresh := ext.phFresh,
        ntTpPres := ext.ntTpPres, ntVarsEmptyPres := ext.ntVarsEmptyPres,
        valNotPh := h2.valNotPh, valTpEquiv := h2.valTpEquiv, valGuarded := h2.valGuarded }⟩
  | _, Γ, _, _, _, .label (lbl := lbl) (a := a) hG, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let s1 := DGNFNorm.norm st env a
    rcases norm_typed hG st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    have ⟨hE1, hEN1, hP1⟩ := h1.hTyped.ntsTyped s1.val
    exact h1.toTypedExt.mkFreshNT { HList.lookup s1.val s1.st.nts with label := some lbl } a.tp
      (fun hE => h1.valTpEquiv.1.null (hE1 hE))
      hEN1
      (prodsWellTyped_mono_bound h1.valTpEquiv.1 hP1)
      (h1.hTyped.ntVarsArePh s1.val)
      h1.valGuarded
  | _, Γ, _, _, _, .foldL (acc := acc1) (step := step) (init := initVal) (ab := ab) hB hSep, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm]
    cases hEmp : Tp.isEmptyType ab.tp with
    | true =>
      simp only [↓reduceIte]
      exact mkFreshNTTyped_empty hSt (some initVal) (Tp.tStar ab.tp) (fun _ => rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let s1 := DGNFNorm.norm st env ab
      rcases norm_typed hB st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
      let bd := HList.lookup s1.val s1.st.nts
      let defLoop : OpenLoopDef s1.st.ntSig s1.st.loopSig arr Tok Payload acc1 :=
        ⟨bd.label, _, step, bd.terms, bd.vars⟩
      let stL := freshLoopState s1.st defLoop
      have extL : TypedStateExt st stL ph ntT lpT ph1 ntT1 (lpT1.weaken ab.tp) k1 s1.ren :=
        h1.toTypedExt.thenFreshLoop defLoop ab.tp
          (prodsWellTyped_mono_bound h1.valTpEquiv.1 (h1.hTyped.ntsTyped s1.val).2.2)
          (h1.hTyped.ntVarsArePh s1.val)
      let bd' := HList.lookup s1.val stL.nts
      let firstStep := Action.actComp step (Action.actPair (Action.actConst initVal) Action.actId)
      let def2 : OpenNTDef stL.ntSig stL.loopSig arr Tok Payload acc1 :=
        ⟨bd'.label,
         bd'.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.map firstStep (.loop .here .nil))⟩,
         bd'.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map firstStep (.loop .here .nil))⟩,
         some initVal⟩
      have hPbd' := (extL.hTyped.ntsTyped s1.val).2.2
      have hSfxV : seqValid ntT1 (lpT1.weaken ab.tp) (ntT1.get s1.val) (.map firstStep (.loop .here .nil)) :=
        ⟨tpLe_separable_left h1.valTpEquiv.1 hSep, trivial⟩
      exact extL.mkFreshNT def2 (Tp.tStar ab.tp) (fun _ => rfl)
        (fun _ vp hM => by
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          have ⟨hV0, hLe0⟩ := hPbd'.varsValid vp0 hM0
          have hVS := (seqValid_of_le ntT1 (lpT1.weaken ab.tp) (.map firstStep (.loop .here .nil)) hLe0 hSfxV).1
          rw [(seqValid_append ntT1 (lpT1.weaken ab.tp) vp0.seq (.map firstStep (.loop .here .nil)) hV0 hVS).2]
          have hNoN : (seqEndTp ntT1 (lpT1.weaken ab.tp) (ntT1.get vp0.varId) vp0.seq).nullable = false := by
            cases hn : (seqEndTp ntT1 (lpT1.weaken ab.tp) (ntT1.get vp0.varId) vp0.seq).nullable with
            | false => rfl
            | true =>
              have hAbN : ab.tp.nullable = true := h1.valTpEquiv.1.null (hLe0.null hn)
              rw [Tp.separable_not_left_nullable hSep] at hAbN; cases hAbN
          exact (seqEndTp_not_null_first ntT1 (lpT1.weaken ab.tp) (.map firstStep (.loop .here .nil)) hNoN hVS).1)
        (prodsWellTyped_append_suffix ntT1 (lpT1.weaken ab.tp) hPbd'
          (.map firstStep (.loop .here .nil)) hSfxV
          (tpLe_tConcat_tStar h1.valTpEquiv.1 hSep))
        (fun vp hM => by
          rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
          exact extL.hTyped.ntVarsArePh s1.val vp0 hM0)
        (fun hGu => by
          have hBd' : bd'.vars = [] := freshLoop_ntVarsEmpty_pres s1.st defLoop s1.val (h1.valGuarded hGu)
          simp [def2, hBd'])
  | _, Γ, _, _, _, .foldL1 (acc := acc1) (step := step) (as_ := as_) (ab := ab) hS hB hSepB hSepS,
      st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm]
    have hNotNullS : as_.tp.nullable = false := Tp.separable_not_left_nullable hSepS
    have hGuSeed : (Tp.tConcat as_.tp (Tp.tStar ab.tp)).guarded = true → as_.tp.guarded = true := by
      intro hGu
      unfold Tp.tConcat at hGu
      split at hGu
      · exact hGu
      · simp only [Bool.and_eq_true] at hGu; exact hGu.1
    cases hEmpS : Tp.isEmptyType as_.tp with
    | true =>
      simp only [↓reduceIte]
      exact mkFreshNTTyped_empty hSt none (Tp.tConcat as_.tp (Tp.tStar ab.tp)) (fun h => by cases h)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hEmpB : Tp.isEmptyType ab.tp with
      | true =>
        simp only [↓reduceIte]
        rcases norm_typed hS st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
        exact ⟨k1, ph1, ntT1, lpT1,
          { hShift := h1.hShift, hTyped := h1.hTyped,
            phPres := h1.phPres, phFresh := h1.phFresh,
            ntTpPres := h1.ntTpPres, ntVarsEmptyPres := h1.ntVarsEmptyPres,
            valNotPh := h1.valNotPh,
            valTpEquiv := tpEquiv_trans h1.valTpEquiv (tpEquiv_tConcat_emptyStar hEmpS hEmpB hSepS),
            valGuarded := fun hGu => h1.valGuarded (hGuSeed hGu) }⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let s1 := DGNFNorm.norm st env as_
        rcases norm_typed hS st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
        let env1 := HList.map (EnvBind.rename s1.ren) env
        let s2 := DGNFNorm.norm s1.st env1 ab
        rcases norm_typed hB s1.st ph1 ntT1 lpT1 env1 h1.hTyped (envTyped_lift hEnv h1) with
          ⟨k2, ph2, ntT2, lpT2, h2⟩
        let seedId := s2.ren s1.val; let bodyId := s2.val
        let bd := HList.lookup bodyId s2.st.nts
        let defLoop : OpenLoopDef s2.st.ntSig s2.st.loopSig arr Tok Payload acc1 :=
          ⟨bd.label, _, step, bd.terms, bd.vars⟩
        let stL := freshLoopState s2.st defLoop
        have extL : TypedStateExt st stL ph ntT lpT ph2 ntT2 (lpT2.weaken ab.tp) (k1 + k2) (Ren.comp s2.ren s1.ren) :=
          (h1.toTypedExt.comp h2.toTypedExt).thenFreshLoop defLoop ab.tp
            (prodsWellTyped_mono_bound h2.valTpEquiv.1 (h2.hTyped.ntsTyped bodyId).2.2)
            (h2.hTyped.ntVarsArePh bodyId)
        let sd' := HList.lookup seedId stL.nts
        have hSdEq : TpEquiv (ntT2.get seedId) as_.tp := tpEquiv_trans (h2.ntTpPres s1.val) h1.valTpEquiv
        let def3 : OpenNTDef stL.ntSig stL.loopSig arr Tok Payload acc1 :=
          ⟨sd'.label,
           sd'.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.loop .here .nil)⟩,
           sd'.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.loop .here .nil)⟩,
           none⟩
        exact extL.mkFreshNT def3 (Tp.tConcat as_.tp (Tp.tStar ab.tp)) (fun h => by cases h)
          (fun h => by cases h)
          (prodsWellTyped_append_suffix ntT2 (lpT2.weaken ab.tp) (extL.hTyped.ntsTyped seedId).2.2
            (.loop .here .nil)
            ⟨tpLe_separable_left hSdEq.1 hSepS, trivial⟩
            (tpLe_tConcat hSdEq.1 (tpLe_refl _)))
          (fun vp hM => by
            rcases List.mem_map.mp hM with ⟨vp0, hM0, rfl⟩
            exact extL.hTyped.ntVarsArePh seedId vp0 hM0)
          (fun hGu => by
            have hSd' : sd'.vars = [] := freshLoop_ntVarsEmpty_pres s2.st defLoop seedId
              (h2.ntVarsEmptyPres s1.val (h1.valGuarded (hGuSeed hGu)))
            simp [def3, hSd'])
  | _, Γ, _, _, _, .fixRec (recs := recs) (annBinds := annBinds) (idx := idx) (tps := tps) (tps' := tps')
      hRec hEq hGuard, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.norm, AnnGrammar.tp]
    let sP := DGNFNorm.allocPlaceholders st recs
    let phP := allocPh st ph recs
    let ntTP := allocNTTypeMap st ntT tps'
    let lpTP := allocLoopTypeMap st lpT recs
    let recEnv : NormEnv sP.st.ntSig (recs ++ _) :=
      HList.append (DGNFNorm.toFixEnv sP.val) (HList.map (EnvBind.rename sP.ren) env)
    have hStP : StateTyped sP.st phP ntTP lpTP := allocPlaceholders_stateTyped hSt tps'
    have hRecEnv : EnvTyped sP.st phP ntTP (HList.append (unmarkGuarded tps) Γ) recEnv := by
      intro β x
      cases hSp : idxSplit x with
      | inl i =>
        rw [lookup_append_inl x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_toFixEnv]
        refine ⟨allocPh_val st ph recs i, ?_, ?_⟩
        · change TpEquiv (ntTP.get (HList.lookup i sP.val))
            (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ))
          simp only [CtxTp.lookup]
          rw [lookup_append_inl x hSp (unmarkGuarded tps) Γ, allocNTTypeMap_val st ntT tps' i]
          exact tpEquiv_unmarkGuarded_lookup hEq i
        · change (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)).guarded = false
          simp only [CtxTp.lookup]
          rw [lookup_append_inl x hSp (unmarkGuarded tps) Γ]
          exact unmarkGuarded_lookup_guarded tps i
      | inr j =>
        rw [lookup_append_inr x hSp (DGNFNorm.toFixEnv sP.val) _, lookup_hlist_map]
        have hJ := hEnv j
        cases hLk : HList.lookup j env with
        | envFix alpha =>
          rw [hLk] at hJ
          change phP.get (sP.ren alpha) = true ∧
            TpEquiv (ntTP.get (sP.ren alpha)) (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)) ∧
            (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)).guarded = false
          simp only [CtxTp.lookup]
          rw [lookup_append_inr x hSp (unmarkGuarded tps) Γ, allocNTTypeMap_ren st ntT tps' alpha]
          exact ⟨(allocPh_ren st ph recs alpha).trans hJ.1, hJ.2.1, hJ.2.2⟩
        | envLet nid =>
          rw [hLk] at hJ
          change phP.get (sP.ren nid) = false ∧
            TpEquiv (ntTP.get (sP.ren nid)) (CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)) ∧
            ((CtxTp.lookup x (HList.append (unmarkGuarded tps) Γ)).guarded = true →
              (HList.lookup (sP.ren nid) sP.st.nts).vars = [])
          simp only [CtxTp.lookup]
          rw [lookup_append_inr x hSp (unmarkGuarded tps) Γ, allocNTTypeMap_ren st ntT tps' nid]
          exact ⟨(allocPh_ren st ph recs nid).trans hJ.1, hJ.2.1,
                 fun hG => allocPlaceholders_ntVarsEmptyPres recs nid (hJ.2.2 hG)⟩
    let sB := DGNFNorm.normRecBinds sP.st recEnv annBinds
    rcases normRecBinds_typed hRec sP.st phP ntTP lpTP recEnv hStP hRecEnv with
      ⟨kB, phB, ntTB, lpTB, hB⟩
    let alphas : HList (Idx sB.st.ntSig) recs := HList.map sB.ren sP.val
    let alphaIds := DGNFNorm.collectIds alphas
    let stCopied := copiedState sB.st alphas sB.val
    let phOut : NTPred sB.st.ntSig := ⟨fun nid => if alphaIds.contains nid.toNat then false else phB.get nid⟩
    have hLookupAlpha : ∀ {β} (i : Idx recs β), HList.lookup i alphas = sB.ren (HList.lookup i sP.val) :=
      fun i => lookup_hlist_map sB.ren i sP.val
    have hAlphaPhB : ∀ {β} (i : Idx recs β), phB.get (HList.lookup i alphas) = true := by
      intro β i; rw [hLookupAlpha i, hB.phPres (HList.lookup i sP.val)]
      exact allocPh_val st ph recs i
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
    have hAlphaTp : ∀ {β} (i : Idx recs β), TpEquiv (ntTB.get (HList.lookup i alphas)) (CtxTp.lookup i tps') := by
      intro β i
      rw [hLookupAlpha i]
      have h1 := hB.ntTpPres (HList.lookup i sP.val)
      rw [allocNTTypeMap_val st ntT tps' i] at h1
      exact h1
    have hBoundVarsNil : ∀ {r} (nid : Idx sB.st.ntSig r), alphaIds.contains nid.toNat = true →
        (HList.lookup nid stCopied.nts).vars = [] := by
      intro r nid hC
      rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
      rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
      cases hTy; dsimp only at hIdx; subst hIdx
      rw [copyRecDefs_lookup_alpha sB.st.nts alphas sB.val hDist hDisj i]
      exact hB.valGuarded i (allGuarded_lookup hGuard i)
    have hCopiedNTs : ∀ {r} (nid : Idx sB.st.ntSig r),
        ((HList.lookup nid stCopied.nts).eps.isSome = true → (ntTB.get nid).nullable = true) ∧
        ((HList.lookup nid stCopied.nts).eps.isSome = true →
          ∀ vp ∈ (HList.lookup nid stCopied.nts).vars,
            (seqEndTp ntTB lpTB (ntTB.get vp.varId) vp.seq).nullable = false) ∧
        ProdsWellTyped ntTB lpTB (HList.lookup nid stCopied.nts).terms (HList.lookup nid stCopied.nts).vars (ntTB.get nid) := by
      intro r nid
      cases hC : alphaIds.contains nid.toNat with
      | false =>
        rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC]
        exact hB.hTyped.ntsTyped nid
      | true =>
        rcases (mem_collectIds_iff alphas nid.toNat).mp hC with ⟨β, i, hi⟩
        rcases idx_toNat_eq (HList.lookup i alphas) nid hi with ⟨hTy, hIdx⟩
        cases hTy; dsimp only at hIdx; subst hIdx
        rw [copyRecDefs_lookup_alpha sB.st.nts alphas sB.val hDist hDisj i]
        have hBodyToAlpha : TpLe (ntTB.get (HList.lookup i sB.val)) (ntTB.get (HList.lookup i alphas)) :=
          tpLe_trans (hB.valTpEquiv i).1 (hAlphaTp i).2
        have ⟨hEB, hENB, hPB⟩ := hB.hTyped.ntsTyped (HList.lookup i sB.val)
        exact ⟨fun hE => hBodyToAlpha.null (hEB hE), hENB, prodsWellTyped_mono_bound hBodyToAlpha hPB⟩
    have hCopiedPh : ∀ {r} (nid : Idx sB.st.ntSig r) (vp : VarProd sB.st.ntSig sB.st.loopSig arr r),
        vp ∈ (HList.lookup nid stCopied.nts).vars → phB.get vp.varId = true := by
      intro r nid vp hM
      cases hC : alphaIds.contains nid.toNat with
      | false =>
        rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC] at hM
        exact hB.hTyped.ntVarsArePh nid vp hM
      | true =>
        rw [hBoundVarsNil nid hC] at hM; cases hM
    have hCopiedDag : ∀ {r} (nid : Idx sB.st.ntSig r) (vp : VarProd sB.st.ntSig sB.st.loopSig arr r),
        vp ∈ (HList.lookup nid stCopied.nts).vars → vp.seq.consGt nid.toNat := by
      intro r nid vp hM
      cases hC : alphaIds.contains nid.toNat with
      | false =>
        rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val nid hC] at hM
        exact hB.hTyped.ntVarsDag nid vp hM
      | true =>
        rw [hBoundVarsNil nid hC] at hM; cases hM
    have ⟨hElimT, hElimPh, hElimDag, hElimNoBound, hElimNilPres⟩ :=
      elimNTsAux_typed alphaIds phB ntTB lpTB stCopied.loops stCopied.nts
        hCopiedNTs hCopiedPh hCopiedDag hBoundVarsNil 0 Ren.id shiftRen_id (by simp)
    have hElimBoundNil : ∀ {r} (nid : Idx sB.st.ntSig r), alphaIds.contains nid.toNat = true →
        (HList.lookup nid (DGNFNorm.elimNTsAux alphaIds stCopied.loops stCopied.nts Ren.id)).vars = [] :=
      fun nid hC => hElimNilPres nid (hBoundVarsNil nid hC)
    have hElimTyped : StateTyped (elimState stCopied alphaIds) phOut ntTB lpTB := by
      refine { ntsTyped := hElimT, loopsTyped := ?_, ntVarsArePh := ?_, loopVarsArePh := ?_, ntVarsDag := hElimDag }
      · intro acc lid
        dsimp only [elimState, DGNFNorm.eliminatePlaceholders]
        rw [lookup_hlist_map]
        exact (substLoopDef_wellTyped _ stCopied.loops ntTB lpTB alphaIds phB hElimT hElimBoundNil
          (fun nid vp hM => ⟨hElimNoBound nid (Nat.zero_le _) vp hM, hElimPh nid vp hM, hElimDag nid vp hM⟩)
          (HList.lookup lid stCopied.loops) (lpTB.get lid) (hB.hTyped.loopsTyped lid)
          (hB.hTyped.loopVarsArePh lid)).1
      · intro r nid vp hM
        dsimp only [phOut]
        rw [hElimNoBound nid (Nat.zero_le _) vp hM]
        exact hElimPh nid vp hM
      · intro acc lid vp hM
        dsimp only [elimState, DGNFNorm.eliminatePlaceholders] at hM
        have hGo : ∀ (d : OpenLoopDef stCopied.ntSig stCopied.loopSig arr Tok Payload acc)
            (d0 : OpenLoopDef stCopied.ntSig stCopied.loopSig arr Tok Payload acc),
            d = DGNFNorm.substLoopDef (DGNFNorm.elimNTsAux alphaIds stCopied.loops stCopied.nts Ren.id)
                  stCopied.loops alphaIds d0 →
            ProdsWellTyped ntTB lpTB d0.terms d0.vars (lpTB.get lid) →
            (∀ vp0 ∈ d0.vars, phB.get vp0.varId = true) →
            ∀ vp' : VarProd stCopied.ntSig stCopied.loopSig arr d.elem,
              vp' ∈ d.vars → phOut.get vp'.varId = true := by
          intro d d0 hd hP0 hPh0 vp' hM'; subst hd
          have ⟨hNotB, hPhB'⟩ := (substLoopDef_wellTyped _ stCopied.loops ntTB lpTB alphaIds phB
            hElimT hElimBoundNil
            (fun nid vp0 hM0 => ⟨hElimNoBound nid (Nat.zero_le _) vp0 hM0, hElimPh nid vp0 hM0, hElimDag nid vp0 hM0⟩)
            d0 (lpTB.get lid) hP0 hPh0).2 vp' hM'
          dsimp only [phOut]; rw [hNotB]; exact hPhB'
        exact hGo _ (HList.lookup lid stCopied.loops) (lookup_hlist_map _ lid stCopied.loops)
          (hB.hTyped.loopsTyped lid) (hB.hTyped.loopVarsArePh lid) vp hM
    exact ⟨recs.length + kB, phOut, ntTB, lpTB,
      { hShift := shiftRen_comp (allocPlaceholders_shift st recs) hB.hShift
        hTyped := hElimTyped
        phPres := fun nid => by
          dsimp only [phOut, Ren.comp]
          rw [hOldNotAlpha nid]
          exact (hB.phPres (sP.ren nid)).trans (allocPh_ren st ph recs nid)
        phFresh := fun nid hP => by
          dsimp only [phOut] at hP
          cases hC : alphaIds.contains nid.toNat with
          | true => rw [hC] at hP; cases hP
          | false =>
            simp only [hC, Bool.false_eq_true, ↓reduceIte] at hP
            rcases hB.phFresh nid hP with ⟨mid, rfl⟩
            have hMidP : phP.get mid = true := (hB.phPres mid).symm.trans hP
            rcases allocPh_fresh st ph recs mid hMidP with hInP | ⟨old, rfl⟩
            · exfalso
              rcases (mem_collectIds_iff sP.val mid.toNat).mp hInP with ⟨β, i, hi⟩
              have hIn : alphaIds.contains (sB.ren mid).toNat = true :=
                (mem_collectIds_iff alphas _).mpr ⟨β, i, by
                  rw [hLookupAlpha i, hB.hShift, hB.hShift, hi]⟩
              rw [hIn] at hC; cases hC
            · exact ⟨old, rfl⟩
        ntTpPres := fun nid => by
          dsimp only [Ren.comp]
          have h1 := hB.ntTpPres (sP.ren nid)
          rw [allocNTTypeMap_ren st ntT tps' nid] at h1
          exact h1
        ntVarsEmptyPres := fun nid hE => by
          have hEB := hB.ntVarsEmptyPres (sP.ren nid) (allocPlaceholders_ntVarsEmptyPres recs nid hE)
          have hEC : (HList.lookup (sB.ren (sP.ren nid)) stCopied.nts).vars = [] := by
            dsimp only [stCopied, copiedState]
            rw [copyRecDefs_lookup_other sB.st.nts alphas sB.val _ (hOldNotAlpha nid)]
            exact hEB
          exact hElimNilPres _ hEC
        valNotPh := by
          dsimp only [phOut]
          have hIn : alphaIds.contains (HList.lookup idx alphas).toNat = true :=
            (mem_collectIds_iff alphas _).mpr ⟨_, idx, rfl⟩
          rw [hIn]; rfl
        valTpEquiv := hAlphaTp idx
        valGuarded := fun _ =>
          hElimBoundNil (HList.lookup idx alphas) ((mem_collectIds_iff alphas _).mpr ⟨_, idx, rfl⟩) }⟩

theorem normRecBinds_typed [Action arr] :
    {fullCtx : List Type} → {Γ : CtxTp Tok fullCtx} →
    {recs : List Type} → {binds : RecBinds arr Tok Payload fullCtx recs} →
    {annBinds : AnnRecBinds arr Tok Payload fullCtx recs} →
    {tps : CtxTp Tok recs} →
    AnnRecChecked Γ binds annBinds tps →
    (st : OpenState arr Tok Payload) → (ph : NTPred st.ntSig) →
    (ntT : NTTypeMap Tok st.ntSig) → (lpT : LoopTypeMap Tok st.loopSig) →
    (env : NormEnv st.ntSig fullCtx) →
    StateTyped st ph ntT lpT → EnvTyped st ph ntT Γ env →
    NormRecTypedPost st ph ntT lpT tps (DGNFNorm.normRecBinds st env annBinds)
  | _, _, _, _, _, _, .nil, st, ph, ntT, lpT, _, hSt, _ =>
    ⟨0, ph, ntT, lpT,
      { hShift := shiftRen_id
        hTyped := hSt
        phPres := fun _ => rfl
        phFresh := fun nid _ => ⟨nid, rfl⟩
        ntTpPres := fun _ => tpEquiv_refl _
        ntVarsEmptyPres := fun _ hE => hE
        valNotPh := fun i => by cases i
        valTpEquiv := fun i => by cases i
        valGuarded := fun i => by cases i }⟩
  | _, Γ, _, _, _, _, .cons (a := a) (arest := arest) hG hRest, st, ph, ntT, lpT, env, hSt, hEnv => by
    simp only [DGNFNorm.normRecBinds]
    let s1 := DGNFNorm.norm st env a
    rcases norm_typed hG st ph ntT lpT env hSt hEnv with ⟨k1, ph1, ntT1, lpT1, h1⟩
    let env1 := HList.map (EnvBind.rename s1.ren) env
    rcases normRecBinds_typed hRest s1.st ph1 ntT1 lpT1 env1 h1.hTyped (envTyped_lift hEnv h1) with
      ⟨k2, ph2, ntT2, lpT2, h2⟩
    exact ⟨k1 + k2, ph2, ntT2, lpT2,
      { hShift := shiftRen_comp h1.hShift h2.hShift
        hTyped := h2.hTyped
        phPres := fun nid => (h2.phPres (s1.ren nid)).trans (h1.phPres nid)
        phFresh := fun nid hP => by
          rcases h2.phFresh nid hP with ⟨old1, rfl⟩
          have hP1 : ph1.get old1 = true := (h2.phPres old1).symm.trans hP
          rcases h1.phFresh old1 hP1 with ⟨old0, rfl⟩
          exact ⟨old0, rfl⟩
        ntTpPres := fun nid => tpEquiv_trans (h2.ntTpPres (s1.ren nid)) (h1.ntTpPres nid)
        ntVarsEmptyPres := fun nid hE => h2.ntVarsEmptyPres (s1.ren nid) (h1.ntVarsEmptyPres nid hE)
        valNotPh := fun i => by
          cases i with
          | here => exact (h2.phPres s1.val).trans h1.valNotPh
          | there i' => exact h2.valNotPh i'
        valTpEquiv := fun i => by
          cases i with
          | here => exact tpEquiv_trans (h2.ntTpPres s1.val) h1.valTpEquiv
          | there i' => exact h2.valTpEquiv i'
        valGuarded := fun i hGu => by
          cases i with
          | here => exact h2.ntVarsEmptyPres s1.val (h1.valGuarded hGu)
          | there i' => exact h2.valGuarded i' hGu }⟩
end

-- ---------------------------------------------------------------------------
-- 6. Bridging `StateTyped` to `DGNF.validate = []` (Theorem 3.7)
-- ---------------------------------------------------------------------------

omit [DecidableEq Tok] in
private theorem closeNTs_lookup_val {ntSig loopSig : List Type} :
    {sig : List Type} →
    (openNTs : HList (OpenNTDef ntSig loopSig arr Tok Payload) sig) →
    {r : Type} → (nid : Idx sig r) →
    HList.lookup nid (DGNFNorm.closeNTs openNTs) =
      ⟨(HList.lookup nid openNTs).label, (HList.lookup nid openNTs).terms, (HList.lookup nid openNTs).eps⟩
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ ds, _, .there i' => closeNTs_lookup_val ds i'

omit [DecidableEq Tok] in
private theorem closeLoops_lookup_val {ntSig loopSig : List Type} :
    {sig : List Type} →
    (openLoops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) sig) →
    {acc : Type} → (lid : Idx sig acc) →
    HList.lookup lid (DGNFNorm.closeLoops openLoops) =
      ⟨(HList.lookup lid openLoops).label, (HList.lookup lid openLoops).elem,
       (HList.lookup lid openLoops).step, (HList.lookup lid openLoops).terms⟩
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ ds, _, .there i' => closeLoops_lookup_val ds i'

private theorem mem_foldr_insert_terms {ns ls : List Type} {r : Type}
    (ts : List (TermProd ns ls arr Tok Payload r)) (t : Tok) :
    TokSet.mem t (ts.foldr (fun tp acc => TokSet.insert tp.tok acc) []) = true →
    ∃ tp ∈ ts, tp.tok = t := by
  induction ts with
  | nil => intro h; cases h
  | cons tp rest ih =>
    intro h
    simp only [List.foldr_cons, TokSet.mem_insert, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hR
    · exact ⟨tp, List.Mem.head _, rfl⟩
    · rcases ih hR with ⟨tp', hM, hEq⟩
      exact ⟨tp', List.Mem.tail _ hM, hEq⟩

private theorem mem_ntFirst_sub {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ph ntT lpT) {r : Type} (nid : Idx st.ntSig r) {t : Tok}
    (ht : TokSet.mem t (DGNF.ntFirst (DGNFNorm.closeNTs st.nts) nid) = true) :
    TokSet.mem t (ntT.get nid).first = true := by
  unfold DGNF.ntFirst at ht
  rw [closeNTs_lookup_val st.nts nid] at ht
  rcases mem_foldr_insert_terms _ t ht with ⟨tp, hM, rfl⟩
  exact prodsWellTyped_term_mem_first (hSt.ntsTyped nid).2.2 hM

private theorem mem_loopFirst_sub {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ph ntT lpT) {acc : Type} (lid : Idx st.loopSig acc) {t : Tok}
    (ht : TokSet.mem t (DGNF.loopFirst (DGNFNorm.closeLoops st.loops) lid) = true) :
    TokSet.mem t (lpT.get lid).first = true := by
  unfold DGNF.loopFirst at ht
  have hGo : ∀ (d : ClosedLoopDef st.ntSig st.loopSig arr Tok Payload acc),
      d = ⟨(HList.lookup lid st.loops).label, (HList.lookup lid st.loops).elem,
           (HList.lookup lid st.loops).step, (HList.lookup lid st.loops).terms⟩ →
      TokSet.mem t (d.terms.foldr (fun tp acc => TokSet.insert tp.tok acc) []) = true →
      TokSet.mem t (lpT.get lid).first = true := by
    intro d hd hm
    subst hd
    rcases mem_foldr_insert_terms _ t hm with ⟨tp, hM, rfl⟩
    exact prodsWellTyped_term_mem_first (hSt.loopsTyped lid) hM
  exact hGo _ (closeLoops_lookup_val st.loops lid) ht

private theorem ntNullable_imp_tp {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ph ntT lpT) {r : Type} (nid : Idx st.ntSig r)
    (hN : DGNF.ntNullable (DGNFNorm.closeNTs st.nts) nid = true) :
    (ntT.get nid).nullable = true := by
  unfold DGNF.ntNullable at hN
  rw [closeNTs_lookup_val st.nts nid] at hN
  exact (hSt.ntsTyped nid).1 hN

private theorem seqFirst_disjoint_flast {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ph ntT lpT) :
    {x y : Type} → (s : NTSeq st.ntSig st.loopSig arr x y) →
    ∀ {q : Tp Tok} {c : Tok}, TokSet.mem c q.first = true → seqValid ntT lpT q s →
    ∀ t, TokSet.mem t (DGNF.seqFirst (DGNFNorm.closeNTs st.nts) (DGNFNorm.closeLoops st.loops) s) = true →
         TokSet.mem t q.flast = true → False
  | _, _, .nil, _, _, _, _, _, ht, _ => by cases ht
  | _, _, .map _ rest, _, _, hc, hV, t, ht, hFl =>
    seqFirst_disjoint_flast hSt rest hc hV t ht hFl
  | _, _, .cons nid rest, q, c, hc, hV, t, ht, hFl => by
    rcases hV with ⟨hNe, hSep, hR⟩
    unfold DGNF.seqFirst at ht
    cases hN : DGNF.ntNullable (DGNFNorm.closeNTs st.nts) nid with
    | false =>
      simp only [hN, Bool.false_eq_true, ↓reduceIte] at ht
      exact Tp.seqSeparable_disjoint_flast_first hSep t ⟨hFl, mem_ntFirst_sub hSt nid ht⟩
    | true =>
      simp only [hN, ↓reduceIte, TokSet.mem_union, Bool.or_eq_true] at ht
      rcases ht with h1 | h2
      · exact Tp.seqSeparable_disjoint_flast_first hSep t ⟨hFl, mem_ntFirst_sub hSt nid h1⟩
      · have hNq := ntNullable_imp_tp hSt nid hN
        have hFl' := mem_flast_tConcat_of_left_flast (Tp.isEmpty_false_of_mem_first hc) hNe hNq hFl
        exact seqFirst_disjoint_flast hSt rest (mem_first_tConcat hc hNe) hR t h2 hFl'
  | _, _, .loop lid rest, q, c, hc, hV, t, ht, hFl => by
    rcases hV with ⟨hSep, hR⟩
    unfold DGNF.seqFirst at ht
    simp only [TokSet.mem_union, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · exact Tp.separable_disjoint_flast_first hSep t ⟨hFl, mem_loopFirst_sub hSt lid h1⟩
    · have hEs : Tp.isEmptyType (Tp.tStar (lpT.get lid)) = false := by simp [Tp.isEmptyType, Tp.tStar]
      have hFl' := mem_flast_tConcat_of_left_flast (Tp.isEmpty_false_of_mem_first hc) hEs rfl hFl
      exact seqFirst_disjoint_flast hSt rest (mem_first_tConcat hc hEs) hR t h2 hFl'

private theorem tokSet_inter_eq_nil {s1 s2 : TokSet Tok}
    (hDisj : ∀ t, TokSet.mem t s1 = true → TokSet.mem t s2 = true → False) :
    TokSet.inter s1 s2 = [] := by
  cases h : TokSet.inter s1 s2 with
  | nil => rfl
  | cons t _ =>
    exfalso
    have hm : TokSet.mem t (TokSet.inter s1 s2) = true := by rw [h]; simp [TokSet.mem]
    rw [TokSet.mem_inter, Bool.and_eq_true] at hm
    exact hDisj t hm.1 hm.2

private theorem checkSeqGuarded_eq_nil [TokenName Tok]
    {st : OpenState arr Tok Payload} {ph : NTPred st.ntSig}
    {ntT : NTTypeMap Tok st.ntSig} {lpT : LoopTypeMap Tok st.loopSig}
    (hSt : StateTyped st ph ntT lpT) (owner : Nat) :
    {x y : Type} → (s : NTSeq st.ntSig st.loopSig arr x y) →
    ∀ {p : Tp Tok} {c : Tok}, TokSet.mem c p.first = true → seqValid ntT lpT p s →
    DGNF.checkSeqGuarded (DGNFNorm.closeNTs st.nts) (DGNFNorm.closeLoops st.loops) owner s = []
  | _, _, .nil, _, _, _, _ => rfl
  | _, _, .map _ rest, _, _, hc, hV => checkSeqGuarded_eq_nil hSt owner rest hc hV
  | _, _, .cons nid rest, p, c, hc, hV => by
    rcases hV with ⟨hNe, _, hR⟩
    unfold DGNF.checkSeqGuarded
    have hTail := checkSeqGuarded_eq_nil hSt owner rest (mem_first_tConcat hc hNe) hR
    rw [hTail, List.append_nil]
    cases hN : DGNF.ntNullable (DGNFNorm.closeNTs st.nts) nid with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      have hNq := ntNullable_imp_tp hSt nid hN
      have hOvNil : TokSet.inter (DGNF.ntFirst (DGNFNorm.closeNTs st.nts) nid)
          (DGNF.seqFirst (DGNFNorm.closeNTs st.nts) (DGNFNorm.closeLoops st.loops) rest) = [] :=
        tokSet_inter_eq_nil fun t h1 h2 =>
          seqFirst_disjoint_flast hSt rest (mem_first_tConcat hc hNe) hR t h2
            (mem_flast_tConcat_of_right_first (Tp.isEmpty_false_of_mem_first hc) hNe hNq
              (mem_ntFirst_sub hSt nid h1))
      rw [hOvNil]; rfl
  | _, _, .loop lid rest, p, c, hc, hV => by
    rcases hV with ⟨_, hR⟩
    unfold DGNF.checkSeqGuarded
    have hEs : Tp.isEmptyType (Tp.tStar (lpT.get lid)) = false := by simp [Tp.isEmptyType, Tp.tStar]
    have hTail := checkSeqGuarded_eq_nil hSt owner rest (mem_first_tConcat hc hEs) hR
    rw [hTail, List.append_nil]
    have hOvNil : TokSet.inter (DGNF.loopFirst (DGNFNorm.closeLoops st.loops) lid)
        (DGNF.seqFirst (DGNFNorm.closeNTs st.nts) (DGNFNorm.closeLoops st.loops) rest) = [] :=
      tokSet_inter_eq_nil fun t h1 h2 =>
        seqFirst_disjoint_flast hSt rest (mem_first_tConcat hc hEs) hR t h2
          (mem_flast_tConcat_of_right_first (Tp.isEmpty_false_of_mem_first hc) hEs rfl
            (mem_loopFirst_sub hSt lid h1))
    rw [hOvNil]; rfl

private theorem checkDistinct_eq_nil [TokenName Tok] {ns ls : List Type} {r : Type}
    (owner : Nat) :
    (seen : TokSet Tok) → (ps : List (TermProd ns ls arr Tok Payload r)) →
    (ps.map (·.tok)).Nodup →
    (∀ tp ∈ ps, seen.contains tp.tok = false) →
    DGNF.checkDistinct owner seen ps = []
  | _, [], _, _ => rfl
  | seen, tp :: ps, hNd, hFresh => by
    simp only [DGNF.checkDistinct, hFresh tp (List.Mem.head _), Bool.false_eq_true, ↓reduceIte]
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases hNd with ⟨hNotIn, hRestNd⟩
    refine checkDistinct_eq_nil owner (tp.tok :: seen) ps hRestNd fun tp' hM => ?_
    have hNe : tp'.tok ≠ tp.tok := fun hEq =>
      hNotIn (List.mem_map.mpr ⟨tp', hM, hEq⟩)
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨hNe, hFresh tp' (List.Mem.tail _ hM)⟩

private theorem flatMap_eq_nil_of_all {α : Type u} {β : Type v} {f : α → List β} {xs : List α}
    (h : ∀ x ∈ xs, f x = []) : xs.flatMap f = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem validateNTs_eq_nil [TokenName Tok] {ns ls : List Type}
    (allNTs : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (allLoops : HList (ClosedLoopDef ns ls arr Tok Payload) ls) :
    {sig : List Type} → (idx : Nat) →
    (ds : HList (ClosedNTDef ns ls arr Tok Payload) sig) →
    (∀ {r} (i : Idx sig r),
      ((HList.lookup i ds).terms.map (·.tok)).Nodup ∧
      ∀ tp ∈ (HList.lookup i ds).terms, ∀ owner,
        DGNF.checkSeqGuarded allNTs allLoops owner tp.seq = []) →
    DGNF.validateNTs allNTs allLoops idx ds = []
  | [], _, .nil, _ => rfl
  | _ :: _, idx, .cons d ds, hAll => by
    simp only [DGNF.validateNTs]
    have ⟨hNd, hSeq⟩ := hAll .here
    have hFM : d.terms.flatMap (fun tp => DGNF.checkSeqGuarded allNTs allLoops idx tp.seq) = [] :=
      flatMap_eq_nil_of_all (fun tp hm => hSeq tp hm idx)
    rw [checkDistinct_eq_nil idx [] d.terms hNd (fun _ _ => rfl), hFM,
        validateNTs_eq_nil allNTs allLoops (idx + 1) ds (fun i => hAll (.there i))]
    rfl

private theorem validateLoops_eq_nil [TokenName Tok] {ns ls : List Type}
    (allNTs : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (allLoops : HList (ClosedLoopDef ns ls arr Tok Payload) ls) :
    {sig : List Type} → (idx : Nat) →
    (ds : HList (ClosedLoopDef ns ls arr Tok Payload) sig) →
    (∀ {acc} (i : Idx sig acc),
      ((HList.lookup i ds).terms.map (·.tok)).Nodup ∧
      ∀ tp ∈ (HList.lookup i ds).terms, ∀ owner,
        DGNF.checkSeqGuarded allNTs allLoops owner tp.seq = []) →
    DGNF.validateLoops allNTs allLoops idx ds = []
  | [], _, .nil, _ => rfl
  | _ :: _, idx, .cons d ds, hAll => by
    simp only [DGNF.validateLoops]
    have ⟨hNd, hSeq⟩ := hAll .here
    have hFM : d.terms.flatMap (fun tp => DGNF.checkSeqGuarded allNTs allLoops idx tp.seq) = [] :=
      flatMap_eq_nil_of_all (fun tp hm => hSeq tp hm idx)
    rw [checkDistinct_eq_nil idx [] d.terms hNd (fun _ _ => rfl), hFM,
        validateLoops_eq_nil allNTs allLoops (idx + 1) ds (fun i => hAll (.there i))]
    rfl

-- ---------------------------------------------------------------------------
-- 7. Public Exports (`norm_no_leftover_vars` & Theorem 3.7)
-- ---------------------------------------------------------------------------

private theorem initStateTyped :
    StateTyped (arr := arr) (Tok := Tok) (Payload := Payload)
      ⟨[], [], .nil, .nil⟩ (NTPred.empty []) NTTypeMap.empty LoopTypeMap.empty :=
  { ntsTyped := fun i => by cases i
    loopsTyped := fun l => by cases l
    ntVarsArePh := fun i => by cases i
    loopVarsArePh := fun l => by cases l
    ntVarsDag := fun i => by cases i }

/--
**No Leftover Placeholders (`norm_no_leftover_vars`, `flap` Lemma 3.4 / Theorem 3.3)**:
Normalizing any closed `CheckedGrammar` eliminates every placeholder variable production
from every nonterminal and loop definition, justifying the totality of `DGNFNorm.normalize`.
-/
theorem norm_no_leftover_vars [Action arr]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    let res := DGNFNorm.norm ⟨[], [], .nil, .nil⟩ .nil cg.ann
    (∀ {r} (nid : Idx res.st.ntSig r), (HList.lookup nid res.st.nts).vars = []) ∧
    (∀ {acc} (lid : Idx res.st.loopSig acc), (HList.lookup lid res.st.loops).vars = []) := by
  intro res
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  have hInitEnv : EnvTyped initSt (NTPred.empty []) NTTypeMap.empty .nil .nil :=
    fun i => by cases i
  rcases norm_typed cg.hAnn initSt (NTPred.empty []) NTTypeMap.empty LoopTypeMap.empty .nil initStateTyped hInitEnv with
    ⟨_, ph', _, _, hPost⟩
  have hNoPh : ∀ {r} (nid : Idx res.st.ntSig r), ph'.get nid = false := by
    intro r nid
    cases hP : ph'.get nid with
    | false => rfl
    | true => rcases hPost.phFresh nid hP with ⟨old, _⟩; cases old
  refine ⟨fun nid => ?_, fun lid => ?_⟩
  · cases hV : (HList.lookup nid res.st.nts).vars with
    | nil => rfl
    | cons vp _ =>
      have hPh := hPost.hTyped.ntVarsArePh nid vp (by rw [hV]; exact List.Mem.head _)
      rw [hNoPh vp.varId] at hPh; cases hPh
  · cases hV : (HList.lookup lid res.st.loops).vars with
    | nil => rfl
    | cons vp _ =>
      have hPh := hPost.hTyped.loopVarsArePh lid vp (by rw [hV]; exact List.Mem.head _)
      rw [hNoPh vp.varId] at hPh; cases hPh

-- ---------------------------------------------------------------------------
-- Compaction (`DGNF.inlinePureEps`, `DGNF.pruneUnreachable`, `DGNF.compact`)
-- Preservation of Determinism (`Nodup`) and Guarded ε-Productions
-- ---------------------------------------------------------------------------

theorem lookup_buildHListOption {F : Type → Type 1} :
    {kept : List Type} → {mk : ∀ {r}, Idx kept r → Option (F r)} →
    {res : HList F kept} →
    DGNF.buildHListOption kept mk = some res →
    ∀ {r} (i : Idx kept r), mk i = some (HList.lookup i res)
  | [], _, _, _, _, i => nomatch i
  | _ :: rest, mk, res, hEq, _, i => by
    unfold DGNF.buildHListOption at hEq
    cases hx : mk .here with
    | none => simp [hx] at hEq
    | some x =>
      cases hxs : DGNF.buildHListOption rest (fun j => mk (.there j)) with
      | none => simp [hx, hxs] at hEq
      | some xs =>
        simp [hx, hxs] at hEq
        subst hEq
        cases i with
        | here => exact hx
        | there j => exact lookup_buildHListOption hxs j

omit [DecidableEq Tok] in
theorem projectTerms_map_tok {ns ns' ls ls' : List Type} {r : Type}
    {pNT : ∀ {x}, Idx ns x → Option (Idx ns' x)}
    {pLoop : ∀ {a}, Idx ls a → Option (Idx ls' a)}
    {ts : List (TermProd ns ls arr Tok Payload r)}
    {ts' : List (TermProd ns' ls' arr Tok Payload r)}
    (h : DGNF.projectTerms pNT pLoop ts = some ts') :
    ts'.map (·.tok) = ts.map (·.tok) := by
  induction ts generalizing ts' with
  | nil =>
    simp only [DGNF.projectTerms, Option.some.injEq] at h
    subst h; rfl
  | cons tp rest ih =>
    simp only [DGNF.projectTerms] at h
    cases hTp : tp.project pNT pLoop with
    | none => simp [hTp] at h
    | some tp' =>
      cases hR : DGNF.projectTerms pNT pLoop rest with
      | none => simp [hTp, hR] at h
      | some rest' =>
        simp [hTp, hR] at h
        subst h
        unfold TermProd.project at hTp
        cases hS : tp.seq.project pNT pLoop with
        | none => simp [hS] at hTp
        | some s' =>
          simp [hS] at hTp
          subst hTp
          simp [ih hR]

omit [DecidableEq Tok] in
theorem projectTerms_mem_mp {ns ns' ls ls' : List Type} {r : Type}
    {pNT : ∀ {x}, Idx ns x → Option (Idx ns' x)}
    {pLoop : ∀ {a}, Idx ls a → Option (Idx ls' a)}
    {ts : List (TermProd ns ls arr Tok Payload r)}
    {ts' : List (TermProd ns' ls' arr Tok Payload r)}
    (h : DGNF.projectTerms pNT pLoop ts = some ts')
    {tp' : TermProd ns' ls' arr Tok Payload r} (hMem : tp' ∈ ts') :
    ∃ tp ∈ ts, tp.project pNT pLoop = some tp' := by
  induction ts generalizing ts' with
  | nil =>
    simp only [DGNF.projectTerms, Option.some.injEq] at h
    subst h; cases hMem
  | cons tp rest ih =>
    simp only [DGNF.projectTerms] at h
    cases hTp : tp.project pNT pLoop with
    | none => simp [hTp] at h
    | some tp0 =>
      cases hR : DGNF.projectTerms pNT pLoop rest with
      | none => simp [hTp, hR] at h
      | some rest' =>
        simp [hTp, hR] at h
        subst h
        cases hMem with
        | head => exact ⟨tp, List.Mem.head _, hTp⟩
        | tail _ hT =>
          rcases ih hR hT with ⟨tp1, hM1, hP1⟩
          exact ⟨tp1, List.Mem.tail _ hM1, hP1⟩

private theorem inlinePureEps_ntFirst [Action arr] (g : DGNF arr Tok Payload α)
    {r : Type} (nid : Idx g.ntSig r) :
    DGNF.ntFirst (DGNF.inlinePureEps g).nts nid = DGNF.ntFirst g.nts nid := by
  simp only [DGNF.ntFirst, DGNF.inlinePureEps, lookup_hlist_map]
  induction (HList.lookup nid g.nts).terms with
  | nil => rfl
  | cons tp rest ih => simp [ih]

omit [DecidableEq Tok] in
private theorem inlinePureEps_ntNullable [Action arr] (g : DGNF arr Tok Payload α)
    {r : Type} (nid : Idx g.ntSig r) :
    DGNF.ntNullable (DGNF.inlinePureEps g).nts nid = DGNF.ntNullable g.nts nid := by
  simp only [DGNF.ntNullable, DGNF.inlinePureEps, lookup_hlist_map]

private theorem inlinePureEps_loopFirst [Action arr] (g : DGNF arr Tok Payload α)
    {acc : Type} (lid : Idx g.loopSig acc) :
    DGNF.loopFirst (DGNF.inlinePureEps g).loops lid = DGNF.loopFirst g.loops lid := by
  have hLk := lookup_hlist_map (fun {acc} (d : ClosedLoopDef g.ntSig g.loopSig arr Tok Payload acc) =>
    { d with terms := d.terms.map fun (tp : TermProd g.ntSig g.loopSig arr Tok Payload d.elem) =>
        ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ }) lid g.loops
  have hGo : ∀ (d : ClosedLoopDef g.ntSig g.loopSig arr Tok Payload acc),
      d = { (HList.lookup lid g.loops) with
            terms := (HList.lookup lid g.loops).terms.map fun (tp : TermProd g.ntSig g.loopSig arr Tok Payload (HList.lookup lid g.loops).elem) =>
              ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ } →
      d.terms.foldr (fun tp acc => TokSet.insert tp.tok acc) [] = DGNF.loopFirst g.loops lid := by
    intro d hd; subst hd
    simp only [DGNF.loopFirst]
    induction (HList.lookup lid g.loops).terms with
    | nil => rfl
    | cons tp rest ih => simp [ih]
  exact hGo _ hLk

private theorem inlinePureEps_seqFirst [Action arr] (g : DGNF arr Tok Payload α) :
    {x y : Type} → (s : NTSeq g.ntSig g.loopSig arr x y) →
    DGNF.seqFirst (DGNF.inlinePureEps g).nts (DGNF.inlinePureEps g).loops (DGNF.inlinePureEpsSeq g.nts s) =
      DGNF.seqFirst g.nts g.loops s
  | _, _, .nil => rfl
  | _, _, .map _ rest => inlinePureEps_seqFirst g rest
  | _, _, .loop lid rest => by
    simp only [DGNF.inlinePureEpsSeq, DGNF.seqFirst, inlinePureEps_loopFirst, inlinePureEps_seqFirst g rest]
  | _, _, .cons nid rest => by
    simp only [DGNF.inlinePureEpsSeq]
    cases hT : (HList.lookup nid g.nts).terms with
    | nil =>
      cases hE : (HList.lookup nid g.nts).eps with
      | none =>
        simp only [DGNF.seqFirst, inlinePureEps_ntFirst, inlinePureEps_ntNullable,
          inlinePureEps_seqFirst g rest]
      | some e =>
        simp only [DGNF.seqFirst, DGNF.ntFirst, DGNF.ntNullable, hT, hE,
          List.foldr_nil, Option.isSome_some, ↓reduceIte, TokSet.union,
          inlinePureEps_seqFirst g rest]
    | cons _ _ =>
      simp only [DGNF.seqFirst, inlinePureEps_ntFirst, inlinePureEps_ntNullable,
        inlinePureEps_seqFirst g rest]

private theorem inlinePureEps_checkSeqGuarded [Action arr] [TokenName Tok]
    (g : DGNF arr Tok Payload α) (owner : Nat) :
    {x y : Type} → (s : NTSeq g.ntSig g.loopSig arr x y) →
    DGNF.checkSeqGuarded (DGNF.inlinePureEps g).nts (DGNF.inlinePureEps g).loops owner
        (DGNF.inlinePureEpsSeq g.nts s) =
      DGNF.checkSeqGuarded g.nts g.loops owner s
  | _, _, .nil => rfl
  | _, _, .map _ rest => inlinePureEps_checkSeqGuarded g owner rest
  | _, _, .loop lid rest => by
    simp only [DGNF.inlinePureEpsSeq, DGNF.checkSeqGuarded, inlinePureEps_loopFirst,
      inlinePureEps_seqFirst, inlinePureEps_checkSeqGuarded g owner rest]
  | _, _, .cons nid rest => by
    simp only [DGNF.inlinePureEpsSeq]
    cases hT : (HList.lookup nid g.nts).terms with
    | nil =>
      cases hE : (HList.lookup nid g.nts).eps with
      | none =>
        simp only [DGNF.checkSeqGuarded, inlinePureEps_ntFirst, inlinePureEps_ntNullable,
          inlinePureEps_seqFirst, inlinePureEps_checkSeqGuarded g owner rest]
      | some e =>
        simp only [DGNF.checkSeqGuarded, DGNF.ntFirst, DGNF.ntNullable, hT, hE,
          List.foldr_nil, Option.isSome_some, ↓reduceIte, TokSet.inter, List.filter_nil,
          List.map_nil, List.nil_append, inlinePureEps_checkSeqGuarded g owner rest]
    | cons _ _ =>
      simp only [DGNF.checkSeqGuarded, inlinePureEps_ntFirst, inlinePureEps_ntNullable,
        inlinePureEps_seqFirst, inlinePureEps_checkSeqGuarded g owner rest]

private theorem subSig_project_seqFirst
    {ns ls : List Type}
    (subNT : DGNF.SubSig ns) (subLoop : DGNF.SubSig ls)
    (nts : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (loops : HList (ClosedLoopDef ns ls arr Tok Payload) ls)
    (nts' : HList (ClosedNTDef subNT.kept subLoop.kept arr Tok Payload) subNT.kept)
    (loops' : HList (ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload) subLoop.kept)
    (hNTF : ∀ {r} (nid' : Idx subNT.kept r),
      DGNF.ntFirst nts' nid' = DGNF.ntFirst nts (subNT.embed nid'))
    (hNTN : ∀ {r} (nid' : Idx subNT.kept r),
      DGNF.ntNullable nts' nid' = DGNF.ntNullable nts (subNT.embed nid'))
    (hLF : ∀ {acc} (lid' : Idx subLoop.kept acc),
      DGNF.loopFirst loops' lid' = DGNF.loopFirst loops (subLoop.embed lid')) :
    {x y : Type} → (s : NTSeq ns ls arr x y) → (s' : NTSeq subNT.kept subLoop.kept arr x y) →
    s.project subNT.proj subLoop.proj = some s' →
    DGNF.seqFirst nts' loops' s' = DGNF.seqFirst nts loops s := by
  intro x y s
  induction s with
  | nil =>
    intro s' h; simp only [NTSeq.project, Option.some.injEq] at h; subst h; rfl
  | map _ rest ih =>
    intro s' h
    simp only [NTSeq.project] at h
    cases hR : rest.project subNT.proj subLoop.proj with
    | none => simp [hR] at h
    | some rest' =>
      simp [hR] at h; subst h
      exact ih rest' hR
  | cons nid rest ih =>
    intro s' h
    simp only [NTSeq.project] at h
    cases hN : subNT.proj nid with
    | none => simp [hN] at h
    | some nid' =>
      cases hR : rest.project subNT.proj subLoop.proj with
      | none => simp [hN, hR] at h
      | some rest' =>
        simp [hN, hR] at h; subst h
        have hEmb := subNT.embed_proj nid nid' hN
        simp only [DGNF.seqFirst, hNTF nid', hNTN nid', hEmb, ih rest' hR]
  | loop lid rest ih =>
    intro s' h
    simp only [NTSeq.project] at h
    cases hL : subLoop.proj lid with
    | none => simp [hL] at h
    | some lid' =>
      cases hR : rest.project subNT.proj subLoop.proj with
      | none => simp [hL, hR] at h
      | some rest' =>
        simp [hL, hR] at h; subst h
        have hEmb := subLoop.embed_proj lid lid' hL
        simp only [DGNF.seqFirst, hLF lid', hEmb, ih rest' hR]

private theorem subSig_project_checkSeqGuarded [TokenName Tok]
    {ns ls : List Type}
    (subNT : DGNF.SubSig ns) (subLoop : DGNF.SubSig ls)
    (nts : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (loops : HList (ClosedLoopDef ns ls arr Tok Payload) ls)
    (nts' : HList (ClosedNTDef subNT.kept subLoop.kept arr Tok Payload) subNT.kept)
    (loops' : HList (ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload) subLoop.kept)
    (hNTF : ∀ {r} (nid' : Idx subNT.kept r), DGNF.ntFirst nts' nid' = DGNF.ntFirst nts (subNT.embed nid'))
    (hNTN : ∀ {r} (nid' : Idx subNT.kept r), DGNF.ntNullable nts' nid' = DGNF.ntNullable nts (subNT.embed nid'))
    (hLF : ∀ {acc} (lid' : Idx subLoop.kept acc), DGNF.loopFirst loops' lid' = DGNF.loopFirst loops (subLoop.embed lid'))
    (owner : Nat) :
    {x y : Type} → (s : NTSeq ns ls arr x y) → (s' : NTSeq subNT.kept subLoop.kept arr x y) →
    s.project subNT.proj subLoop.proj = some s' →
    DGNF.checkSeqGuarded nts' loops' owner s' = DGNF.checkSeqGuarded nts loops owner s := by
  have hSF : ∀ {x y} (s : NTSeq ns ls arr x y) (s' : NTSeq subNT.kept subLoop.kept arr x y),
      s.project subNT.proj subLoop.proj = some s' →
      DGNF.seqFirst nts' loops' s' = DGNF.seqFirst nts loops s :=
    fun s s' h => subSig_project_seqFirst subNT subLoop nts loops nts' loops' hNTF hNTN hLF s s' h
  intro x y s
  induction s with
  | nil =>
    intro s' h; simp only [NTSeq.project, Option.some.injEq] at h; subst h; rfl
  | map _ rest ih =>
    intro s' h
    simp only [NTSeq.project] at h
    cases hR : rest.project subNT.proj subLoop.proj with
    | none => simp [hR] at h
    | some rest' =>
      simp [hR] at h; subst h
      exact ih rest' hR
  | cons nid rest ih =>
    intro s' h
    simp only [NTSeq.project] at h
    cases hN : subNT.proj nid with
    | none => simp [hN] at h
    | some nid' =>
      cases hR : rest.project subNT.proj subLoop.proj with
      | none => simp [hN, hR] at h
      | some rest' =>
        simp [hN, hR] at h; subst h
        have hEmb := subNT.embed_proj nid nid' hN
        simp only [DGNF.checkSeqGuarded, hNTF nid', hNTN nid', hEmb, hSF rest rest' hR, ih rest' hR]
  | loop lid rest ih =>
    intro s' h
    simp only [NTSeq.project] at h
    cases hL : subLoop.proj lid with
    | none => simp [hL] at h
    | some lid' =>
      cases hR : rest.project subNT.proj subLoop.proj with
      | none => simp [hL, hR] at h
      | some rest' =>
        simp [hL, hR] at h; subst h
        have hEmb := subLoop.embed_proj lid lid' hL
        simp only [DGNF.checkSeqGuarded, hLF lid', hEmb, hSF rest rest' hR, ih rest' hR]

theorem pruneUnreachable_preserves_nodup_and_guarded [TokenName Tok]
    {α : Type} (g : DGNF arr Tok Payload α)
    (hNdNT : ∀ {r} (nid : Idx g.ntSig r), ((HList.lookup nid g.nts).terms.map (·.tok)).Nodup)
    (hNdLoop : ∀ {acc} (lid : Idx g.loopSig acc), ((HList.lookup lid g.loops).terms.map (·.tok)).Nodup)
    (hGuNT : ∀ {r} (nid : Idx g.ntSig r) tp, tp ∈ (HList.lookup nid g.nts).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = [])
    (hGuLoop : ∀ {acc} (lid : Idx g.loopSig acc) tp, tp ∈ (HList.lookup lid g.loops).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = []) :
    let g' := DGNF.pruneUnreachable g
    (∀ {r} (nid : Idx g'.ntSig r), ((HList.lookup nid g'.nts).terms.map (·.tok)).Nodup) ∧
    (∀ {acc} (lid : Idx g'.loopSig acc), ((HList.lookup lid g'.loops).terms.map (·.tok)).Nodup) ∧
    (∀ {r} (nid : Idx g'.ntSig r) tp, tp ∈ (HList.lookup nid g'.nts).terms →
      ∀ owner, DGNF.checkSeqGuarded g'.nts g'.loops owner tp.seq = []) ∧
    (∀ {acc} (lid : Idx g'.loopSig acc) tp, tp ∈ (HList.lookup lid g'.loops).terms →
      ∀ owner, DGNF.checkSeqGuarded g'.nts g'.loops owner tp.seq = []) := by
  dsimp only [DGNF.pruneUnreachable]
  let subNT := DGNF.SubSig.ofMask g.ntSig (DGNF.computeReachable g).1
  let subLoop := DGNF.SubSig.ofMask g.loopSig (DGNF.computeReachable g).2
  change
    (∀ {r} (nid : Idx ((do
        let start' ← subNT.proj g.start
        let nts' ← DGNF.buildHListOption subNT.kept (fun i =>
          DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed i) g.nts))
        let loops' ← DGNF.buildHListOption subLoop.kept (fun i =>
          DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed i) g.loops))
        return ({ ntSig := subNT.kept, loopSig := subLoop.kept, start := start', nts := nts', loops := loops' } : DGNF arr Tok Payload α)).getD g).ntSig r), _) ∧ _
  cases hStart : subNT.proj g.start with
  | none =>
    simp only [bind, Option.bind, Option.getD]
    exact ⟨hNdNT, hNdLoop, hGuNT, hGuLoop⟩
  | some start' =>
    cases hNTs : DGNF.buildHListOption subNT.kept (fun i =>
        DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed i) g.nts)) with
    | none =>
      simp only [bind, Option.bind, Option.getD]
      exact ⟨hNdNT, hNdLoop, hGuNT, hGuLoop⟩
    | some nts' =>
      cases hLoops : DGNF.buildHListOption subLoop.kept (fun i =>
          DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed i) g.loops)) with
      | none =>
        simp only [bind, Option.bind, Option.getD]
        exact ⟨hNdNT, hNdLoop, hGuNT, hGuLoop⟩
      | some loops' =>
        simp only [bind, Option.bind, pure, Option.getD]
        have hNTDef : ∀ {r} (nid' : Idx subNT.kept r),
            DGNF.projectNTDef subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts) =
              some (HList.lookup nid' nts') := fun nid' => lookup_buildHListOption hNTs nid'
        have hLoopDef : ∀ {acc} (lid' : Idx subLoop.kept acc),
            DGNF.projectLoopDef subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops) =
              some (HList.lookup lid' loops') := fun lid' => lookup_buildHListOption hLoops lid'
        have hNTF : ∀ {r} (nid' : Idx subNT.kept r),
            DGNF.ntFirst nts' nid' = DGNF.ntFirst g.nts (subNT.embed nid') := by
          intro r nid'
          have hd := hNTDef nid'
          unfold DGNF.projectNTDef at hd
          cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts).terms with
          | none => simp [hT] at hd
          | some ts' =>
            simp [hT] at hd
            have hTok := projectTerms_map_tok hT
            simp only [DGNF.ntFirst, ← hd]
            have hFold : ∀ {T1 T2 : Type 1} (f1 : T1 → Tok) (f2 : T2 → Tok) (l1 : List T1) (l2 : List T2),
                l1.map f1 = l2.map f2 →
                l1.foldr (fun x acc => TokSet.insert (f1 x) acc) [] =
                l2.foldr (fun x acc => TokSet.insert (f2 x) acc) [] := by
              intro T1 T2 f1 f2 l1
              induction l1 with
              | nil => intro l2 h; cases l2 <;> simp at h ⊢
              | cons a as ih =>
                intro l2 h; cases l2 with
                | nil => simp at h
                | cons b bs =>
                  simp only [List.map_cons, List.cons.injEq] at h
                  simp only [List.foldr_cons, h.1, ih bs h.2]
            exact hFold TermProd.tok TermProd.tok ts' _ hTok
        have hNTN : ∀ {r} (nid' : Idx subNT.kept r),
            DGNF.ntNullable nts' nid' = DGNF.ntNullable g.nts (subNT.embed nid') := by
          intro r nid'
          have hd := hNTDef nid'
          unfold DGNF.projectNTDef at hd
          cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts).terms with
          | none => simp [hT] at hd
          | some ts' =>
            simp [hT] at hd
            simp only [DGNF.ntNullable, ← hd]
        have hLF : ∀ {acc} (lid' : Idx subLoop.kept acc),
            DGNF.loopFirst loops' lid' = DGNF.loopFirst g.loops (subLoop.embed lid') := by
          intro acc lid'
          have hd := hLoopDef lid'
          unfold DGNF.projectLoopDef at hd
          cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops).terms with
          | none => simp [hT] at hd
          | some ts' =>
            simp [hT] at hd
            have hTok := projectTerms_map_tok hT
            have hGo : ∀ (d : ClosedLoopDef subNT.kept subLoop.kept arr Tok Payload acc),
                d = { label := (HList.lookup (subLoop.embed lid') g.loops).label
                      elem := (HList.lookup (subLoop.embed lid') g.loops).elem
                      step := (HList.lookup (subLoop.embed lid') g.loops).step
                      terms := ts' } →
                d.terms.foldr (fun tp acc => TokSet.insert tp.tok acc) [] =
                  DGNF.loopFirst g.loops (subLoop.embed lid') := by
              intro d hEqD; subst hEqD
              simp only [DGNF.loopFirst]
              have hFold : ∀ {T1 T2 : Type 1} (f1 : T1 → Tok) (f2 : T2 → Tok) (l1 : List T1) (l2 : List T2),
                  l1.map f1 = l2.map f2 →
                  l1.foldr (fun x acc => TokSet.insert (f1 x) acc) [] =
                  l2.foldr (fun x acc => TokSet.insert (f2 x) acc) [] := by
                intro T1 T2 f1 f2 l1
                induction l1 with
                | nil => intro l2 h; cases l2 <;> simp at h ⊢
                | cons a as ih =>
                  intro l2 h; cases l2 with
                  | nil => simp at h
                  | cons b bs =>
                    simp only [List.map_cons, List.cons.injEq] at h
                    simp only [List.foldr_cons, h.1, ih bs h.2]
              exact hFold TermProd.tok TermProd.tok ts' _ hTok
            exact hGo (HList.lookup lid' loops') hd.symm
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro r nid'
          have hd := hNTDef nid'
          unfold DGNF.projectNTDef at hd
          cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts).terms with
          | none => simp [hT] at hd
          | some ts' =>
            simp [hT] at hd
            rw [← hd]
            dsimp only
            rw [projectTerms_map_tok hT]
            exact hNdNT (subNT.embed nid')
        · intro acc lid'
          have hd := hLoopDef lid'
          unfold DGNF.projectLoopDef at hd
          cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subLoop.embed lid') g.loops).terms with
          | none => simp [hT] at hd
          | some ts' =>
            simp [hT] at hd
            rw [← hd]
            dsimp only
            rw [projectTerms_map_tok hT]
            exact hNdLoop (subLoop.embed lid')
        · intro r nid' tp' hMem owner
          have hd := hNTDef nid'
          unfold DGNF.projectNTDef at hd
          cases hT : DGNF.projectTerms subNT.proj subLoop.proj (HList.lookup (subNT.embed nid') g.nts).terms with
          | none => simp [hT] at hd
          | some ts' =>
            simp [hT] at hd
            rw [← hd] at hMem
            rcases projectTerms_mem_mp hT hMem with ⟨tp, hTp, hProj⟩
            unfold TermProd.project at hProj
            cases hS : tp.seq.project subNT.proj subLoop.proj with
            | none => simp [hS] at hProj
            | some s' =>
              simp [hS] at hProj
              subst hProj
              rw [subSig_project_checkSeqGuarded subNT subLoop g.nts g.loops nts' loops' hNTF hNTN hLF owner tp.seq s' hS]
              exact hGuNT (subNT.embed nid') tp hTp owner
        · intro acc lid' tp' hMem owner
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
                  DGNF.checkSeqGuarded nts' loops' owner tp0.seq = [] := by
              intro d hEqD tp0 hM0
              subst hEqD
              rcases projectTerms_mem_mp hT hM0 with ⟨tp, hTp, hProj⟩
              unfold TermProd.project at hProj
              cases hS : tp.seq.project subNT.proj subLoop.proj with
              | none => simp [hS] at hProj
              | some s' =>
                simp [hS] at hProj
                subst hProj
                rw [subSig_project_checkSeqGuarded subNT subLoop g.nts g.loops nts' loops' hNTF hNTN hLF owner tp.seq s' hS]
                exact hGuLoop (subLoop.embed lid') tp hTp owner
            exact hGo (HList.lookup lid' loops') hd.symm tp' hMem

private theorem normalizeRaw_dgnf_nodup [Action arr]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    let g := DGNFNorm.normalizeRaw cg
    (∀ {r} (nid : Idx g.ntSig r), ((HList.lookup nid g.nts).terms.map (·.tok)).Nodup) ∧
    (∀ {acc} (lid : Idx g.loopSig acc), ((HList.lookup lid g.loops).terms.map (·.tok)).Nodup) := by
  dsimp only [DGNFNorm.normalizeRaw]
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := DGNFNorm.norm initSt .nil cg.ann
  have hInitEnv : EnvTyped initSt (NTPred.empty []) NTTypeMap.empty .nil .nil :=
    fun i => by cases i
  rcases norm_typed cg.hAnn initSt (NTPred.empty []) NTTypeMap.empty LoopTypeMap.empty .nil initStateTyped hInitEnv with
    ⟨_, _, _, _, hPost⟩
  refine ⟨fun nid => ?_, fun lid => ?_⟩
  · change ((HList.lookup nid (DGNFNorm.closeNTs res.st.nts)).terms.map (·.tok)).Nodup
    rw [closeNTs_lookup_val res.st.nts nid]
    exact (hPost.hTyped.ntsTyped nid).2.2.termsNodup
  · change ((HList.lookup lid (DGNFNorm.closeLoops res.st.loops)).terms.map (·.tok)).Nodup
    have hGo : ∀ (d : ClosedLoopDef res.st.ntSig res.st.loopSig arr Tok Payload _),
        d = ⟨(HList.lookup lid res.st.loops).label, (HList.lookup lid res.st.loops).elem,
             (HList.lookup lid res.st.loops).step, (HList.lookup lid res.st.loops).terms⟩ →
        (d.terms.map (·.tok)).Nodup := by
      intro d hd; subst hd
      exact (hPost.hTyped.loopsTyped lid).termsNodup
    exact hGo _ (closeLoops_lookup_val res.st.loops lid)

private theorem normalizeRaw_dgnf_guarded_eps [Action arr] [TokenName Tok]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    let g := DGNFNorm.normalizeRaw cg
    (∀ {r} (nid : Idx g.ntSig r) tp, tp ∈ (HList.lookup nid g.nts).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = []) ∧
    (∀ {acc} (lid : Idx g.loopSig acc) tp, tp ∈ (HList.lookup lid g.loops).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = []) := by
  dsimp only [DGNFNorm.normalizeRaw]
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := DGNFNorm.norm initSt .nil cg.ann
  have hInitEnv : EnvTyped initSt (NTPred.empty []) NTTypeMap.empty .nil .nil :=
    fun i => by cases i
  rcases norm_typed cg.hAnn initSt (NTPred.empty []) NTTypeMap.empty LoopTypeMap.empty .nil initStateTyped hInitEnv with
    ⟨_, _, _, _, hPost⟩
  refine ⟨fun nid tp hM owner => ?_, fun lid tp hM owner => ?_⟩
  · change tp ∈ (HList.lookup nid (DGNFNorm.closeNTs res.st.nts)).terms at hM
    rw [closeNTs_lookup_val res.st.nts nid] at hM
    have hV := ((hPost.hTyped.ntsTyped nid).2.2.termsValid tp hM).1
    exact checkSeqGuarded_eq_nil hPost.hTyped owner tp.seq (c := tp.tok) (by simp [Tp.tTok, TokSet.mem]) hV
  · have hGo : ∀ (d : ClosedLoopDef res.st.ntSig res.st.loopSig arr Tok Payload _),
        d = ⟨(HList.lookup lid res.st.loops).label, (HList.lookup lid res.st.loops).elem,
             (HList.lookup lid res.st.loops).step, (HList.lookup lid res.st.loops).terms⟩ →
        ∀ tp' : TermProd res.st.ntSig res.st.loopSig arr Tok Payload d.elem, tp' ∈ d.terms →
          DGNF.checkSeqGuarded (DGNFNorm.closeNTs res.st.nts) (DGNFNorm.closeLoops res.st.loops) owner tp'.seq = [] := by
      intro d hd tp' hM'
      subst hd
      have hV := ((hPost.hTyped.loopsTyped lid).termsValid tp' hM').1
      exact checkSeqGuarded_eq_nil hPost.hTyped owner tp'.seq (c := tp'.tok) (by simp [Tp.tTok, TokSet.mem]) hV
    exact hGo _ (closeLoops_lookup_val res.st.loops lid) tp hM

private theorem inlinePureEps_preserves_nodup_and_guarded [Action arr] [TokenName Tok]
    {α : Type} (g : DGNF arr Tok Payload α)
    (hNdNT : ∀ {r} (nid : Idx g.ntSig r), ((HList.lookup nid g.nts).terms.map (·.tok)).Nodup)
    (hNdLoop : ∀ {acc} (lid : Idx g.loopSig acc), ((HList.lookup lid g.loops).terms.map (·.tok)).Nodup)
    (hGuNT : ∀ {r} (nid : Idx g.ntSig r) tp, tp ∈ (HList.lookup nid g.nts).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = [])
    (hGuLoop : ∀ {acc} (lid : Idx g.loopSig acc) tp, tp ∈ (HList.lookup lid g.loops).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = []) :
    let g' := DGNF.inlinePureEps g
    (∀ {r} (nid : Idx g'.ntSig r), ((HList.lookup nid g'.nts).terms.map (·.tok)).Nodup) ∧
    (∀ {acc} (lid : Idx g'.loopSig acc), ((HList.lookup lid g'.loops).terms.map (·.tok)).Nodup) ∧
    (∀ {r} (nid : Idx g'.ntSig r) tp, tp ∈ (HList.lookup nid g'.nts).terms →
      ∀ owner, DGNF.checkSeqGuarded g'.nts g'.loops owner tp.seq = []) ∧
    (∀ {acc} (lid : Idx g'.loopSig acc) tp, tp ∈ (HList.lookup lid g'.loops).terms →
      ∀ owner, DGNF.checkSeqGuarded g'.nts g'.loops owner tp.seq = []) := by
  dsimp only [DGNF.inlinePureEps]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r nid
    rw [lookup_hlist_map]
    simpa [List.map_map, Function.comp_def] using hNdNT nid
  · intro acc lid
    have hLk := lookup_hlist_map (fun {acc} (d : ClosedLoopDef g.ntSig g.loopSig arr Tok Payload acc) =>
      { d with terms := d.terms.map fun (tp : TermProd g.ntSig g.loopSig arr Tok Payload d.elem) =>
          ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ }) lid g.loops
    have hGo : ∀ (d : ClosedLoopDef g.ntSig g.loopSig arr Tok Payload acc),
        d = { (HList.lookup lid g.loops) with
              terms := (HList.lookup lid g.loops).terms.map fun (tp : TermProd g.ntSig g.loopSig arr Tok Payload (HList.lookup lid g.loops).elem) =>
                ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ } →
        (d.terms.map (·.tok)).Nodup := by
      intro d hd; subst hd
      simpa [List.map_map, Function.comp_def] using hNdLoop lid
    exact hGo _ hLk
  · intro r nid tp' hM owner
    rw [lookup_hlist_map] at hM
    rcases List.mem_map.mp hM with ⟨tp, hTp, rfl⟩
    change DGNF.checkSeqGuarded (DGNF.inlinePureEps g).nts (DGNF.inlinePureEps g).loops owner _ = []
    rw [inlinePureEps_checkSeqGuarded g owner tp.seq]
    exact hGuNT nid tp hTp owner
  · intro acc lid tp' hM owner
    have hLk := lookup_hlist_map (fun {acc} (d : ClosedLoopDef g.ntSig g.loopSig arr Tok Payload acc) =>
      { d with terms := d.terms.map fun (tp : TermProd g.ntSig g.loopSig arr Tok Payload d.elem) =>
          ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ }) lid g.loops
    have hGo : ∀ (d : ClosedLoopDef g.ntSig g.loopSig arr Tok Payload acc),
        d = { (HList.lookup lid g.loops) with
              terms := (HList.lookup lid g.loops).terms.map fun (tp : TermProd g.ntSig g.loopSig arr Tok Payload (HList.lookup lid g.loops).elem) =>
                ⟨tp.tok, DGNF.inlinePureEpsSeq g.nts tp.seq⟩ } →
        ∀ (tp0 : TermProd g.ntSig g.loopSig arr Tok Payload d.elem),
          tp0 ∈ d.terms →
          DGNF.checkSeqGuarded (DGNF.inlinePureEps g).nts (DGNF.inlinePureEps g).loops owner tp0.seq = [] := by
      intro d hd tp0 hM0; subst hd
      rcases List.mem_map.mp hM0 with ⟨tp, hTp, rfl⟩
      rw [inlinePureEps_checkSeqGuarded g owner tp.seq]
      exact hGuLoop lid tp hTp owner
    exact hGo _ hLk tp' hM

/--
**Theorem 3.7 — Determinism (`normalize_dgnf_nodup`)**:
Every nonterminal and loop in `DGNFNorm.normalize cg` (including after `DGNF.compact`)
has pairwise distinct leading terminal tokens (1-token deterministic dispatch).
-/
theorem normalize_dgnf_nodup [Action arr] [TokenName Tok]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    let g := DGNFNorm.normalize cg
    (∀ {r} (nid : Idx g.ntSig r), ((HList.lookup nid g.nts).terms.map (·.tok)).Nodup) ∧
    (∀ {acc} (lid : Idx g.loopSig acc), ((HList.lookup lid g.loops).terms.map (·.tok)).Nodup) := by
  have ⟨hNdNT, hNdLoop⟩ := normalizeRaw_dgnf_nodup cg
  have ⟨hGuNT, hGuLoop⟩ := normalizeRaw_dgnf_guarded_eps cg
  have ⟨h1, h2, h3, h4⟩ := inlinePureEps_preserves_nodup_and_guarded _ hNdNT hNdLoop hGuNT hGuLoop
  have ⟨p1, p2, _, _⟩ := pruneUnreachable_preserves_nodup_and_guarded _ h1 h2 h3 h4
  exact ⟨p1, p2⟩

/--
**Theorem 3.7 — Guarded ε-productions (`normalize_dgnf_guarded_eps`)**:
In every production sequence of `DGNFNorm.normalize cg` (including after `DGNF.compact`),
every nullable nonterminal and every loop has its `FIRST` set disjoint from the `FIRST`
set of its continuation.
-/
theorem normalize_dgnf_guarded_eps [Action arr] [TokenName Tok]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    let g := DGNFNorm.normalize cg
    (∀ {r} (nid : Idx g.ntSig r) tp, tp ∈ (HList.lookup nid g.nts).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = []) ∧
    (∀ {acc} (lid : Idx g.loopSig acc) tp, tp ∈ (HList.lookup lid g.loops).terms →
      ∀ owner, DGNF.checkSeqGuarded g.nts g.loops owner tp.seq = []) := by
  have ⟨hNdNT, hNdLoop⟩ := normalizeRaw_dgnf_nodup cg
  have ⟨hGuNT, hGuLoop⟩ := normalizeRaw_dgnf_guarded_eps cg
  have ⟨h1, h2, h3, h4⟩ := inlinePureEps_preserves_nodup_and_guarded _ hNdNT hNdLoop hGuNT hGuLoop
  have ⟨_, _, p3, p4⟩ := pruneUnreachable_preserves_nodup_and_guarded _ h1 h2 h3 h4
  exact ⟨p3, p4⟩

/--
**Theorem 3.7 — Formal DGNF Validation (`normalize_validate_nil`)**:
For every closed, typechecked grammar `cg`, `DGNF.validate (DGNFNorm.normalize cg)`
provably produces zero violations (`[]`).
-/
theorem normalize_validate_nil [Action arr] [TokenName Tok]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) :
    DGNF.validate (DGNFNorm.normalize cg) = [] := by
  unfold DGNF.validate
  have ⟨hNdNT, hNdLoop⟩ := normalize_dgnf_nodup cg
  have ⟨hGuNT, hGuLoop⟩ := normalize_dgnf_guarded_eps cg
  rw [validateNTs_eq_nil _ _ 0 _ (fun i => ⟨hNdNT i, fun tp hm => hGuNT i tp hm⟩),
      validateLoops_eq_nil _ _ 0 _ (fun i => ⟨hNdLoop i, fun tp hm => hGuLoop i tp hm⟩)]
  rfl

end ValidateSection
end Lasp
