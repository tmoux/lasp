import Lasp.Regex
import Lasp.Proofs.ByteSet

/-!
# Lasp.Proofs.Regex

Formal machine-checked proofs for extended regular expressions:
1. `nullable_iff`: `r.nullable = true ↔ r.Matches []`
2. Exactness of all 6 smart constructors (`mkBytes`, `mkSeq`, `mkAlt`, `mkStar`, `mkInter`, `mkCompl`)
3. **Brzozowski Derivative Fundamental Theorem**: `(r.deriv b).Matches w ↔ r.Matches (b :: w)`
4. `matchList_iff`: `r.matchList w = true ↔ r.Matches w`
5. `nonNull_matches_nonEmpty`: `r.nullable = false → r.Matches w → w ≠ []`
6. **DFA Alphabet Compression Exactness**: `charClasses_deriv_invariant` — all bytes in the
   same equivalence class of `charClasses r` yield identical Brzozowski derivatives.
-/

namespace Lasp.Regex

/-- `r.nullable = true` iff `r` matches the empty byte list `[]`. -/
theorem nullable_iff (r : Regex) : r.nullable = true ↔ r.Matches [] := by
  induction r with
  | bot => simp [nullable, Matches]
  | eps => simp [nullable, Matches]
  | bytes s => simp [nullable, Matches]
  | seq r1 r2 ih1 ih2 =>
    simp only [nullable, Bool.and_eq_true, Matches]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨[], [], rfl, ih1.mp h1, ih2.mp h2⟩
    · rintro ⟨w1, w2, hEq, hm1, hm2⟩
      have h12 : w1 = [] ∧ w2 = [] := List.append_eq_nil_iff.mp hEq.symm
      exact ⟨ih1.mpr (h12.1 ▸ hm1), ih2.mpr (h12.2 ▸ hm2)⟩
  | alt r1 r2 ih1 ih2 =>
    simp only [nullable, Bool.or_eq_true, Matches, ih1, ih2]
  | star r _ =>
    simp only [nullable, Matches, true_iff]
    exact ⟨[], rfl, fun _ h => nomatch h⟩
  | inter r1 r2 ih1 ih2 =>
    simp only [nullable, Bool.and_eq_true, Matches, ih1, ih2]
  | compl r ih =>
    simp only [nullable, Bool.not_eq_true', Matches]
    constructor
    · intro h hm
      have ht := ih.mpr hm
      rw [h] at ht
      contradiction
    · intro h
      cases hN : r.nullable with
      | false => rfl
      | true => exact absurd (ih.mp hN) h

theorem nonNull_matches_nonEmpty (r : Regex) (h : r.nullable = false)
    (w : List UInt8) (hm : r.Matches w) : w ≠ [] := by
  intro hw
  subst hw
  have ht := (nullable_iff r).mpr hm
  rw [h] at ht
  contradiction

-- ---------------------------------------------------------------------------
-- Smart Constructor Exactness (`Matches` Preservation)
-- ---------------------------------------------------------------------------

theorem matches_mkBytes (s : ByteSet) (w : List UInt8) :
    (mkBytes s).Matches w ↔ (Regex.bytes s).Matches w := by
  unfold mkBytes
  split
  · rename_i hEmpty
    simp only [Matches, false_iff, not_exists, not_and]
    intro b _ hMem
    rw [ByteSet.isEmpty_mem_false s hEmpty b] at hMem
    contradiction
  · rfl

theorem matches_mkSeq (r1 r2 : Regex) (w : List UInt8) :
    (mkSeq r1 r2).Matches w ↔ (Regex.seq r1 r2).Matches w := by
  revert w
  fun_cases mkSeq r1 r2 <;> intro w
  · simp [Matches]
  · simp [Matches]
  · simp [Matches]
    exact ⟨fun h => ⟨[], w, rfl, rfl, h⟩, fun ⟨_, _, hEq, h1, h2⟩ => by subst h1; simpa using hEq ▸ h2⟩
  · simp [Matches]
  · rename_i a b _ _
    rw [matches_mkSeq a (mkSeq b r2) w]
    simp only [Matches]
    constructor
    · rintro ⟨w1, w23, hEq, h1, h23⟩
      rw [matches_mkSeq b r2 w23] at h23
      rcases h23 with ⟨w2, w3, hEq23, h2, h3⟩
      exact ⟨w1 ++ w2, w3, by simp [hEq, hEq23, List.append_assoc], ⟨w1, w2, rfl, h1, h2⟩, h3⟩
    · rintro ⟨w12, w3, hEq, ⟨w1, w2, hEq12, h1, h2⟩, h3⟩
      refine ⟨w1, w2 ++ w3, by simp [hEq, hEq12, List.append_assoc], h1, ?_⟩
      rw [matches_mkSeq b r2 (w2 ++ w3)]
      exact ⟨w2, w3, rfl, h2, h3⟩
  · rfl

theorem matches_tryMergeAltBytes {a b m : Regex}
    (h : tryMergeAltBytes a b = some m) (w : List UInt8) :
    m.Matches w ↔ a.Matches w ∨ b.Matches w := by
  cases a <;> cases b <;> simp [tryMergeAltBytes] at h
  rename_i s1 s2
  subst h
  rw [matches_mkBytes]
  simp only [Matches, ByteSet.mem_union, Bool.or_eq_true]
  constructor
  · rintro ⟨b, rfl, h1 | h2⟩
    · exact Or.inl ⟨b, rfl, h1⟩
    · exact Or.inr ⟨b, rfl, h2⟩
  · rintro (⟨b, rfl, h1⟩ | ⟨b, rfl, h2⟩)
    · exact ⟨b, rfl, Or.inl h1⟩
    · exact ⟨b, rfl, Or.inr h2⟩

theorem matches_insertAlt (a b : Regex) (w : List UInt8) :
    (insertAlt a b).Matches w ↔ a.Matches w ∨ b.Matches w := by
  induction b with
  | bot => simp [insertAlt, Matches]
  | alt x y _ ihy =>
    unfold insertAlt
    split
    · rename_i hEq
      have h : a = x := by simpa using hEq
      subst h
      simp only [Matches]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (hx | hx | hy)
        · exact Or.inl hx
        · exact Or.inl hx
        · exact Or.inr hy
    · cases hM : tryMergeAltBytes a x with
      | some m =>
        have hm := matches_tryMergeAltBytes hM w
        dsimp only
        split
        · rename_i hBot
          have hb : m = .bot := by simpa using hBot
          subst hb
          simp only [Matches, false_iff, not_or] at hm
          simp only [Matches]
          constructor
          · intro hy; exact Or.inr (Or.inr hy)
          · rintro (ha | hx | hy)
            · exact absurd ha hm.1
            · exact absurd hx hm.2
            · exact hy
        · simp only [Matches, hm]
          constructor
          · rintro ((ha | hx) | hy)
            · exact Or.inl ha
            · exact Or.inr (Or.inl hx)
            · exact Or.inr (Or.inr hy)
          · rintro (ha | hx | hy)
            · exact Or.inl (Or.inl ha)
            · exact Or.inl (Or.inr hx)
            · exact Or.inr hy
      | none =>
        simp only [Matches, ihy]
        constructor
        · rintro (hx | ha | hy)
          · exact Or.inr (Or.inl hx)
          · exact Or.inl ha
          · exact Or.inr (Or.inr hy)
        · rintro (ha | hx | hy)
          · exact Or.inr (Or.inl ha)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hy)
  | eps | bytes _ | seq _ _ | star _ | inter _ _ | compl _ =>
    unfold insertAlt
    split
    · rename_i hEq
      have h := beq_iff_eq.mp hEq
      subst h
      simp [Matches]
    · cases hM : tryMergeAltBytes a _ with
      | some m => exact matches_tryMergeAltBytes hM w
      | none => rfl

theorem matches_mkAlt (r1 r2 : Regex) (w : List UInt8) :
    (mkAlt r1 r2).Matches w ↔ (Regex.alt r1 r2).Matches w := by
  revert w
  fun_cases mkAlt r1 r2 <;> intro w
  · simp [Matches]
  · simp [Matches]
  · rename_i a b _
    rw [matches_mkAlt a (mkAlt b r2) w]
    simp only [Matches]
    rw [matches_mkAlt b r2 w]
    simp only [Matches, or_assoc]
  · exact matches_insertAlt r1 r2 w

theorem matches_mkStar (r : Regex) (w : List UInt8) :
    (mkStar r).Matches w ↔ (Regex.star r).Matches w := by
  fun_cases mkStar r
  · simp only [Matches]
    constructor
    · rintro rfl; exact ⟨[], rfl, fun _ h => nomatch h⟩
    · rintro ⟨ws, rfl, hAll⟩
      cases ws with
      | nil => rfl
      | cons x _ => exact absurd (hAll x (List.Mem.head _)) id
  · simp only [Matches]
    constructor
    · rintro rfl; exact ⟨[], rfl, fun _ h => nomatch h⟩
    · rintro ⟨ws, rfl, hAll⟩
      induction ws with
      | nil => rfl
      | cons x xs ih =>
        have hx : x = [] := hAll x (List.Mem.head _)
        have hxs : xs.flatten = [] := ih (fun y hy => hAll y (List.Mem.tail _ hy))
        simp [hx, hxs]
  · rename_i r'
    simp only [Matches]
    constructor
    · rintro ⟨ws, rfl, hAll⟩
      exact ⟨[ws.flatten], by simp, fun x hx => by
        simp at hx; subst hx; exact ⟨ws, rfl, hAll⟩⟩
    · rintro ⟨wss, rfl, hAll⟩
      induction wss with
      | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
      | cons x xs ih =>
        rcases hAll x (List.Mem.head _) with ⟨wx, rfl, hwx⟩
        rcases ih (fun y hy => hAll y (List.Mem.tail _ hy)) with ⟨wxs, hEq, hwxs⟩
        refine ⟨wx ++ wxs, by simp [hEq], fun z hz => ?_⟩
        rcases List.mem_append.mp hz with h1 | h2
        · exact hwx z h1
        · exact hwxs z h2
  · rfl

theorem matches_tryMergeInterBytes {a b m : Regex}
    (h : tryMergeInterBytes a b = some m) (w : List UInt8) :
    m.Matches w ↔ a.Matches w ∧ b.Matches w := by
  cases a <;> cases b <;> simp [tryMergeInterBytes] at h
  rename_i s1 s2
  subst h
  rw [matches_mkBytes]
  simp only [Matches, ByteSet.mem_inter, Bool.and_eq_true]
  constructor
  · rintro ⟨b, rfl, h1, h2⟩
    exact ⟨⟨b, rfl, h1⟩, ⟨b, rfl, h2⟩⟩
  · rintro ⟨⟨b1, hEq1, h1⟩, ⟨b2, hEq2, h2⟩⟩
    have hb : b1 = b2 := by
      rw [hEq1] at hEq2
      injection hEq2
    subst hb
    exact ⟨b1, hEq1, h1, h2⟩

theorem matches_insertInter (a b : Regex) (w : List UInt8) :
    (insertInter a b).Matches w ↔ a.Matches w ∧ b.Matches w := by
  induction b with
  | bot => simp [insertInter, Matches]
  | inter x y _ ihy =>
    unfold insertInter
    split
    · rename_i hEq
      have h : a = x := by simpa using hEq
      subst h
      simp only [Matches]
      exact ⟨fun ⟨hx, hy⟩ => ⟨hx, hx, hy⟩, fun ⟨_, hx, hy⟩ => ⟨hx, hy⟩⟩
    · cases hM : tryMergeInterBytes a x with
      | some m =>
        have hm := matches_tryMergeInterBytes hM w
        dsimp only
        split
        · rename_i hBot
          have hb : m = .bot := by simpa using hBot
          subst hb
          simp only [Matches, false_iff, not_and] at hm
          simp only [Matches, false_iff]
          rintro ⟨ha, hx, _⟩
          exact hm ha hx
        · simp only [Matches, hm]
          exact ⟨fun ⟨⟨ha, hx⟩, hy⟩ => ⟨ha, hx, hy⟩, fun ⟨ha, hx, hy⟩ => ⟨⟨ha, hx⟩, hy⟩⟩
      | none =>
        dsimp only
        split
        · rename_i hBot
          have hb : insertInter a y = .bot := by simpa using hBot
          rw [hb] at ihy
          simp only [Matches, false_iff, not_and] at ihy
          simp only [Matches, false_iff]
          rintro ⟨ha, _, hy⟩
          exact ihy ha hy
        · simp only [Matches, ihy]
          exact ⟨fun ⟨hx, ha, hy⟩ => ⟨ha, hx, hy⟩, fun ⟨ha, hx, hy⟩ => ⟨hx, ha, hy⟩⟩
  | eps | bytes _ | seq _ _ | alt _ _ | star _ | compl _ =>
    unfold insertInter
    split
    · rename_i hEq
      have h := beq_iff_eq.mp hEq
      subst h
      simp [Matches]
    · cases hM : tryMergeInterBytes a _ with
      | some m => exact matches_tryMergeInterBytes hM w
      | none => rfl

theorem matches_mkInter (r1 r2 : Regex) (w : List UInt8) :
    (mkInter r1 r2).Matches w ↔ (Regex.inter r1 r2).Matches w := by
  induction r1 generalizing r2 w with
  | bot => simp [mkInter, Matches]
  | inter a b iha ihb =>
    cases r2 with
    | bot => simp [mkInter, Matches]
    | compl c =>
      cases c with
      | bot => simp [mkInter, Matches]
      | _ =>
        simp only [mkInter, iha, Matches, ihb, and_assoc]
    | _ =>
      simp only [mkInter, iha, Matches, ihb, and_assoc]
  | compl c _ =>
    cases c with
    | bot =>
      cases r2 <;> simp [mkInter, Matches]
    | _ =>
      cases r2 with
      | bot => simp [mkInter, Matches]
      | compl c2 =>
        cases c2 with
        | bot => simp [mkInter, Matches]
        | _ => exact matches_insertInter _ _ w
      | _ => exact matches_insertInter _ _ w
  | eps | bytes _ | seq _ _ | alt _ _ | star _ =>
    cases r2 with
    | bot => simp [mkInter, Matches]
    | compl c2 =>
      cases c2 with
      | bot => simp [mkInter, Matches]
      | _ => exact matches_insertInter _ _ w
    | _ => exact matches_insertInter _ _ w

theorem matches_mkCompl (r : Regex) (w : List UInt8) :
    (mkCompl r).Matches w ↔ (Regex.compl r).Matches w := by
  fun_cases mkCompl r
  · simp only [Matches, Classical.not_not]
  · rfl

-- ---------------------------------------------------------------------------
-- Brzozowski Derivative Fundamental Theorem
-- ---------------------------------------------------------------------------

/--
**Brzozowski Derivative Fundamental Theorem**:
For every extended regex `r`, byte `b`, and remaining byte list `w`,
`(r.deriv b).Matches w ↔ r.Matches (b :: w)`.
-/
theorem deriv_correct (r : Regex) (b : UInt8) (w : List UInt8) :
    (r.deriv b).Matches w ↔ r.Matches (b :: w) := by
  induction r generalizing w with
  | bot => simp [deriv, Matches]
  | eps => simp [deriv, Matches]
  | bytes s =>
    simp only [deriv]
    split
    · rename_i hMem
      simp only [Matches]
      constructor
      · rintro rfl; exact ⟨b, rfl, hMem⟩
      · rintro ⟨b', hEq, _⟩
        injection hEq
    · rename_i hNotMem
      simp only [Matches, false_iff, not_exists, not_and]
      intro b' hEq
      injection hEq with hb _
      subst hb
      exact hNotMem
  | seq r1 r2 ih1 ih2 =>
    simp only [deriv]
    split
    · rename_i hNull
      rw [matches_mkAlt]
      simp only [Matches]
      rw [matches_mkSeq]
      simp only [Matches]
      constructor
      · rintro (⟨w1, w2, rfl, h1, h2⟩ | h2)
        · exact ⟨b :: w1, w2, rfl, (ih1 w1).mp h1, h2⟩
        · exact ⟨[], b :: w, rfl, (nullable_iff r1).mp hNull, (ih2 w).mp h2⟩
      · rintro ⟨w1, w2, hEq, h1, h2⟩
        cases w1 with
        | nil =>
          simp only [List.nil_append] at hEq
          subst hEq
          exact Or.inr ((ih2 w).mpr h2)
        | cons b' w1' =>
          simp only [List.cons_append] at hEq
          injection hEq with hb hw
          subst hb; subst hw
          exact Or.inl ⟨w1', w2, rfl, (ih1 w1').mpr h1, h2⟩
    · rename_i hNotNull
      rw [matches_mkSeq]
      simp only [Matches]
      constructor
      · rintro ⟨w1, w2, rfl, h1, h2⟩
        exact ⟨b :: w1, w2, rfl, (ih1 w1).mp h1, h2⟩
      · rintro ⟨w1, w2, hEq, h1, h2⟩
        cases w1 with
        | nil =>
          exact absurd ((nullable_iff r1).mpr h1) hNotNull
        | cons b' w1' =>
          simp only [List.cons_append] at hEq
          injection hEq with hb hw
          subst hb; subst hw
          exact ⟨w1', w2, rfl, (ih1 w1').mpr h1, h2⟩
  | alt r1 r2 ih1 ih2 =>
    simp only [deriv]
    rw [matches_mkAlt]
    simp only [Matches, ih1, ih2]
  | star r ih =>
    simp only [deriv]
    rw [matches_mkSeq]
    simp only [Matches]
    constructor
    · rintro ⟨w1, w2, rfl, h1, ⟨ws, rfl, hws⟩⟩
      refine ⟨(b :: w1) :: ws, rfl, fun x hx => ?_⟩
      cases hx with
      | head => exact (ih w1).mp h1
      | tail _ hmem => exact hws x hmem
    · rintro ⟨ws, hEq, hws⟩
      -- Strip any leading empty strings in `ws` until the first non-empty piece starting with `b`.
      have strip : ∀ (xs : List (List UInt8)),
          b :: w = xs.flatten → (∀ x ∈ xs, r.Matches x) →
          ∃ w1 w2, w = w1 ++ w2 ∧ (r.deriv b).Matches w1 ∧
            ∃ ys : List (List UInt8), w2 = ys.flatten ∧ ∀ y ∈ ys, r.Matches y := by
        intro xs
        induction xs with
        | nil => intro h _; cases h
        | cons x xs' ihXs =>
          intro hFlat hAll
          cases x with
          | nil =>
            simp only [List.flatten_cons, List.nil_append] at hFlat
            exact ihXs hFlat (fun y hy => hAll y (List.Mem.tail _ hy))
          | cons b' x' =>
            simp only [List.flatten_cons, List.cons_append] at hFlat
            injection hFlat with hb hw
            subst hb
            refine ⟨x', xs'.flatten, hw, (ih x').mpr (hAll (b :: x') (List.Mem.head _)),
                    xs', rfl, fun y hy => hAll y (List.Mem.tail _ hy)⟩
      exact strip ws hEq hws
  | inter r1 r2 ih1 ih2 =>
    simp only [deriv]
    rw [matches_mkInter]
    simp only [Matches, ih1, ih2]
  | compl r ih =>
    simp only [deriv]
    rw [matches_mkCompl]
    simp only [Matches, ih]

/-- Soundness and completeness of the executable Brzozowski matcher `matchList`. -/
theorem matchList_iff (r : Regex) (w : List UInt8) :
    r.matchList w = true ↔ r.Matches w := by
  induction w generalizing r with
  | nil =>
    simp only [matchList, nullable_iff]
  | cons b bs ih =>
    simp only [matchList, ih, deriv_correct]

-- ---------------------------------------------------------------------------
-- DFA Alphabet Compression Exactness (`charClasses_deriv_invariant`)
-- ---------------------------------------------------------------------------

private theorem mem_refinePartitions {p1 p2 : List ByteSet} {c : ByteSet}
    (h : c ∈ refinePartitions p1 p2) :
    ∃ s1 ∈ p1, ∃ s2 ∈ p2, c = s1.inter s2 := by
  unfold refinePartitions at h
  have hFold1 : ∀ (l1 : List ByteSet) (init : List ByteSet),
      c ∈ l1.foldl (fun acc s1 =>
        p2.foldl (fun acc2 s2 =>
          let inter := s1.inter s2
          if inter.isEmpty then acc2 else inter :: acc2) acc) init →
      c ∈ init ∨ ∃ s1 ∈ l1, ∃ s2 ∈ p2, c = s1.inter s2 := by
    intro l1
    induction l1 with
    | nil => intro init hc; exact Or.inl hc
    | cons a as ih1 =>
      intro init hc
      simp only [List.foldl_cons] at hc
      have hFold2 : ∀ (l2 : List ByteSet) (init2 : List ByteSet),
          c ∈ l2.foldl (fun acc2 s2 =>
            let inter := a.inter s2
            if inter.isEmpty then acc2 else inter :: acc2) init2 →
          c ∈ init2 ∨ ∃ s2 ∈ l2, c = a.inter s2 := by
        intro l2
        induction l2 with
        | nil => intro init2 hc2; exact Or.inl hc2
        | cons b bs ih2 =>
          intro init2 hc2
          simp only [List.foldl_cons] at hc2
          rcases ih2 _ hc2 with hIn | ⟨s2, hs2, hEq⟩
          · split at hIn
            · exact Or.inl hIn
            · cases hIn with
              | head => exact Or.inr ⟨b, List.Mem.head _, rfl⟩
              | tail _ hTail => exact Or.inl hTail
          · exact Or.inr ⟨s2, List.Mem.tail _ hs2, hEq⟩
      rcases ih1 _ hc with hPrev | ⟨s1, hs1, s2, hs2, hEq⟩
      · rcases hFold2 p2 init hPrev with hInit | ⟨s2, hs2, hEq⟩
        · exact Or.inl hInit
        · exact Or.inr ⟨a, List.Mem.head _, s2, hs2, hEq⟩
      · exact Or.inr ⟨s1, List.Mem.tail _ hs1, s2, hs2, hEq⟩
  rcases hFold1 p1 [] h with hNil | hEx
  · cases hNil
  · exact hEx

/--
**DFA Alphabet Compression Exactness**:
For any regex `r` and any equivalence class `c ∈ r.charClasses`, any two bytes
`b1, b2 ∈ c` produce the **exact same Brzozowski derivative** `r.deriv b1 = r.deriv b2`.
This formally justifies collapsing the 256-byte alphabet to `charClasses` during
staged DFA compilation!
-/
theorem charClasses_deriv_invariant (r : Regex) (c : ByteSet)
    (hc : c ∈ r.charClasses) (b1 b2 : UInt8)
    (h1 : c.mem b1 = true) (h2 : c.mem b2 = true) :
    r.deriv b1 = r.deriv b2 := by
  induction r generalizing c with
  | bot => rfl
  | eps => rfl
  | bytes s =>
    simp only [charClasses] at hc
    split at hc
    · rename_i hEF
      simp only [Bool.or_eq_true] at hEF
      rcases hEF with hE | hF
      · simp [deriv, ByteSet.isEmpty_mem_false s hE]
      · simp [deriv, ByteSet.isFull_mem_true s hF]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp [deriv, h1, h2]
      · simp only [ByteSet.mem_compl, Bool.not_eq_true'] at h1 h2
        simp [deriv, h1, h2]
  | seq r1 r2 ih1 ih2 =>
    simp only [charClasses] at hc
    split at hc
    · rename_i hNull
      rcases mem_refinePartitions hc with ⟨s1, hs1, s2, hs2, rfl⟩
      simp only [ByteSet.mem_inter, Bool.and_eq_true] at h1 h2
      have hd1 := ih1 s1 hs1 h1.1 h2.1
      have hd2 := ih2 s2 hs2 h1.2 h2.2
      simp [deriv, hNull, hd1, hd2]
    · rename_i hNotNull
      have hd1 := ih1 c hc h1 h2
      simp [deriv, hNotNull, hd1]
  | alt r1 r2 ih1 ih2 =>
    simp only [charClasses] at hc
    rcases mem_refinePartitions hc with ⟨s1, hs1, s2, hs2, rfl⟩
    simp only [ByteSet.mem_inter, Bool.and_eq_true] at h1 h2
    simp [deriv, ih1 s1 hs1 h1.1 h2.1, ih2 s2 hs2 h1.2 h2.2]
  | star r ih =>
    simp only [charClasses] at hc
    simp [deriv, ih c hc h1 h2]
  | inter r1 r2 ih1 ih2 =>
    simp only [charClasses] at hc
    rcases mem_refinePartitions hc with ⟨s1, hs1, s2, hs2, rfl⟩
    simp only [ByteSet.mem_inter, Bool.and_eq_true] at h1 h2
    simp [deriv, ih1 s1 hs1 h1.1 h2.1, ih2 s2 hs2 h1.2 h2.2]
  | compl r ih =>
    simp only [charClasses] at hc
    simp [deriv, ih c hc h1 h2]

end Lasp.Regex
