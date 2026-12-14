import Lasp.Lexer
import Lasp.Fusion
import Lasp.Proofs.Regex

/-!
# Lasp.Proofs.Lexer

Formal machine-checked proofs for lexer canonicalization (`flap` §4.1) and
fused-production progress:
1. `canonRule_nonEmpty` & `canonSkip_nonEmpty`: every canonicalized rule and
   skip regex consumes ≥ 1 byte (`w ≠ []`).
2. `fusedProd_nonEmpty` & `fusedSkip_nonEmpty`: every fused production in a
   `FusedGrammar` consumes ≥ 1 byte, ensuring strict forward cursor progress.
3. **Priority & Disjointness Theorems** (`canonicalize_priority_exact`,
   `canonicalize_pairwise_disjoint`): canonicalized rules are pairwise disjoint
   and match a byte string `w` iff `w` matches original rule `i` and no
   higher-priority rule `k < i`.
-/

namespace Lasp.Lexer

/-- Every string matched by a canonicalized rule is non-empty (`w ≠ []`). -/
theorem canonRule_nonEmpty (cr : CanonRule arr S Tok Payload)
    (w : List UInt8) (hm : cr.regex.Matches w) : w ≠ [] :=
  Regex.nonNull_matches_nonEmpty cr.regex cr.hNonNull w hm

/-- Every string matched by a canonicalized skip regex is non-empty (`w ≠ []`). -/
theorem canonSkip_nonEmpty (lex : CanonicalLexer arr S Tok Payload)
    (w : List UInt8) (hm : lex.skipRegex.Matches w) : w ≠ [] :=
  Regex.nonNull_matches_nonEmpty lex.skipRegex lex.hSkipNonNull w hm

/-- Every string matched by a fused production in a `FusedGrammar` is non-empty. -/
theorem fusedProd_nonEmpty (fp : FusedProd ntSig loopSig arr S r)
    (w : List UInt8) (hm : fp.regex.Matches w) : w ≠ [] :=
  Regex.nonNull_matches_nonEmpty fp.regex fp.hNonNull w hm

/-- Every string matched by a fused grammar's skip regex is non-empty. -/
theorem fusedSkip_nonEmpty (fg : FusedGrammar arr S α)
    (w : List UInt8) (hm : fg.skipRegex.Matches w) : w ≠ [] :=
  Regex.nonNull_matches_nonEmpty fg.skipRegex fg.hSkipNonNull w hm

-- ---------------------------------------------------------------------------
-- Pairwise Disjointness & Priority Preservation of Canonicalization
-- ---------------------------------------------------------------------------

/-- Pure regex-level specification of priority-disjointification (`r_i ∩ ¬⋃_{k<i} r_k`). -/
def disjointifyRegexes (seen : Regex) : List Regex → List Regex
  | [] => []
  | r :: rs =>
    let disj := Regex.mkInter r (Regex.mkCompl seen)
    let seen' := Regex.mkAlt seen r
    disj :: disjointifyRegexes seen' rs

theorem disjointifyRegexes_length (seen : Regex) (rs : List Regex) :
    (disjointifyRegexes seen rs).length = rs.length := by
  induction rs generalizing seen with
  | nil => rfl
  | cons r rest ih =>
    simp [disjointifyRegexes, ih]

/-- Exact characterization of when `w` matches the `i`-th disjointified regex:
    iff `w` matches `rs[i]`, does NOT match `seen`, and does NOT match any `rs[k]` for `k < i`. -/
theorem disjointifyRegexes_matches_iff (seen : Regex) (rs : List Regex)
    (i : Nat) (hi : i < rs.length) (w : List UInt8) :
    ((disjointifyRegexes seen rs)[i]'(by rw [disjointifyRegexes_length]; exact hi)).Matches w ↔
      (rs[i]'hi).Matches w ∧
      ¬ seen.Matches w ∧
      ∀ (k : Nat) (hk : k < i), ¬ (rs[k]'(Nat.lt_trans hk hi)).Matches w := by
  induction rs generalizing seen i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons r rest ih =>
    cases i with
    | zero =>
      simp only [disjointifyRegexes, List.getElem_cons_zero]
      rw [Regex.matches_mkInter]
      simp only [Regex.Matches]
      rw [Regex.matches_mkCompl]
      simp only [Regex.Matches]
      constructor
      · rintro ⟨hr, hNotSeen⟩
        exact ⟨hr, hNotSeen, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      · rintro ⟨hr, hNotSeen, _⟩
        exact ⟨hr, hNotSeen⟩
    | succ j =>
      simp only [disjointifyRegexes, List.getElem_cons_succ]
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      rw [ih (Regex.mkAlt seen r) j hj]
      rw [Regex.matches_mkAlt]
      simp only [Regex.Matches, not_or]
      constructor
      · rintro ⟨hMatch, ⟨hNotSeen, hNotR⟩, hPrev⟩
        refine ⟨hMatch, hNotSeen, fun k hk => ?_⟩
        cases k with
        | zero => exact hNotR
        | succ k' => exact hPrev k' (Nat.lt_of_succ_lt_succ hk)
      · rintro ⟨hMatch, hNotSeen, hPrev⟩
        refine ⟨hMatch, ⟨hNotSeen, hPrev 0 (Nat.zero_lt_succ j)⟩, fun k' hk' => ?_⟩
        exact hPrev (k' + 1) (Nat.succ_lt_succ hk')

/--
**Pairwise Disjointness Theorem**:
For any priority-ordered list of lexer regexes `rs`, after disjointification,
no byte string `w` can match two distinct rules `i < j`.
-/
theorem disjointifyRegexes_pairwise_disjoint (rs : List Regex)
    (i j : Nat) (hij : i < j) (hj : j < rs.length) (w : List UInt8) :
    ¬ (((disjointifyRegexes .bot rs)[i]'(by rw [disjointifyRegexes_length]; exact Nat.lt_trans hij hj)).Matches w ∧
       ((disjointifyRegexes .bot rs)[j]'(by rw [disjointifyRegexes_length]; exact hj)).Matches w) := by
  rintro ⟨hiM, hjM⟩
  have hiExact := (disjointifyRegexes_matches_iff .bot rs i (Nat.lt_trans hij hj) w).mp hiM
  have hjExact := (disjointifyRegexes_matches_iff .bot rs j hj w).mp hjM
  exact hjExact.2.2 i hij hiExact.1

/-- Connect `Lexer.canonicalize`'s `allRules` regexes directly to `disjointifyRegexes`. -/
private theorem canonLoop_allRules_regexes
    (idx : Nat) (seen skipAcc : Regex) (hSkipAcc : skipAcc.nullable = false)
    (tokAcc allAcc : List (CanonRule arr S Tok Payload))
    (rules : List (LexRule arr S Tok Payload))
    (lex : CanonicalLexer arr S Tok Payload)
    (hOk : canonLoop idx seen skipAcc hSkipAcc tokAcc allAcc rules = .ok lex) :
    lex.allRules.map (·.regex) =
      (allAcc.reverse.map (·.regex)) ++ disjointifyRegexes seen (rules.map (·.regex)) := by
  induction rules generalizing idx seen skipAcc hSkipAcc tokAcc allAcc with
  | nil =>
    simp only [canonLoop] at hOk
    injection hOk with hLex
    rw [← hLex]
    simp [disjointifyRegexes]
  | cons rule rest ih =>
    unfold canonLoop at hOk
    split at hOk
    · contradiction
    · dsimp only at hOk
      split at hOk
      · have hRec := ih _ _ _ _ _ _ hOk
        rw [hRec]
        simp [disjointifyRegexes, List.reverse_cons, List.append_assoc]
      · have hRec := ih _ _ _ _ _ _ hOk
        rw [hRec]
        simp [disjointifyRegexes, List.reverse_cons, List.append_assoc]

/--
**Main Canonicalizer Disjointness & Priority Theorem**:
Whenever `Lexer.canonicalize rules = .ok lex`, the canonicalized rules in `lex.allRules`
have exact regexes `disjointifyRegexes .bot (rules.map (·.regex))`.
Consequently:
1. All canonicalized rules are **pairwise disjoint** (`canonicalize_pairwise_disjoint`).
2. Rule `i` matches `w` iff original rule `i` matches `w` and no earlier rule `k < i` does.
-/
theorem canonicalize_allRules_regexes
    (rules : Lexer arr S Tok Payload)
    (lex : CanonicalLexer arr S Tok Payload)
    (hOk : canonicalize rules = .ok lex) :
    lex.allRules.map (·.regex) = disjointifyRegexes .bot (rules.map (·.regex)) := by
  unfold canonicalize at hOk
  cases rules with
  | nil => contradiction
  | cons r rs =>
    have h := canonLoop_allRules_regexes 0 .bot .bot rfl [] [] (r :: rs) lex hOk
    simpa using h

theorem canonicalize_pairwise_disjoint
    (rules : Lexer arr S Tok Payload)
    (lex : CanonicalLexer arr S Tok Payload)
    (hOk : canonicalize rules = .ok lex)
    (i j : Nat) (hij : i < j) (hj : j < lex.allRules.length) (w : List UInt8) :
    ¬ ((lex.allRules[i]'(Nat.lt_trans hij hj)).regex.Matches w ∧
       (lex.allRules[j]'hj).regex.Matches w) := by
  have hMap := canonicalize_allRules_regexes rules lex hOk
  have hLen : lex.allRules.length = rules.length := by
    have h1 := congrArg List.length hMap
    simp [disjointifyRegexes_length] at h1
    exact h1
  have hjR : j < (rules.map (·.regex)).length := by simp [← hLen, hj]
  have hiR : i < (rules.map (·.regex)).length := Nat.lt_trans hij hjR
  have hDisj := disjointifyRegexes_pairwise_disjoint (rules.map (·.regex)) i j hij hjR w
  have getEq : ∀ (k : Nat) (hk : k < lex.allRules.length)
      (hkD : k < (disjointifyRegexes .bot (rules.map (·.regex))).length),
      (lex.allRules[k]'hk).regex = (disjointifyRegexes .bot (rules.map (·.regex)))[k]'hkD := by
    intro k hk hkD
    have hGet := congrArg (fun l => l[k]?) hMap
    simp [hk, hkD] at hGet
    exact hGet
  rintro ⟨hI, hJ⟩
  rw [getEq i (Nat.lt_trans hij hj) (by rw [disjointifyRegexes_length]; exact hiR)] at hI
  rw [getEq j hj (by rw [disjointifyRegexes_length]; exact hjR)] at hJ
  exact hDisj ⟨hI, hJ⟩

end Lasp.Lexer
