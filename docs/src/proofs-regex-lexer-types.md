# Proving Regex Derivatives, Lexer Disjointness, and Type Soundness

*Sources: [Lasp/Proofs/ByteSet.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/ByteSet.lean), [Lasp/Proofs/Regex.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Regex.lean), [Lasp/Proofs/Lexer.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Lexer.lean), [Lasp/Proofs/Grammar.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Grammar.lean), [Lasp/Proofs/Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Runtime.lean)*

This chapter walks through the foundational proofs supporting the frontend and runtime of `lasp`: 256-bit `ByteSet` optimization, Brzozowski derivatives and alphabet compression, canonical lexer disjointness, Kleene fixed-point grammar semantics, algebraic type soundness, and runtime scanner bounds.

---

## 1. `ByteSet` Algebra & Predicate Synthesis

*Module: [Lasp/Proofs/ByteSet.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/ByteSet.lean)*

A `ByteSet` stores 256 bits across four `UInt64` words. Proving Boolean algebra identities (`mem_union`, `mem_inter`, `mem_compl`, `mem_diff`, `isEmpty_mem_false`, `isFull_mem_true`, `isAsciiOnly_mem_false`) manually over bit-shifts and masks would be tedious and brittle.

Instead, every 256-bit identity is proved in 3–4 lines using Lean 4's **`bv_decide`** bit-blasting tactic. Even better, `synthesizePred_sound` combines `bv_decide` with a clean **proof-by-reflection** step:

```lean
theorem predMatchesSet_sound (p : ByteSetPred) (s : ByteSet)
    (h : predMatchesSet p s = true) (b : UInt8) :
    evalPred p b = s.mem b
```

Because `tryOrRange` and `tryBitmask64` validate every synthesized candidate by running `predMatchesSet p s` across `List.range 256`, `synthesizePred_sound` does not need a bespoke arithmetic inversion proof for every heuristic—it simply invokes `predMatchesSet_sound` on whichever candidate passed.

For 16-byte SIMD nibble lookup tables, `asciiNibbleEntry_sound` uses `bv_decide` to prove that for every ASCII byte $b < 128$, indexing the 16-byte table by `b &&& 0x0F` and testing bit `b >>> 4` is bit-for-bit identical to `s.mem b`, yielding `buildAsciiNibbleLut_sound`.

---

## 2. Brzozowski Derivatives & Alphabet Compression

*Module: [Lasp/Proofs/Regex.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Regex.lean)*

`Lasp/Proofs/Regex.lean` establishes four core theorems:

1. **Nullability exactness (`nullable_iff`)**:
   ```lean
   theorem nullable_iff (r : Regex) : r.nullable = true ↔ r.Matches []
   ```
   Proved by structural induction on `r`. An immediate corollary is `nonNull_matches_nonEmpty`: whenever `r.nullable = false` and `r.Matches w`, necessarily `w ≠ []`.

2. **Smart-constructor exactness**:
   All six smart constructors (`mkBytes`, `mkSeq`, `mkAlt`, `mkStar`, `mkInter`, `mkCompl`) are proved to preserve `Regex.Matches` exactly (for instance, `matches_mkSeq : (mkSeq r1 r2).Matches w ↔ (Regex.seq r1 r2).Matches w`). Each proof uses Lean 4's `fun_cases` tactic to split cleanly along the exact pattern-match branches of the smart constructor.

3. **Fundamental Theorem of Brzozowski Derivatives (`deriv_correct`)**:
   ```lean
   theorem deriv_correct (r : Regex) (b : UInt8) (w : List UInt8) :
       (r.deriv b).Matches w ↔ r.Matches (b :: w)
   ```
   Proved by structural induction on `r`, rewriting through the smart-constructor laws:
   - **`seq r1 r2`**: Split on whether the prefix $u$ matched by $r_1$ is empty (`[]`, requiring `r1.nullable = true` via `nullable_iff`, so $b \cdot w$ matches $r_2$ and $w$ matches `deriv b r2`) or non-empty ($u = b \cdot u'$, so $u'$ matches `deriv b r1` and the remainder matches $r_2$).
   - **`star r`**: If $b \cdot w = ws.\texttt{flatten}$, drop any leading empty chunks in $ws$ to find the first non-empty chunk $b \cdot u \in ws$; then $u$ matches `deriv b r` and the remaining chunks flatten to match `star r`.
   - **`inter` and `compl`**: Immediate by applying the induction hypotheses to both sub-regexes.
   - By induction on `w`, `deriv_correct` directly yields `matchList_iff : r.matchList w = true ↔ r.Matches w`.

4. **Alphabet compression soundness (`charClasses_deriv_invariant`)**:
   ```lean
   theorem charClasses_deriv_invariant (r : Regex) (cls : ByteSet)
       (hcls : cls ∈ r.charClasses) (b1 b2 : UInt8)
       (h1 : cls.mem b1 = true) (h2 : cls.mem b2 = true) :
       r.deriv b1 = r.deriv b2
   ```
   Proved by structural induction on `r` via a helper showing that every class emitted by `refinePartitions p1 p2` is a subset of some class in `p1` and some class in `p2`. Thus probing a single representative byte `cls.firstByte` per class builds the **exact same DFA** as probing all 256 bytes.

---

## 3. Canonical Lexer Disjointness

*Module: [Lasp/Proofs/Lexer.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Lexer.lean)*

To prove that `Lexer.canonicalize` produces pairwise-disjoint rules preserving priority order, `Lasp/Proofs/Lexer.lean` isolates the pure regex transformation `disjointifyRegexes`:

```lean
def disjointifyRegexes (seen : Regex) : List Regex → List Regex
  | [] => []
  | r :: rs =>
    let disj  := Regex.mkInter r (Regex.mkCompl seen)
    let seen' := Regex.mkAlt seen r
    disj :: disjointifyRegexes seen' rs
```

By induction on `rs` (generalizing `seen` and index $i$), `disjointifyRegexes_matches_iff` characterizes the exact language of the $i$-th disjointified regex $r_i'$:

$$w \in \mathcal{L}(r_i') \iff w \in \mathcal{L}(r_i) \enspace\land\enspace w \notin \mathcal{L}(s) \enspace\land\enspace \forall k < i, \enspace w \notin \mathcal{L}(r_k)$$

(where $s$ is the initial `seen` regex, $\bot$ at the top level).

From this characterization, **pairwise disjointness** (`canonicalize_pairwise_disjoint`) is a 4-line proof: if $i < j$ and a byte list $w$ matched both $r_i'$ and $r_j'$, then $w \in \mathcal{L}(r_i')$ implies $w \in \mathcal{L}(r_i)$, contradicting $w \in \mathcal{L}(r_j')$'s guarantee that $\forall k < j, w \notin \mathcal{L}(r_k)$ at $k = i$.

Finally, `canonLoop_allRules_regexes` connects the executable `canonLoop` to `disjointifyRegexes .bot (rules.map (·.regex))`, and `canonRule_nonEmpty` / `fusedProd_nonEmpty` lift `hNonNull` to $w \ne []$.

---

## 4. Kleene Fixed-Point Grammar Semantics & Algebraic Type Soundness

*Module: [Lasp/Proofs/Grammar.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Grammar.lean)*

How do we give a formal denotational token-language semantics `MatchesG ρ g w` to a `Grammar` containing mutually recursive `fixRec` bindings?

### Why `MatchesG` Uses a Kleene Least Fixed Point

You cannot define `MatchesG` by plain structural recursion on `g` alone, because `.fixRec binds idx` unfolds `binds` inside an environment containing `.fixRec binds` itself. Nor can you define it as a single naive inductive predicate without running into Lean's syntactic strict-positivity checks across `HList`.

Instead, [Lasp/Proofs/Grammar.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Grammar.lean) defines `MatchesG` via the standard **Kleene fixed-point construction**:
1. Define a one-step structural evaluator `MatchesGWith fixEval ρ g` parameterized by an arbitrary oracle `fixEval` for `fixRec` nodes.
2. Define the $k$-th Kleene approximant `MatchesGStep : Nat → ...` by recursion on $k$:
   - At $k = 0$: every `fixRec` denotes $\emptyset$ (`fun _ _ _ _ => False`).
   - At $k + 1$: `.fixRec binds idx` evaluates `lookupRecBind idx binds` at step $k$ in an environment where each recursive variable $j$ is bound to `MatchesGStep k ρ (.fixRec binds j)`.
3. Take the directed union over all finite unfolding depths:
   ```lean
   def MatchesG (ρ : LangEnv Tok ctx) (g : Grammar arr Tok Payload ctx α) : TokLang Tok :=
     fun w => ∃ k, MatchesGStep k ρ g w
   ```

Why does this union equal the **exact least fixed point** of mutually recursive context-free grammars? Because every grammar combinator is **monotone** (`matchesGStep_mono`) and **Scott-continuous** (commutes with directed unions: any finite witness for `seq` or `StarLang` uses finitely many sub-derivations, so taking the maximum step count across them produces a single uniform $k$).

`Lasp/Proofs/Grammar.lean` proves both fixed-point characterization theorems:
- **Exact unfolding (`matchesG_fixRec_unfold`)**: a string $w$ matches `.fixRec binds idx` under $\rho$ if and only if $w$ matches `binds[idx]` under the extended environment binding each $j$ to `MatchesG ρ (.fixRec binds j)`.
- **Least fixed point (`matchesG_fixRec_lfp`)**: if a family of languages $L_i$ is a **pre-fixed point** (for all $i, w$, matching `binds[i]` under `HList.append L ρ` implies $L_i(w)$), then `MatchesG ρ (.fixRec binds i) w → L_i w`.

### Proving Algebraic Type Soundness (`hasType_sound`)

A language $L$ **satisfies** an algebraic type $\tau = (\nu, F, R, \gamma)$ (`LangSatisfies L τ`) if:
1. $\varepsilon \in L \implies \nu = \texttt{true}$, and
2. $c \cdot u \in L \implies c \in F$.

Theorem `hasType_sound` proves that for *every* well-typed grammar (`HasType Γ g tp`) in any environment satisfying `Γ` (`EnvSatisfies ρ Γ`):

```lean
theorem hasType_sound
    {ρ : LangEnv Tok ctx} {Γ : CtxTp Tok ctx}
    (hEnv : EnvSatisfies ρ Γ) (hTy : HasType Γ g tp) :
    LangSatisfies (MatchesG ρ g) tp
```

Let's look closely at the `fixRec` case of `hasType_sound`—it is a textbook Kleene step induction:
- We prove by induction on $k : \texttt{Nat}$ that for every $i$, `LangSatisfies (MatchesGStep k ρ (.fixRec binds i)) (CtxTp.lookup i tps')`.
- **Base ($k = 0$)**: `MatchesGStep 0` is $\emptyset$, which vacuously satisfies every type.
- **Step ($k \to k + 1$)**: By IH, the $k$-step approximants satisfy `tps'`. Because `ctxTpEq tps tps' = true`, they also satisfy `unmarkGuarded tps` (nullability and `first` are equal!). Applying the outer typing IH to `binds` shows that `MatchesGStep (k + 1)` satisfies `tps'`.
- Since `MatchesG` is `∃ k, MatchesGStep k ...`, `LangSatisfies` transfers directly to the full least fixed point.

Combining `hasType_sound` with `Tp.apart_disjoint_first` and `Tp.apart_not_both_nullable` yields **`hasType_alt_unambiguous`**: in any well-typed alternation `alt g1 g2`, the two branches never both match `[]` and never share a starting token.

---

## 5. Runtime Scanner Bounds & Exactness

*Module: [Lasp/Proofs/Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Runtime.lean)*

For the runtime bulk scanners in [Lasp/Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Runtime.lean) (`scanUntil1`, `scanUntil2`, `scanWhileRange`, `scanWhileBitmask64`, `scanWhileLut`), rather than repeating a separate induction for every scanner, `Lasp/Proofs/Runtime.lean` proves three generic `USize` induction lemmas once over `len.toNat - pos.toNat`:
- **`scan_ge_of_step`**: any scanner that either stops at $p$ or recurses to $p + 1$ satisfies $p \le f(p)$ (no backward movement).
- **`scan_le_of_step`**: any such scanner satisfies $p \le \mathit{len} \implies f(p) \le \mathit{len}$ (no buffer overrun).
- **`scan_stop_of_step`**: if stopping at $p < \mathit{len}$ ensures a predicate $P(p)$, then whenever $f(p) < \mathit{len}$, $P(f(p))$ holds (for instance, `scanUntil1_stop`: the byte at the stopped index is guaranteed to equal delimiter `c0`).

Each concrete scanner provides a 5-line one-step unfolding lemma and instantiates these three theorems in 1–3 lines.
