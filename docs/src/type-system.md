# The Algebraic Type System

*Sources: [Lasp/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Types.lean), [Lasp/Typecheck.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Typecheck.lean), [Lasp/Proofs/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Types.lean)*

Standard LL(1) parser generators check determinism **globally**: they flatten the entire grammar into productions, compute `FIRST` and `FOLLOW` sets across all nonterminals, and then report whether a conflict exists somewhere in the table. Because `FOLLOW` depends on every caller of a nonterminal, LL(1) checking is **not compositional**—you cannot typecheck a reusable combinator `sepBy elem comma` without knowing every context where it will be used.

Krishnaswami & Yallop (*A Typed, Algebraic Approach to Parsing*, PLDI 2019) showed how to make single-token determinism **compositional**, like a type system for expressions. Every grammar expression $g$ is assigned an **algebraic type** $\tau = (\nu, F, R, \gamma)$ ([Lasp/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Types.lean)):

```lean
structure Tp (Tok : Type) where
  nullable : Bool
  first    : TokSet Tok
  flast    : TokSet Tok
  guarded  : Bool
```

If you have seen LL(1) before, `nullable` ($\nu$) and `first` ($F$) will look familiar—but **`flast`** ($R$, "follow-last") and **`guarded`** ($\gamma$) are the two ideas that make everything compositional.

---

## 1. The Four Components of a Grammar Type

For a grammar $g$ denoting a token language $L \subseteq \Sigma^{\ast}$ (where $\Sigma = \texttt{Tok}$ and $\varepsilon$ is the empty token list `[]`):

1. **`nullable` ($\nu \in \mathbb{B}$)**: True if $\varepsilon \in L$ (the grammar can match the empty token stream).
2. **`first` ($F \subseteq \Sigma$)**: The set of tokens that can appear as the **first** token of a non-empty string in $L$:

$$F(L) = \\{ c \in \Sigma \mid \exists w, c \cdot w \in L \\}$$

3. **`flast` ($R \subseteq \Sigma$ — "follow-last")**: The set of tokens that can **immediately continue a non-empty valid match** of $L$:

$$R(L) = \\{ c \in \Sigma \mid \exists u \in L, \exists v, u \ne \varepsilon \land u \cdot c \cdot v \in L \\}$$

   Intuitively, suppose you have just finished matching a non-empty string $u \in L$ and peek at the next lookahead token $c$. If $c \in R(L)$, then $c$ might *still belong to $L$* (e.g., starting another iteration of a loop or an optional trailing suffix). If $c \notin R(L)$, then $L$ is definitely finished!

4. **`guarded` ($\gamma \in \mathbb{B}$)**: True if every free recursive variable referenced by $g$ is **guarded** by at least one consumed token before the recursive call.

### Why `flast` Matters: Three Concrete Examples

Consider sequencing two grammars $g_1 \cdot g_2$ (`seq g1 g2`) without backtracking:

- **Example 1 — Ambiguous loop boundary**: $g_1 = a^{\ast}$, $g_2 = a$.
  - $F(g_1) = \\{a\\}$, $R(g_1) = \\{a\\}$ (after matching one `a`, another `a` can still continue $a^{\ast}$), and $F(g_2) = \\{a\\}$.
  - Because $R(g_1) \cap F(g_2) = \\{a\\} \ne \emptyset$, when the parser sees `a` after matching `a`, 1-token lookahead cannot distinguish staying inside $a^{\ast}$ from moving on to $g_2$.
  - Moreover, $g_1$ is nullable ($\varepsilon \in a^{\ast}$), which also prevents single-token dispatch at the start of $g_1 \cdot g_2$.

- **Example 2 — Cleanly separable sequence**: $g_1 = a \cdot (\texttt{,} a)^{\ast}$, $g_2 = \texttt{]}$.
  - `g1.nullable = false`, $F(g_1) = \\{a\\}$, $R(g_1) = \\{\texttt{,}\\}$, and $F(g_2) = \\{\texttt{]}\\}$.
  - Since `g1.nullable = false` and $R(g_1) \cap F(g_2) = \emptyset$, the parser runs $g_1$ greedily until it sees `]` (or any non-comma token), knowing with certainty that $g_1$ has ended and $g_2$ begins.

- **Example 3 — Left-associative arithmetic (`arithGrammar`)**:
  - `factor` (`num | '(' expr ')'`): `nullable = false`, `first = {num, lp}`, `flast = {}` (once `num` or `rp` completes a `factor`, no further token can extend it).
  - `term` (`factor ('*' factor)*`): `nullable = false`, `first = {num, lp}`, `flast = {star}`.
  - `expr` (`term (('+' | '-') term)*`): `nullable = false`, `first = {num, lp}`, `flast = {plus, minus, star}`.
  - Notice `term` followed by `('+' | '-') term` is separable because `{star}` is disjoint from `{plus, minus}`! And inside `'(' expr ')'`, `expr` followed by `')'` is separable because `{plus, minus, star}` is disjoint from `{rp}`!

---

## 2. The Two Algebraic Side Conditions: `apart` and `separable`

With $(\nu, F, R)$, single-token determinism reduces to two decidable Boolean predicates ([Lasp/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Types.lean)):

```lean
/-- Can `L1 ∨ L2` be dispatched unambiguously with 1-token lookahead? -/
def apart (t1 t2 : Tp Tok) : Bool :=
  TokSet.disjoint t1.first t2.first && !(t1.nullable && t2.nullable)

/-- Can `L1 · L2` be parsed sequentially without backtracking? -/
def separable (t1 t2 : Tp Tok) : Bool :=
  TokSet.disjoint t1.flast t2.first && !t1.nullable
```

- **`apart t1 t2`** (required by `alt g1 g2`):
  1. $F_1 \cap F_2 = \emptyset$ (a single lookahead token uniquely chooses branch 1 or branch 2).
  2. $\neg(\nu_1 \land \nu_2)$ (at most one branch can match $\varepsilon$).
- **`separable t1 t2`** (required by `seq g1 g2`, `foldL`, and `foldL1`):
  1. $R_1 \cap F_2 = \emptyset$ (whenever $g_1$ could either continue or finish, the lookahead token uniquely decides).
  2. $\nu_1 = \texttt{false}$ ($g_1$ is non-nullable).

> **Why does `seq g1 g2` forbid a nullable left operand?**
> In Greibach Normal Form ([Chapter 4](./dgnf-normalization.md)), every nonterminal dispatches on its first token. If `g1` were nullable (say `opt a`), sequencing `(opt a) · b` would have to dispatch on `a` *or* jump straight into `b`'s productions on `b`. In `asp` and `lasp`, you instead factor the optional prefix explicitly as `(a *> b) <|> b` or use first-class `foldL`/`foldL1` for Kleene star. Enforcing $\nu_1 = \texttt{false}$ keeps `seq` normalization linear and ensures nullable placeholders never appear before a non-trivial continuation ([Chapter 9](./proofs-dgnf-soundness.md)).

---

## 3. Type Constructors & Typing Rules (`HasType`)

The type algebra computes composite types via pure operations ([Lasp/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Types.lean)):

| Grammar | Type Function | $\nu$ (`nullable`) | $F$ (`first`) | $R$ (`flast`) | $\gamma$ (`guarded`) |
|---|---|---|---|---|---|
| `bot` | `Tp.tBot` | `false` | $\emptyset$ | $\emptyset$ | `true` |
| `eps v` | `Tp.tEps` | `true` | $\emptyset$ | $\emptyset$ | `true` |
| `tok c` | `Tp.tTok c` | `false` | $\\{c\\}$ | $\emptyset$ | `true` |
| `alt g1 g2` | `tDisj t1 t2` | $\nu_1 \lor \nu_2$ | $F_1 \cup F_2$ | $R_1 \cup R_2$ | $\gamma_1 \land \gamma_2$ |
| `seq g1 g2` (non-empty) | `tConcat t1 t2` | $\nu_1 \land \nu_2$ | $F_1 \cup (\text{if }\nu_1\text{ then }F_2)$ | $R_2 \cup (\text{if }\nu_2\text{ then }F_2 \cup R_1)$ | $\gamma_1$ |
| `foldL _ _ body` | `tStar t` | `true` | $F$ | $R \cup F$ | $\gamma$ |
| `foldL1 _ seed body` | `tConcat tS (tStar tB)` | `false` | $F_S$ | $R_B \cup F_B \cup R_S$ | $\gamma_S$ |

Two subtle details in `tConcat` are essential for soundness:
1. **Empty-language absorption (`isEmptyType`)**: If either `t1` or `t2` denotes the empty language ($\nu = \texttt{false} \land F = \emptyset \land R = \emptyset$), then $L_1 \cdot L_2 = \emptyset$, so `tConcat` collapses $(\nu, F, R)$ to `tBot`—**while still preserving `t1.guarded`**. Otherwise an unguarded left-recursive definition like `fix fun p => seq p bot` would falsely appear guarded because `bot` made the sequence empty.
2. **Why `tConcat`'s guardedness is `t1.guarded` (ignoring `t2.guarded`)**: Because `separable t1 t2` ensures $\nu_1 = \texttt{false}$, `g1` **always consumes at least one token** before `g2` begins. Therefore any recursive variable appearing inside `g2` is automatically guarded by `g1`.

### Guardedness & Fixed Points (`fixRec`)

When checking `.fixRec binds idx` in environment `Γ` ([Lasp/Typecheck.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Typecheck.lean)):
1. Every recursive variable in `recs` is placed in the typing context with its **`guarded` bit forced to `false`** (`unmarkGuarded tps`).
2. Each recursive body is checked in `HList.append (unmarkGuarded tps) Γ`, yielding output types `tps'`.
3. A valid fixed point requires:
   - **Convergence**: `ctxTpEq tps tps' = true` (every component's `nullable`, `first`, `flast`, and `guarded` has stabilized).
   - **Guardedness**: `allGuarded tps' = true`.

Compare two examples:
- **Rejected (`fix fun e => e <|> tok .num`)**: Inside the body, `e` has `guarded = false`. Then `tDisj` computes `guarded = false && true = false`. At convergence, `allGuarded` fails with `TypeError.unguardedFix 0`.
- **Accepted (`fix fun e => tok .num <|> (tok .lp *>> e <<* tok .rp)`)**: Inside `seq (tok .lp) e`, `tok .lp` has `guarded = true` and `nullable = false`, so `tConcat` yields `guarded = true` even though `e` had `guarded = false`. Then `tDisj` yields `true && true = true`, and `allGuarded` succeeds.

---

## 4. Intrinsically Verified, Zero-Fuel Kleene Fixed-Point Typechecking

Many implementations of `asp` compute the fixed point of `fixRec` using an arbitrary loop fuel counter (`fuel := 100`) and return an internal error if it runs out. `lasp` instead implements **zero-fuel well-founded Kleene fixed-point iteration** paired with **intrinsic typing derivations** ([Lasp/Typecheck.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Typecheck.lean)).

### Intrinsic Derivations (`AnnChecked`)

The typechecker does not discard its proof of well-typedness. It returns a `CheckedGrammar` bundling both the annotated AST and a kernel-checked derivation `AnnChecked .nil raw ann`:

```lean
structure CheckedGrammar (arr : Type → Type → Type) (Tok : Type) [DecidableEq Tok]
    (Payload : Tok → Type) (α : Type) : Type 1 where
  raw  : Grammar arr Tok Payload [] α
  ann  : AnnGrammar arr Tok Payload [] α
  hAnn : AnnChecked .nil raw ann
```

### Why Kleene Iteration Always Terminates Without Fuel

Every grammar `g` mentions only finitely many tokens, collected in the universe list `U := tokensOfCtx Γ ++ tokensOf g`. Over $U$, each `Tp Tok` lives in the finite lattice $\mathcal{P}(U)^2 \times \mathbb{B}^2$ ordered componentwise by `TpLe4` ([Lasp/Proofs/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Types.lean)):

```lean
structure TpLe4 (t1 t2 : Tp Tok) : Prop extends TpLe t1 t2 where
  guard : t1.guarded = true → t2.guarded = true
```

The bottom element is `Tp.tMin = ⟨false, [], [], false⟩`. The finite **rank** of a type within universe $U$ counts how many bits and tokens are currently turned on:

$$\mathrm{rank}\_U(t) = \mathbf{1}\_{\nu} + \mathbf{1}\_{\gamma} + |U \cap F| + |U \cap R| \enspace\le\enspace 2 + 2|U|.$$

```mermaid
flowchart TD
    INIT["<b>Initialize</b><br/>cur = initMinCtx (rank = 0)"]:::surface
    STEP["<b>Evaluate Bodies</b><br/>res = recFn.run (unmarkGuarded cur ++ Γ)"]:::stage
    CONV{{"<b>Converged?</b><br/>ctxTpEq cur res.tps"}}:::warn
    GUARD{{"<b>Guarded?</b><br/>allGuarded res.tps"}}:::warn
    OK["<b>Accepted</b><br/>CheckedNode (.fixRec ...)"]:::ok
    ERR["<b>Rejected</b><br/>TypeError.unguardedFix"]:::err

    INIT --> STEP
    STEP --> CONV
    CONV -->|"No: cur ← res.tps<br/>(rank strictly grows)"| STEP
    CONV -->|"Yes (exact LFP)"| GUARD
    GUARD -->|"Yes"| OK
    GUARD -->|"No"| ERR

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef stage   fill:#eef2ff,stroke:#6366f1,color:#1e1b4b
    classDef warn    fill:#fffbeb,stroke:#f59e0b,color:#78350f
    classDef ok      fill:#ecfdf5,stroke:#10b981,color:#064e3b
    classDef err     fill:#fef2f2,stroke:#ef4444,color:#7f1d1d
```

To let Lean's kernel verify termination of `runFixLoop` with zero fuel, `checkNodeAux` returns a `CheckedFn g` bundling the executable `run` with two erased (`Prop`) invariants:
- **`bounded`**: every token in the inferred `first` and `flast` belongs to `U`.
- **`mono`**: if `CtxTpLe Γ1 Γ2`, then `TpLe4 r1.ann.tp r2.ann.tp`.

Starting at `cur0 = initMinCtx recs`, each iteration computes `res ← recFn.run (unmarkGuarded cur ++ Γ)`:
- Monotonicity and `cur0 = ⊥` maintain an ascending chain `cur ⊑ res.tps` (`hAsc`).
- If `ctxTpEq cur res.tps = true`, we have reached the **exact least fixed point**.
- Otherwise, `ctxTpEq cur res.tps = false` combined with `cur ⊑ res.tps` and boundedness inside $U$ proves a **strict increase in rank** (`ctxRank_lt_of_le_ne`), so the termination measure `maxCtxRank U recs - ctxRank U cur` strictly decreases at every step!

### Worked Trace of `runFixLoop` on `arithGrammar`

Watch `runFixLoop` converge on `expr` in our running arithmetic grammar (token universe $U = \\{\texttt{num}, \texttt{lp}, \texttt{rp}, \texttt{star}, \texttt{plus}, \texttt{minus}\\}$):

| Iteration | Input `cur` for `expr` (after `unmarkGuarded`) | Output `res.tps` for `expr` | Converged? |
|---|---|---|---|
| 0 | `(false, {}, {}, false)` | `(false, {num, lp}, {plus, minus, star}, true)` | No (`rank` jumps from 0 to 6) |
| 1 | `(false, {num, lp}, {plus, minus, star}, false)` | `(false, {num, lp}, {plus, minus, star}, true)` | **Yes!** (`ctxTpEq = true`, `allGuarded = true`) |

Only **two** iterations—and the termination proof works for arbitrarily complex mutually recursive and nested `fixRec` grammars!

> **Design highlight — Proving monotonicity of nested `fixRec` via Knaster–Tarski.**
> `checkNodeAux` must prove `mono` for the `.fixRec` case itself so that *nested* `fixRec`s inside outer `fixRec`s remain provably monotone. It proves `runFixLoop_le_prefixed`: any pre-fixed point under a larger context `Γ2 ≥ Γ1` bounds every Kleene iterate under `Γ1`, hence bounds the least fixed point. All three properties of `runFixLoop` (`bounded`, `is_fixpoint`, `le_prefixed`) share a single well-founded induction principle `runFixLoop_ind`.
