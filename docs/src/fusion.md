# Lexer–Parser Fusion

*Sources: [Lasp/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Fusion.lean), [Lasp/Error.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Error.lean), [Lasp/Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Runtime.lean)*

In a conventional two-stage parser, the lexer scans raw bytes into a stream of tagged tokens (`ArithTok.num 42`, `ArithTok.plus`, ...), and the parser consumes those tokens one by one—allocating token wrappers, branching on token tags, and running one giant global lexer DFA that recognizes every token in the entire language at every position, even when the current parser state only accepts two of them.

DGNF ([Chapter 4](./dgnf-normalization.md)) unlocks a far better architecture: **lexer–parser fusion** (*flap* §4, [Lasp/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Fusion.lean)). Because every DGNF nonterminal and loop dispatches immediately on a single leading terminal token, we can **inline each token's canonicalized regex directly into the nonterminal's productions** and erase the `Tok` type completely.

---

## 1. Erasing Tokens: From `DGNF` to `FusedGrammar`

Compare the types of `DGNF` and `FusedGrammar`:

```lean
-- Before fusion: parameterized by Tok and Payload : Tok → Type
structure DGNF (arr : Type → Type → Type) (Tok : Type) (Payload : Tok → Type) (α : Type)

-- After fusion: Tok and Payload are GONE; only the raw input type S (ByteArray) remains.
structure FusedGrammar (arr : Type → Type → Type) (S : Type) (α : Type) : Type 1 where
  ntSig        : List Type
  loopSig      : List Type
  start        : Idx ntSig α
  skipRegex    : Regex
  hSkipNonNull : skipRegex.nullable = false
  nts          : HList (FusedNT ntSig loopSig arr S) ntSig
  loops        : HList (FusedLoop ntSig loopSig arr S) loopSig
  errorTable   : Array (List ErrorItem)
```

For each terminal production `tp = ⟨tok, seq⟩` of a DGNF nonterminal, `Fusion.fuseTerms` finds every `CanonRule` in `lex.tokenRules` that emits `tok` and pairs its disjoint, non-nullable regex `cr.regex` directly with `tp.seq` and a `FusedPayload`:

```lean
structure FusedProd (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (S : Type) (r : Type) : Type 1 where
  regex    : Regex
  hNonNull : regex.nullable = false
  valType  : Type
  payload  : FusedPayload arr S valType
  seq      : NTSeq ntSig loopSig arr valType r
```

Look at what happens to our running `arithGrammar`:
- At the `expr` nonterminal, only `num` (`[0-9]+`) and `lp` (`'('`) are valid leading tokens. Its `FusedNT` therefore contains **only** whitespace (`skip`), `[0-9]+` (with `.int` payload), and `'('` (with `.unit` payload).
- At the `term` loop, only `star` (`'*'`) and whitespace exist—so the loop's DFA is literally a 2-character scanner for whitespace and `'*'`.
- `ArithTok` disappears completely from `FusedGrammar` and the generated native code.

Because `Fusion.matchCanonRule` aligns `Payload expectedTok` with the rule's payload type via a kernel equality witness (`h : expectedTok = t'`, `hEq : Payload t' = ...`), token erasure is 100% type-safe with zero `unsafeCoerce`.

---

## 2. The Longest-Match Prefix-Conflict Subtlety

Here is one of the most interesting—and easy-to-miss—subtleties in lexer–parser fusion (*flap* §4.2).

Suppose a language has two lexer rules:
- Rule 0: `"if"` $\Rightarrow$ `Tok.kwIf`
- Rule 1: `[a-z]+` $\Rightarrow$ `Tok.ident`

Suppose the current nonterminal `stmt` **only accepts `Tok.kwIf`** (not `Tok.ident`), and the input is `"iffy"`.

- **In a separate lexer + parser**: Under **longest-match** (maximal munch) lexing, the lexer scans `"iffy"`, matches Rule 1 (`Tok.ident`, length 4 > length 2), emits `Tok.ident "iffy"`, and the parser **rejects** `Tok.ident` as a syntax error.
- **In a naive fused parser**: If `stmt`'s fused DFA simply dropped Rule 1 (`[a-z]+`) because `stmt` does not accept `Tok.ident`, then on `"iffy"` the DFA would match `"if"` (length 2), stop at `'f'` (dead transition), accept `Tok.kwIf`, and leave `"fy"` behind—**silently misparsing `"iffy"` as `kwIf` followed by `"fy"`!**

### How `FusedNT.reject` & `hasPrefixConflict` Solve It

A non-accepted rule $r_O$ can interfere with an accepted rule $r_A$ under longest-match **if and only if** some string $u \in \mathcal{L}(r_A)$ is a **proper prefix** of some string $u \cdot v \in \mathcal{L}(r_O)$ (with $v \ne \varepsilon$).

Expressed via Brzozowski derivatives, this holds if and only if differentiating the pair $(r_A, r_O)$ along $u$ reaches a pair $(p, q) = (D_u(r_A), D_u(r_O))$ such that:
1. $p$ is **nullable** ($\varepsilon \in \mathcal{L}(p)$, meaning $u \in \mathcal{L}(r_A)$), AND
2. $q$ **can still consume at least one byte** (`canExtend q = true`, meaning $\exists b, D_b(q) \ne \bot$, so some non-empty suffix $v$ extends $u$ in $r_O$).

Here is the product-automaton BFS on `rA = "if"` and `rO = [a-z]+ ∩ ¬"if"`:

```mermaid
flowchart TD
    S0["<b>State 0 (start)</b><br/>(if, [a-z]+ ∩ ¬if)"]:::surface
    S1["<b>State 1</b><br/>(f, [a-z]* ∩ ¬f)"]:::stage
    S2["<b>State 2</b><br/>(ε, [a-z]+)"]:::warn
    CF["<b>Prefix Conflict Detected</b><br/>rA.nullable = true ∧ canExtend rO = true"]:::err

    S0 -->|"'i'"| S1
    S1 -->|"'f'"| S2
    S2 -->|"retain rO in fnt.reject"| CF

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef stage   fill:#eef2ff,stroke:#6366f1,color:#1e1b4b
    classDef warn    fill:#fffbeb,stroke:#f59e0b,color:#78350f
    classDef err     fill:#fef2f2,stroke:#ef4444,color:#7f1d1d
```

That BFS is literally `Fusion.hasPrefixConflict` ([Lasp/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Fusion.lean)):

```lean
def hasPrefixConflict (rAcc rOther : Regex) (maxStates : Nat := 1024) : Bool :=
  if rAcc == .bot || rOther == .bot then false
  else bfs maxStates [(rAcc, rOther)] [(rAcc, rOther)]
where
  bfs (budget : Nat) (queue : List (Regex × Regex)) (seen : List (Regex × Regex)) : Bool :=
    match budget, queue with
    | 0, _ => true -- conservative: keep rOther in reject if state budget exceeded
    | _, [] => false
    | b + 1, (rA, rO) :: qs =>
      if rA == .bot || rO == .bot then bfs b qs seen
      else if rA.nullable && canExtend rO then true
      else
        let classes := Regex.charClassesMany [rA, rO]
        let nexts := classes.filterMap fun cls =>
          cls.firstByte.map fun b => (rA.deriv b, rO.deriv b)
        let fresh := nexts.filter fun st =>
          st.1 != .bot && st.2 != .bot && !seen.contains st
        bfs b (qs ++ fresh) (fresh ++ seen)
```

For each nonterminal (or loop), `computeReject` forms the union $r_A$ of all accepted production regexes plus `skipRegex`, tests each non-accepted canonical rule $r_O$ with `hasPrefixConflict`, and unions only the conflicting ones into `fnt.reject`:
- **When a conflict exists** (`"if"` vs. `[a-z]+`, or `":"` vs. `":="`): `fnt.reject` retains `[a-z]+` (or `":="`). On `"iffy"`, the fused DFA follows `reject` to length 4 > length 2 and reports a parse error—matching the separate lexer identically.
- **When the lexer is prefix-free** (as in JSON, CSV, PPM, Dyck, S-expressions, and `arithLexer`): `hasPrefixConflict` proves zero conflicts and sets `fnt.reject = .bot`, dropping non-accepted tokens completely.
- **Conservative fallback**: If a pathological regex exceeds `maxStates = 1024`, `hasPrefixConflict` returns `true` (retaining the rule in `reject`), so the optimization is never unsound.

---

## 3. Zero-Copy `ByteSpan` Payloads & Dead-Payload Elimination

Token actions in `LexAction` ([Lasp/Lexer.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Lexer.lean)) lower to six `FusedPayload` variants:

| `FusedPayload` | Meaning | Allocates Slice? |
|---|---|---|
| `.unit` | Discard lexeme, return `()` | Never |
| `.const c` | Discard lexeme, return staged constant `c` | Never |
| `.int` | Inline base-10 ASCII integer parse (`scanParseUIntInline`) | Never |
| `.withSpan f` | Pass zero-copy `ByteSpan := { bs, start, stop }` to `f` | Never |
| `.slice` | Extract `bs.extract start stop` | Only if `usesInput = true` |
| `.withFn f` | Extract slice and apply `f` | Only if `usesInput = true` |

Two mechanisms work together for high throughput:
1. **`ByteSpan`** ([Lasp/Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Runtime.lean)): For JSON strings, HTTP headers, or URI paths, `emitWithSpan` passes a lightweight `(bs, start, stop)` slice descriptor directly to a pure decoder without copying bytes into an intermediate `ByteArray`.
2. **Dead-payload elimination**: Even for `.slice`, `.withFn`, `.withSpan`, or `.int`, if the downstream `NTSeq` satisfies `seq.usesInput = false` (e.g., inside `skipMany` or `g1 *>> g2`), the code generator skips payload extraction altogether.

---

## 4. The Well-Founded Unstaged Interpreter (`interpFused`)

[Lasp/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Fusion.lean) also provides a self-contained, zero-`unsafeCoerce` **unstaged reference interpreter** (`interpFused` and `interpFusedPrefix`) that executes any `FusedGrammar` directly over a `ByteArray`.

It plays two critical roles:
1. **Zero-cost cold-path diagnostics**: The hot native parser emitted by `compile_parser` allocates no error state. Only when the hot path fails does it call `@[noinline] coldError`, which re-runs `interpFused` to produce structured UTF-8 line/column diagnostics with expected token sets (`errorTable`) and source snippets ([Lasp/Error.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Error.lean)).
2. **Differential testing oracle**: Every compiled parser in `lasp-test` is differentially verified against `interpFused` and `Std.Internal.Parsec`.

> **Design highlight — Zero-fuel termination of `interpFused` via `hNonNull`.**
> Because every `FusedProd` and every `skip` rule carries `hNonNull : regex.nullable = false`, `longestMatchLoop` proves that any successful match strictly advances `pos : Nat` (`bs.size - pos' < bs.size - pos`). Combining remaining input length with a lexicographic measure `(bs.size - pos, isRunSeq, seq.length)` lets Lean's kernel prove termination of `interpFused` with **zero fuel parameters**.
