# Glossary & Theorem Reference

A quick-reference index of the core terms, intermediate representations, and machine-checked theorems in `lasp`.

---

## Core Concepts & Terms

| Term | Meaning | Where Covered |
|---|---|---|
| **Algebraic Grammar Type (`Tp`)** | 4-tuple $(\nu, F, R, \gamma)$ (`nullable`, `first`, `flast`, `guarded`) characterizing a context-free grammar expression for compositional 1-token determinism. | [Chapter 3](./type-system.md), [Lasp/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Types.lean) |
| **Apartness (`Tp.apart`)** | Side condition for `alt g1 g2`: $F_1 \cap F_2 = \emptyset$ and $\neg(\nu_1 \land \nu_2)$. Guarantees unambiguous 1-token alternation dispatch. | [Chapter 3](./type-system.md), [Lasp/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Types.lean) |
| **Brzozowski Derivative (`Regex.deriv`)** | Left quotient $D_b(L) = \\{w \mid b \cdot w \in L\\}$ computed syntactically by recursion on extended `Regex` (including `inter` and `compl`). | [Chapter 2](./regex-and-lexing.md), [Lasp/Regex.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Regex.lean) |
| **`ByteSet` & `ByteSetPred`** | 256-bit character class (`4 × UInt64`) compiled into minimal branchless predicates (`eq`, `range`, `orRange`, `bitmask64`, `lut`) or 16-byte SIMD nibble LUTs. | [Chapter 2](./regex-and-lexing.md), [Lasp/Regex/ByteSet.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Regex/ByteSet.lean) |
| **Canonical Lexer (`CanonicalLexer`)** | Priority-disjointified lexer where $r_i' = r_i \cap \neg\bigcup_{k<i} r_k$ and every rule carries a proof `hNonNull : regex.nullable = false`. | [Chapter 2](./regex-and-lexing.md), [Lasp/Lexer.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Lexer.lean) |
| **Derivative Equivalence Classes (`charClasses`)** | Coarsest partition of the 256-byte alphabet into `ByteSet`s whose bytes all yield identical Brzozowski derivatives, avoiding 256-way DFA probing. | [Chapter 2](./regex-and-lexing.md), [Lasp/Regex.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Regex.lean) |
| **DGNF (Deterministic Greibach Normal Form)** | Normal form where every nonterminal has pairwise-distinct leading terminal tokens (`n → c · seq`) plus optional `eps`, guarded $\varepsilon$-productions, and zero placeholder variables. | [Chapter 4](./dgnf-normalization.md), [Lasp/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/DGNF.lean) |
| **Follow-Last (`flast`)** | Set of tokens $R(L)$ that can immediately follow a non-empty valid prefix of $L$ (tokens that continue a match rather than ending it). | [Chapter 3](./type-system.md), [Lasp/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Types.lean) |
| **Fused Grammar (`FusedGrammar`)** | Token-free IR produced by `Fusion.fuse`: terminal tokens are replaced by canonical regexes, `skip` regexes, and minimal prefix-conflict `reject` regexes. | [Chapter 5](./fusion.md), [Lasp/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Fusion.lean) |
| **Guardedness (`guarded`)** | Static invariant ensuring every recursive variable in `fixRec` is preceded by at least one consumed token, ruling out direct and mutual left recursion. | [Chapter 3](./type-system.md), [Lasp/Typecheck.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Typecheck.lean) |
| **Kleene Fixed-Point Theorem** | For a Scott-continuous operator $F$ on a complete lattice, $\mathrm{lfp}(F) = \bigcup_{n \ge 0} F^n(\bot)$. Used in `runFixLoop`, `MatchesG`, and `MatchesOpen_NT`. | [Chapter 3](./type-system.md), [Chapter 8](./proofs-regex-lexer-types.md), [Chapter 9](./proofs-dgnf-soundness.md) |
| **Kripke HOAS (`Hoas`)** | Weakening-polymorphic surface combinator representation (`∀ {ctx'}, Ren ctx ctx' → Grammar ... ctx' α`) that lowers higher-order Lean binders to typed de Bruijn syntax without casts. | [Chapter 1](./hoas-and-syntax.md), [Lasp/Hoas.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Hoas.lean) |
| **Open-State Oracle Semantics (`MatchesOpen_NT`)** | Denotational semantics of intermediate normalization states parameterized by an oracle $\Phi$ assigning hypothetical languages to active `fixRec` placeholders. | [Chapter 9](./proofs-dgnf-soundness.md), [OpenSem.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/OpenSem.lean) |
| **Park Fixed-Point Induction (`matchesOpen_ind`)** | Proof principle $F(P) \subseteq P \implies \mathrm{lfp}(F) \subseteq P$ reducing open-state language inclusions to 4 one-step closure checks. | [Chapter 9](./proofs-dgnf-soundness.md), [OpenSem.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/OpenSem.lean) |
| **Prefix Conflict (`hasPrefixConflict`)** | Occurs when a lexeme accepted by a nonterminal is a proper prefix of a non-accepted token rule; detected via derivative product-automaton BFS to preserve longest-match semantics. | [Chapter 5](./fusion.md), [Lasp/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Fusion.lean) |
| **Separability (`Tp.separable`)** | Side condition for `seq g1 g2` and loops: $R_1 \cap F_2 = \emptyset$ and $\nu_1 = \texttt{false}$. Guarantees unambiguous sequential composition. | [Chapter 3](./type-system.md), [Lasp/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Types.lean) |
| **`SigMap` / `StateExt` / `TypedStateExt`** | Unified signature-indexed map and composable monotonic state-extension proof combinators shared across the DGNF proof modules. | [Chapter 7](./proof-overview.md), [Lasp/Ctx.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Ctx.lean), [NormPost.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormPost.lean) |
| **Staged Action (`SAct` / `act%` / `const%`)** | Dual-mode semantic action storing both a kernel-typechecked function `fn : α → β` and a simplifiable `ActExpr` AST with automatic `usesArg` dead-payload analysis. | [Chapter 1](./hoas-and-syntax.md), [Chapter 6](./metaprogramming-codegen.md), [Lasp/Action.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Action.lean) |

---

## Core Machine-Checked Theorems

All theorems below are formally proved in Lean 4 with **zero `sorry`s**:

| Theorem | Module | Statement (Summary) |
|---|---|---|
| `ByteSet.synthesizePred_sound` | [Proofs/ByteSet.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/ByteSet.lean) | `evalPred (synthesizePred s) b = s.mem b` for every 256-bit `ByteSet s` and byte `b`. |
| `ByteSet.buildAsciiNibbleLut_sound` | [Proofs/ByteSet.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/ByteSet.lean) | 16-byte SIMD nibble LUT matches `s.mem b` bit-for-bit for every ASCII-only `ByteSet`. |
| `Regex.nullable_iff` | [Proofs/Regex.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Regex.lean) | `r.nullable = true ↔ r.Matches []`. |
| `Regex.deriv_correct` | [Proofs/Regex.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Regex.lean) | `(r.deriv b).Matches w ↔ r.Matches (b :: w)` (Brzozowski derivative fundamental theorem). |
| `Regex.charClasses_deriv_invariant` | [Proofs/Regex.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Regex.lean) | All bytes in the same `charClasses` partition yield identical Brzozowski derivatives. |
| `Lexer.canonicalize_pairwise_disjoint` | [Proofs/Lexer.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Lexer.lean) | No byte string can match two distinct canonicalized lexer rules ($i < j$). |
| `Lexer.canonRule_nonEmpty` / `fusedProd_nonEmpty` | [Proofs/Lexer.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Lexer.lean) | Every match of a canonicalized or fused rule is non-empty (`w ≠ []`). |
| `hasType_sound` | [Proofs/Grammar.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Grammar.lean) | Every well-typed grammar (`HasType Γ g tp`) satisfies its `(nullable, first)` invariants over full Kleene `MatchesG`. |
| `hasType_alt_unambiguous` | [Proofs/Grammar.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Grammar.lean) | Well-typed alternations (`apart tp1 tp2`) never both match `[]` and never share a starting token. |
| `norm_no_leftover_vars` | [Proofs/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF.lean) | Normalizing any closed `CheckedGrammar` eliminates all placeholder variables (`vars = []` everywhere). |
| `normalize_dgnf_nodup` | [Proofs/DGNF/Validate.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Validate.lean) | Every NT and loop in `DGNFNorm.normalize cg` has pairwise-distinct leading tokens (*flap* Thm 3.7). |
| `normalize_dgnf_guarded_eps` | [Proofs/DGNF/Validate.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Validate.lean) | Every nullable NT and loop inside any `NTSeq` is guarded against its continuation's `FIRST` set (*flap* Thm 3.7). |
| `normalize_validate_nil` | [Proofs/DGNF/Validate.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Validate.lean) | `DGNF.validate (DGNFNorm.normalize cg) = []` for every `CheckedGrammar` (*flap* Thm 3.7). |
| `normalize_sound` | [Proofs/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF.lean) | `MatchesDGNF (DGNFNorm.normalize cg) w ↔ MatchesG .nil cg.raw w` (*flap* Thm 3.8). |
| `fuse_sound` | [Proofs/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Fusion.lean) | `MatchesFusedWithTrail (Fusion.fuse lex g) bs ↔ ∃ ts, LexMatches lex bs ts ∧ MatchesDGNF g ts`. |
| `compile_pipeline_sound` | [Proofs/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF.lean) | End-to-end byte-level soundness composing `normalize_sound` and `fuse_sound`. |
| `Runtime.scanUntil1_ge` / `le` / `stop` | [Proofs/Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Runtime.lean) | Monotonicity, bounds safety, and delimiter stop exactness for bulk `USize` byte scanners. |
