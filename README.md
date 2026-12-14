# lasp

**`lasp`** (*Lean Algebraic Staged Parser*) is a typed algebraic parser combinator library for Lean 4. It targets a restricted class of unambiguous context-free grammars (LL(1)-like deterministic grammars guarded by an algebraic type system) that can be parsed **without backtracking in guaranteed linear time**.

Grammars and lexers are written declaratively using higher-order combinators, statically verified for unambiguity and non-nullability at compile time, normalized into Deterministic Greibach Normal Form (DGNF), fused with the lexer to erase intermediate token streams, and compiled via Lean 4 metaprogramming into specialized native code. Core properties of the library and compiler—including predicate optimization, Brzozowski derivatives, lexer disjointness, algebraic type soundness, end-to-end DGNF normalization and lexer–parser fusion semantic preservation, and runtime scanner safety—are formally machine-checked in Lean 4 with zero `sorry`s.

`lasp` builds on the foundational papers:
- Neelakantan R. Krishnaswami and Jeremy Yallop, [*A Typed, Algebraic Approach to Parsing*](https://www.cl.cam.ac.uk/~jdy22/papers/a-typed-algebraic-approach-to-parsing.pdf) (PLDI 2019)
- Jeremy Yallop, Ningning Xie, and Neel Krishnaswami, [*flap: A Deterministic Parser with Fused Lexing*](https://xnning.github.io/papers/pldi23flap.pdf) (PLDI 2023)

## Highlights

- **Guaranteed linear-time parsing with zero backtracking**: An algebraic type system (with zero-fuel well-founded Kleene fixed-point inference) rejects ambiguous alternations, left recursion, unguarded fixed points, and nullable lexer rules at compile time.
- **Declarative combinators, native fused performance**: Write composable lexers and grammars in Lean 4 with RFC 3629 UTF-8 regex combinators and zero-copy `ByteSpan` token decoders; `compile_parser` and `compile_prefix_parser` fuse lexing and parsing into a single zero-copy pass over `ByteArray` reaching up to **2.7 GB/s**.
- **Machine-checked formal proofs**: Total DGNF normalization (`flap` Theorem 3.7: `norm_no_leftover_vars`, `normalize_validate_nil`) and end-to-end semantic preservation (`normalize_sound`, `fuse_sound`, `compile_pipeline_sound`), alongside derivative, lexer, type-soundness, SIMD lookup-table, and runtime-scanner proofs, are formally verified in Lean 4 with zero `sorry`s.
- **Zero-cost cold-path diagnostics**: Hot paths run with zero error-state allocation and fall back on failure to structured UTF-8 line/column diagnostics with expected token sets and source snippets.

## Quick Start

Define a token type, a lexer, and a grammar using `act%` / `const%` for semantic actions, then compile them with `compile_parser`:

```lean
import Lasp

open Lasp Lasp.Hoas Lasp.Lexer

inductive ArithTok where
  | num | plus | minus | star | lp | rp
  deriving DecidableEq, Repr

instance : TokenName ArithTok where
  tokenName
    | .num => "number" | .plus => "'+'" | .minus => "'-'"
    | .star => "'*'"   | .lp => "'('"   | .rp => "')'"

abbrev ArithPayload : ArithTok → Type
  | .num => Int
  | _    => Unit

def arithLexer : StagedLexer ByteArray ArithTok ArithPayload :=
  [ Regex.plus (Regex.oneOf " \t\n\r") ==> skip
  , Regex.plus Regex.digit             ==> emitInt .num
  , Regex.char '+'                     ==> emitUnit .plus
  , Regex.char '-'                     ==> emitUnit .minus
  , Regex.char '*'                     ==> emitUnit .star
  , Regex.char '('                     ==> emitUnit .lp
  , Regex.char ')'                     ==> emitUnit .rp
  ]

def arithGrammar : StagedGrammar ArithTok ArithPayload Int :=
  fix fun expr =>
    let factor :=
      tok ArithTok.num
        <|> between (tok ArithTok.lp) (tok ArithTok.rp) expr
    let term :=
      chainl1 factor (tok ArithTok.star $>> const% (fun (a b : Int) => a * b))
    let addOp :=
      (tok ArithTok.plus $>> const% (fun (a b : Int) => a + b))
        <|> (tok ArithTok.minus $>> const% (fun (a b : Int) => a - b))
    chainl1 term addOp

compile_parser parseArith (arithLexer, arithGrammar)

#eval parseArith "(10 + 20) * 3 - 5".toUTF8
-- Except.ok 85
```

### Comparison with `Std.Internal.Parsec`

| Aspect | `Std.Internal.Parsec` | `lasp` |
|---|---|---|
| Grammar class | Arbitrary backtracking PEG / recursive descent | Restricted unambiguous deterministic CFGs (linear time) |
| Ambiguity / left recursion | Silently backtracks or diverges at runtime | Rejected statically at compile time |
| Lexing & whitespace | Interleaved manually inside parser rules | Declarative lexer fused automatically with the grammar |
| Semantic actions | Ordinary Lean functions | Staged actions (`act%` / `const%`) |
| Compilation | Interpreted combinator closures | Staged Lean 4 metaprogramming (`compile_parser`) |

## Formal Verification

Seven proof modules under `Lasp/Proofs/` verify core compiler and runtime properties—including end-to-end semantic preservation of the compilation pipeline—with zero `sorry`s:

| Module | Key Machine-Checked Theorems |
|---|---|
| `Lasp.Proofs.ByteSet` | Boolean algebra laws, `synthesizePred_sound` (exactness of predicate synthesis for all 256-bit sets), `buildAsciiNibbleLut_sound` (exactness of 16-byte SIMD nibble LUTs) |
| `Lasp.Proofs.Regex` | `nullable_iff`, smart-constructor exactness, `deriv_correct` (Brzozowski derivative fundamental theorem), `charClasses_deriv_invariant` (alphabet compression soundness) |
| `Lasp.Proofs.Lexer` | `canonRule_nonEmpty`, `fusedProd_nonEmpty`, `canonicalize_pairwise_disjoint` (priority-preserving lexer rules are pairwise disjoint) |
| `Lasp.Proofs.Grammar` | `hasType_sound` (algebraic type soundness over full Kleene least fixed-point `MatchesG` including mutually recursive `fixRec`), `hasType_alt_unambiguous` (single-token lookahead unambiguity of alternations) |
| `Lasp.Proofs.Fusion` | `fuse_sound` (bidirectional semantic preservation of lexer–parser fusion: `MatchesFusedWithTrail (Fusion.fuse lex g) bs ↔ ∃ ts, LexMatches lex bs ts ∧ MatchesDGNF g ts`) |
| `Lasp.Proofs.DGNF` | `norm_no_leftover_vars`, `normalize_dgnf_nodup`, `normalize_dgnf_guarded_eps`, `normalize_validate_nil` (`flap` Theorem 3.7: total normalization always produces a valid, placeholder-free DGNF), `normalize_sound` (`MatchesDGNF (DGNFNorm.normalize cg) w ↔ MatchesG .nil cg.raw w`), `compile_pipeline_sound` (end-to-end byte-level semantic preservation) |
| `Lasp.Proofs.Runtime` | `scanUntil1_ge`, `scanUntil1_le`, `scanUntil1_stop`, and monotonicity/bounds proofs for bulk byte scanners |

In addition, Lean's dependent types enforce structural compiler invariants directly in the IR: the zero-fuel typechecker returns an intrinsically verified `AnnChecked` derivation, lexer rules carry `regex.nullable = false` proofs, `DGNFNorm.normalize` is total (requiring no runtime DGNF validation), and DGNF tables use signature-indexed heterogeneous lists with no placeholder states or casts.

## Benchmarks

Evaluated across 10 real-world and synthetic grammars against Lean 4's `Std.Internal.Parsec.ByteArray` (median latency and throughput in MB/s):

```mermaid
xychart-beta
    title "Throughput Comparison: lasp vs Std.Internal.Parsec.ByteArray (MB/s)"
    x-axis ["http", "prom", "json", "csv", "toml", "ppm", "pgn", "sexp", "dyck", "arith"]
    y-axis "Throughput (MB/s)" 0 --> 2800
    bar [2512, 1361, 1339, 1211, 1169, 1046, 527, 444, 119, 81]
    bar [104, 79, 204, 155, 78, 79, 38, 63, 74, 23]
```

| Benchmark | Size | `lasp` | `Std.Internal.Parsec` | Speedup |
|---|---:|---:|---:|---:|
| **http** (HTTP/1.1 requests) | 429 KB | 174.9 μs (**2,512 MB/s**) | 4,208.1 μs (104 MB/s) | **24.06×** |
| **prom** (Prometheus metrics) | 384 KB | 289.6 μs (**1,361 MB/s**) | 4,983.9 μs (79 MB/s) | **17.21×** |
| **json** (JSON stream) | 76 KB | 58.2 μs (**1,339 MB/s**) | 383.0 μs (204 MB/s) | **6.58×** |
| **csv** (RFC 4180 CSV) | 609 KB | 515.1 μs (**1,211 MB/s**) | 4,040.1 μs (155 MB/s) | **7.84×** |
| **toml** (TOML config) | 261 KB | 229.0 μs (**1,169 MB/s**) | 3,434.8 μs (78 MB/s) | **15.00×** |
| **ppm** (PPM P3 image) | 262 KB | 257.1 μs (**1,046 MB/s**) | 3,387.8 μs (79 MB/s) | **13.18×** |
| **pgn** (Chess PGN games) | 249 KB | 485.5 μs (**527 MB/s**) | 6,738.2 μs (38 MB/s) | **13.88×** |
| **sexp** (S-expressions) | 256 KB | 591.1 μs (**444 MB/s**) | 4,183.8 μs (63 MB/s) | **7.08×** |
| **dyck** (Balanced parens) | 29 KB | 255.0 μs (**119 MB/s**) | 409.1 μs (74 MB/s) | **1.60×** |
| **arith** (BigInt arithmetic) | 256 KB | 3,233.3 μs (**81 MB/s**) | 11,229.0 μs (23 MB/s) | **3.47×** |
| **Geometric mean** | — | — | — | **8.64×** |

Across representative grammars, `lasp` also runs **6.51×** faster (geomean) than idiomatic hand-written imperative Lean 4 (`do`/`while`/`mut` over `ByteArray`) and **620.9×** faster than the unstaged interpreter.

### Lean 4 Standard Library Drop-In Replacements

As a practical validation, we also implemented drop-in `lasp` replacements producing the exact AST types of six `Std.Internal.Parsec`-based parsers in Lean 4's standard library (`StdLratPoc`, `StdHttpPoc`, `StdJsonPoc`), verified for exact output equality:

| Stdlib Parser Replaced | Workload | `lasp` Drop-In | Lean 4 Stdlib | Speedup |
|---|---:|---:|---:|---:|
| **`Std.Tactic.BVDecide.LRAT.Parser.Text`** | 195 KB (5,000 actions) | 991.3 μs (**202.1 MB/s**) | 2,135.0 μs (93.9 MB/s) | **2.15×** |
| **`Lean.Meta.Tactic.BVDecide.External.ModelParser`** | 182 KB (30,000 literals) | 701.4 μs (**266.5 MB/s**) | 1,829.3 μs (102.2 MB/s) | **2.61×** |
| **`Std.Http.Protocol.H1` (Request-Line + Headers)** | 184 KB (500 requests + body) | 2,035.9 μs (**92.7 MB/s**) | 6,996.3 μs (27.0 MB/s) | **3.44×** |
| **`Std.Http.Protocol.H1.parseRequestLine` (40 methods)** | 116 KB (4,000 lines) | 3,187.5 μs (**37.5 MB/s**) | 11,328.7 μs (10.6 MB/s) | **3.55×** |
| **`Std.Http.URI.Parser.parseRequestTarget`** | 167 KB (2,000 URIs) | 9,645.7 μs (**17.8 MB/s**) | 15,354.2 μs (11.2 MB/s) | **1.59×** |
| **`Lean.Json.parse` (`String` drop-in)** | 64 KB (80 real objects) | 315.1 μs (**209.1 MB/s**) | 498.6 μs (132.2 MB/s) | **1.58×** *(up to **3.50×** on numeric arrays)* |
| **Geometric mean** | — | — | — | **2.36×** |

## Architecture

```mermaid
flowchart LR
    A["HOAS Grammar & Lexer"] --> B["Lexer Canonicalization<br/>(non-null & disjoint)"]
    A --> C["Algebraic Typechecker<br/>(unambiguity & HasType)"]
    C --> D["DGNF Normalization<br/>(tail loops & sharing)"]
    B --> E["Lexer-Parser Fusion<br/>(token erasure)"]
    D --> E
    E --> F["Brzozowski DFA &<br/>ByteSet Synthesis"]
    F --> G["Lean 4 Codegen<br/>(compile_parser)"]
    G --> H["Native Binary +<br/>AVX2/SSE2 Kernels"]
```

1. **Lexer Canonicalization**: Verifies every rule is non-nullable and disambiguates overlapping rules by priority using regex complement and intersection.
2. **Algebraic Typechecking**: Computes `(nullable, first, follow-last)` types via well-founded Kleene fixed-point recursion on the finite grammar token lattice and enforces `apart` / `separable` invariants so every choice is resolved in 1 token of lookahead.
3. **DGNF Normalization**: Totally converts checked grammars into Deterministic Greibach Normal Form with explicit tail-recursive loops (`manyFoldL` / `sepByFoldL` / `chainl1`) and structural sharing.
4. **Lexer–Parser Fusion**: Substitutes canonical token regexes into every nonterminal and loop, erasing the intermediate token stream while preserving longest-match semantics.
5. **DFA Compilation & Codegen**: Builds memoized Brzozowski DFAs over compressed equivalence classes and emits specialized Lean 4 functions (`compile_parser` for full inputs and `compile_prefix_parser` for streaming/prefix parsing) compiled through LCNF to C.

### Key Optimizations

- **Proof-carrying zero-overhead indexing**: *Context*: Standard `ByteArray` indexing uses `Nat` bounds checks. *Approach*: Hot paths index with native `USize` and erased `pos < len` proofs via `ByteArray.uget`. *Impact*: Compiles to single unchecked C loads with zero `Nat` boxing or reference counting.
- **Zero-copy `ByteSpan` token decoding**: *Context*: Slicing matched tokens into temporary `ByteArray`s allocates on every string, header, or number token. *Approach*: `Lexer.emitWithSpan` passes a `(bs, start, stop)` view directly to token decoders, backed by single-allocation `ByteArray → String` copying (`lasp_bytes_to_string`) and SIMD byte search. *Impact*: Eliminates intermediate buffer copies in AST-building parsers such as `Lean.Json.parse` and `Std.Http`.
- **First-order scanners and AVX2/SSE2 SIMD kernels**: *Context*: Generic byte loops bottleneck on long strings, headers, CSV fields, and comments. *Approach*: Self-looping DFA states synthesize cost-ordered predicates (`eq`, `range`, `orRange`, `bitmask64`, `lut`) and dispatch stop-byte and ASCII nibble-LUT runs to runtime-detected AVX2/SSE2 kernels. *Impact*: Pushes `http` to 2.5+ GB/s and `prom`/`json`/`csv` past 1.2 GB/s.
- **0/1-space inline whitespace peels**: *Context*: Whitespace skippers are invoked at almost every token boundary, where 0 or 1 spaces dominate. *Approach*: Emit an inline 2-byte register-bitmask check before calling the general whitespace/comment scanner. *Impact*: Eliminates out-of-line calls on single-space separators, yielding +87% on `ppm` and +44% on `toml`.
- **DFA state inlining, leaf NT inlining, and fused integer scanning**: *Context*: Multi-state DFAs and leaf nonterminals (delimiters, `\r\n`, `[0-9]+` integers) introduce function calls and `ParseRes` allocations. *Approach*: Inline 1-hop DFAs, leaf states, linear keyword chains, 1–4 byte literal NTs, and 1–3 digit unrolled CPS integer scanning. *Impact*: Eliminates per-token allocations and double-scanning, lifting `ppm` past 1 GB/s.

## Development

Enter the reproducible Nix development shell (Lean 4.35.0, Lake, GCC/Clang):

```bash
nix develop
```

Build the library and verify all formal proofs:

```bash
lake build Lasp
```

Run the test suite (static rejection tests, synthesizer tests, diagnostics, and full differential verification across all 10 benchmarks plus the stdlib drop-in PoCs):

```bash
lake exe lasp-test
```

Run benchmarks:

```bash
lake exe lasp-bench               # lasp vs Std.Internal.Parsec.ByteArray (all 10)
lake exe lasp-bench --stdlib      # lasp drop-ins vs Lean 4 stdlib (LRAT, Model, HTTP, URI, JSON)
lake exe lasp-bench --json-stdlib # lasp-json vs Lean.Json.parse across 3 JSON corpora
lake exe lasp-bench --handwritten # lasp vs hand-written imperative Lean 4
lake exe lasp-bench --unstaged    # staged vs unstaged lasp
lake exe lasp-bench --stats       # DGNF / Fusion compile-time statistics
```
