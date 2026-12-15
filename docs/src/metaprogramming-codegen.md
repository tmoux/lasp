# Lean 4 Metaprogramming & Staged Code Generation

*Sources: [Lasp/Action.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Action.lean), [Lasp/Codegen.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Codegen.lean), [Lasp/Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Runtime.lean), [cbits/lasp_simd.c](https://github.com/tmoux/lasp/blob/main/cbits/lasp_simd.c)*

Everything up to [Chapter 5](./fusion.md)—HOAS lowering, lexer canonicalization, algebraic typechecking, DGNF normalization, and lexer–parser fusion—produces a `FusedGrammar`. We *could* interpret that `FusedGrammar` at runtime with `interpFused`. Why don't we stop there?

Because interpreting a `FusedGrammar` at runtime walks `Regex` ASTs with `deriv` on every input byte, dispatches through `HList` indices, and allocates closures for `NTSeq` steps. **Staged compilation** evaluates all of that *once at compile time*, turning the `FusedGrammar` into flat, unboxed, mutually recursive Lean 4 functions with specialized byte loops—100×–1,000× faster than interpretation and up to 24× faster than `Std.Internal.Parsec.ByteArray`.

---

## 1. Staging Across Languages: MetaOCaml vs. Haskell vs. Lean 4

How does Lean 4's metaprogramming compare to the staging systems used by *flap* (MetaOCaml) and *hasp* (Template Haskell)?

| Aspect | MetaOCaml (*flap*) | Haskell TH (*hasp*) | Lean 4 (`lasp`) |
|---|---|---|---|
| Staging mechanism | Typed multi-stage quotation `.< e >.` / `.~e` | Typed Template Haskell `[\|\| e \|\|]` / `$$e` | Term elaborators (`act%`, `const%`) + Command elaborator (`compile_parser`) |
| Static guarantees on generator | Generator itself is typed (`'a code`) | Generator produces `Code Q a` | Generated Lean code is re-parsed and **re-typechecked by Lean's kernel** |
| Compile-time evaluation | Stage 0 runs natively | GHC runs TH splices in bytecode/interpreter | `evalExpr` executes compiled `buildPlan` during command elaboration |
| Dependent-type invariants | External to staging | GADTs + `unsafeCoerce` in tables | Zero `unsafeCoerce` in IR; intrinsic `AnnChecked` & `hNonNull` proofs |

Lean 4 does not have a built-in MetaOCaml-style typed multi-stage quotation calculus, **but** Lean 4's extensible elaborator (`TermElabM` / `CommandElabM`) lets `lasp` typecheck user actions at definition time, run the entire verified compiler frontend at compile time via `evalExpr`, emit specialized Lean 4 declarations, and feed them directly back into Lean's own parser and kernel typechecker.

---

## 2. Stage 0 & Stage 1 Architecture

```mermaid
flowchart TD
    subgraph S0["Stage 0 · Grammar Definition Site (TermElabM)"]
        U["<b>User Action</b><br/>act% (fun p => ...) or const% v"]:::surface
        SA["<b>Dual-Mode SAct α β</b><br/>fn + qualified ActExpr + usesArg"]:::stage
        U -->|"elabTerm + pp.fullNames"| SA
    end

    subgraph S1["Stage 1 · compile_parser (CommandElabM)"]
        BP["<b>Verified Frontend</b><br/>canonicalize → typecheck → normalize → fuse"]:::stage
        CP["<b>CompiledPlan : Type 0</b><br/>erased across Type 1 → Type 0"]:::accent
        DFA["<b>DFA & Scanner Synthesis</b><br/>Brzozowski DFAs + ByteSetPred + SIMD loops"]:::accent
        SRC["<b>Generated Lean 4 Source</b><br/>mutual block + coldError + entry"]:::stage
        KERN["<b>Lean 4 Kernel Re-Typecheck</b><br/>Parser.parseCommand + elabCommand"]:::warn
        BIN["<b>Native Zero-Copy Parser</b><br/>LCNF → C → -O3"]:::ok

        BP -->|erasePlan| CP
        CP -->|evalExpr| DFA
        DFA -->|generateParserSource| SRC
        SRC -->|re-elaborate| KERN
        KERN -->|compile| BIN
    end

    SA --> BP

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef stage   fill:#eef2ff,stroke:#6366f1,color:#1e1b4b
    classDef accent  fill:#f0fdfa,stroke:#14b8a6,color:#134e4a
    classDef warn    fill:#fffbeb,stroke:#f59e0b,color:#78350f
    classDef ok      fill:#ecfdf5,stroke:#10b981,color:#064e3b
```

---

## 3. Stage 0: Capturing Semantic Actions (`act%` and `const%`)

When a user writes a semantic action inside a grammar, e.g.:

```lean
tok ArithTok.plus $>> const% (fun (a b : Int) => a + b)
```

or

```lean
act% (fun (p : Int × Int) => p.1 + p.2)
```

the term elaborators `act%` and `const%` in [Lasp/Action.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Action.lean) run at the **grammar definition site** in `TermElabM`:

1. **Immediate typechecking**: `elabTerm t fnExpected?` typechecks the user's Lean expression against the expected `SAct α β` domain and codomain right where the user wrote it, giving ordinary Lean IDE error messages and type inference.
2. **Cross-module hygiene**: `exprToFullyQualifiedSrc` pretty-prints the elaborated `Lean.Expr` with `pp.fullNames := true` and `pp.funBinderTypes := true`. Even if `compile_parser` runs in a downstream module that does not `open` the user's namespaces, every identifier in the captured `ActExpr` is fully qualified.
3. **Automatic liveness detection**: For a lambda `Expr.lam _ _ body _`, `act%` checks `body.hasLooseBVar 0` to see whether the function inspects its parameter. If not (or for `const%`), `usesArg` is set to `false`, triggering dead-payload elimination automatically.
4. **Dual storage**: Both the elaborated function `fn : α → β` and the `ActExpr` AST are stored in `SAct α β`, so the *exact same* grammar works with both `compile_parser` and the unstaged `interpFused` oracle.

---

## 4. Stage 1: The `compile_parser` Command Elaborator

When Lean elaborates:

```lean
compile_parser parseArith (arithLexer, arithGrammar)
```

(or `compile_prefix_parser parseHead (httpLexer, httpHeadGrammar)` for prefix/streaming parsing), `elabCompileParser` in [Lasp/Codegen.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Codegen.lean) runs four steps inside `CommandElabM`:

### Step A: Crossing the Universe Boundary (`FusedGrammar : Type 1` to `CompiledPlan : Type 0`)

Lean's `evalExpr` evaluates expressions of type `α : Type 0`—it cannot directly return a `FusedGrammar : Type 1` (which lives in `Type 1` because `ntSig : List Type` holds `Type`s).

`lasp` crosses this boundary cleanly with `Lasp.Codegen.buildPlan`:
1. Inside `buildPlan`, Lean executes the verified frontend: `Lexer.canonicalize`, `Typecheck.typecheck`, total `DGNFNorm.normalize`, and `Fusion.fuse`.
2. If lexer canonicalization or grammar typechecking fails, `buildPlan` returns `.error errMsg`, and `compile_parser` aborts compilation with a clear Lean error (`throwError`).
3. Otherwise, `erasePlan` erases the `Type 1` `FusedGrammar` into a pure `Type 0` value `CompiledPlan` containing `Array PlanNT`, `Array PlanLoop`, `Regex`es, `ActExpr`s, `usesPayload` flags, and `errorTable`.
4. `evalExpr (Except String CompiledPlan) ... planCall` evaluates `buildPlan` at compile time and hands `CompiledPlan` directly to the code generator.

### Step B: Memoized Brzozowski DFA Construction

For every `PlanNT`, every `PlanLoop`, and the shared `skipRegex`, `buildMultiDFA` builds a DFA directly from `[prod_0.regex, ..., prod_{k-1}.regex, skip, reject]`:
- States are canonicalized tuples of `Regex`es deduplicated in `Std.HashMap`.
- Transitions are computed over `Regex.charClassesMany` ([Chapter 2](./regex-and-lexing.md)).
- Dead states are omitted; each transition predicate is synthesized via `ByteSet.synthesizePred`.

### Step C: Specialized Native Lean 4 Code Emission

`generateParserSource` emits a namespace `_lasp_gen_<fnName>` containing a `mutual ... end` block of mutually recursive `partial def`s (`skipWs`, `nt_0 ... nt_k`, `loop_0 ... loop_m`, and DFA state helpers), followed by `@[noinline] coldError` and the public entry point `def <fnName>`.

### Step D: Kernel Re-Typechecking via `parseCommand` + `elabCommand`

Rather than trusting generated code strings blindly, `elabCompileParser` feeds the generated Lean source back through Lean's own `Parser.parseCommand` and `elabCommand` loop (guarded by strict byte-offset progress `ps'.pos > ps.pos`, with zero arbitrary fuel).

> **Why this matters**: Every generated function, every `USize` bounds proof (`getByte bs len hlen pos h`), every semantic action application, and every return type is **independently typechecked by Lean 4's elaborator and kernel** before Lean compiles it through LCNF to C (`-O3`).

---

## 5. Key Codegen Optimizations

Six targeted optimizations in [Lasp/Codegen.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Codegen.lean), [Lasp/Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Runtime.lean), and [cbits/lasp_simd.c](https://github.com/tmoux/lasp/blob/main/cbits/lasp_simd.c) deliver up to **2.5 GB/s** throughput:

1. **Unboxed `USize` return convention for `Unit`-returning NTs**:
   General nonterminals return `ParseRes α` (`| ok (pos : USize) (val : α) | err`). For any NT whose inferred type is `Unit`, `Codegen` specializes its return type directly to an **unboxed `USize`** (returning `len + 1` as an error sentinel), eliminating `ParseRes.ok` heap allocation on every call.
2. **Accumulator-free shared `skipWs` fast-path**:
   Instead of duplicating whitespace transitions inside every NT's DFA, every NT invokes one shared `skipWs` loop at entry (which compiles to a bulk scanner for single-class whitespace like `[ \t\r\n]+`).
3. **DFA self-loop bulk scanners & SIMD acceleration**:
   When a DFA state has a self-loop on a `ByteSet s` (digits `[0-9]+`, string interiors `[^"\\]+`, HTTP headers):
   - 1-byte / 2-byte complements compile to `scanUntil1` / `scanUntil2` (backed by C `memchr` / AVX2/NEON in [cbits/lasp_simd.c](https://github.com/tmoux/lasp/blob/main/cbits/lasp_simd.c)).
   - Single ranges compile to `scanWhileRange`.
   - Narrow multi-range sets compile to `scanWhileBitmask64`.
   - Wide ASCII sets compile to `scanWhileAsciiNibble` using a statically allocated 16-byte `vpshufb` nibble LUT (`mkAsciiNibbleLut`).
   - Digit loops attached to `.int` payloads fuse scanning and base-10 accumulation into `scanParseUIntInline` with zero slice allocation.
4. **Multi-byte literal collapsing (`collapsedStates`)**:
   Long fixed keywords (like HTTP methods `VERSION-CONTROL` or JSON `false`/`null`) collapse linear DFA chains into flat byte comparisons without emitting intermediate state functions.
5. **Zero-cost cold-path error diagnostics**:
   The hot path tracks *only* `pos : USize`. Only on failure does it jump to `@[noinline] coldError`, which runs `interpFused` to construct a structured `ParseError` with UTF-8 line/column coordinates, caret highlight, and expected tokens.
6. **Prefix parsing (`compile_prefix_parser`)**:
   For protocols like HTTP/1.1 (where a body follows the headers) or NDJSON streams, `compile_prefix_parser` emits `(bs : ByteArray) (startPos : USize := 0) → Except ParseError (α × USize)`, returning the value and ending byte offset without requiring EOF.

---

## 6. Inspecting Generated Code

Enable the built-in trace class right before `compile_parser` to inspect the exact Lean 4 code generated for any grammar:

```lean
set_option trace.lasp.codegen true in
compile_parser parseArith (arithLexer, arithGrammar)
```
