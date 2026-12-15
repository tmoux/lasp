# Introduction & Architecture Overview

Parser libraries usually force an uncomfortable trade-off:

- **Parser combinators** (like Parsec or Lean's `Std.Internal.Parsec`) are composable, higher-order, and easy to embed directly in a host language—but they pay for that ergonomics with closure allocations, runtime backtracking, and silent ambiguity or left-recursion bugs that only surface on adversarial inputs.
- **Parser generators** (like Yacc/Bison or Menhir) and **hand-written scanners** run in linear time with zero backtracking—but they live outside the host language, require a separate lexer pass that allocates an intermediate token stream, and rely on global table construction that breaks modularity.

**`lasp`** (*Lean Algebraic Staged Parser*) resolves this tension by bringing together two ideas from the programming-languages literature—the **typed algebraic grammar system** of Krishnaswami & Yallop (*asp*, PLDI 2019) and the **deterministic lexer–parser fusion compiler** of Yallop, Xie, & Krishnaswami (*flap*, PLDI 2023)—and pushing them further inside Lean 4's dependent type theory and metaprogramming system.

In `lasp`, you write declarative grammars and lexers using ordinary Lean combinators. At **compile time**, `lasp`:
1. Statically verifies that your grammar is unambiguous, guarded (free of left recursion), and parseable with **single-token lookahead and zero backtracking**—rejecting ambiguous or left-recursive grammars with a compile-time error.
2. Normalizes the grammar into **Deterministic Greibach Normal Form (DGNF)**, where every production begins with a distinct terminal token.
3. **Fuses** the lexer directly into the DGNF grammar, erasing intermediate token constructors and token streams completely.
4. Uses **Lean 4 metaprogramming** to emit a specialized, zero-copy `USize`-indexed native parser whose byte loops compile via Lean's LCNF to C (`-O3`).
5. Backs the entire compiler frontend with **machine-checked Lean 4 proofs** (zero `sorry`s, standard axioms only), including end-to-end semantic preservation from raw bytes all the way back to the user's surface grammar.

---

## Who This Book Is For

This book assumes you are comfortable with typed functional programming (algebraic data types, GADTs or dependent types, combinator libraries like Parsec) and basic programming-language proof techniques (structural induction, typing judgments, de Bruijn indices). It does **not** assume prior familiarity with *asp*, *flap*, Brzozowski derivatives, Greibach normal form, Kleene fixed-point theorems, or Lean 4 metaprogramming—every one of those concepts is developed from first principles with concrete worked examples.

---

## The Five-Stage Compilation Pipeline

Every parser compiled with `compile_parser` passes through five stages:

```mermaid
flowchart TD
    H["<b>Surface HOAS Grammar</b><br/>Hoas combinators"]:::surface
    G["<b>Typed de Bruijn AST</b><br/>Grammar"]:::stage
    CG["<b>CheckedGrammar</b><br/>AnnGrammar + AnnChecked"]:::stage
    D["<b>Closed DGNF</b><br/>placeholder-free"]:::stage

    L["<b>Priority-Ordered Lexer</b><br/>Lexer rules"]:::surface
    CL["<b>CanonicalLexer</b><br/>disjoint + hNonNull"]:::stage

    F["<b>FusedGrammar</b><br/>token-free byte IR"]:::accent
    P["<b>Native Lean 4 Parser</b><br/>DFAs · unboxed USize · kernel-checked"]:::ok

    H -->|toGrammar| G
    G -->|Typecheck.typecheck| CG
    CG -->|DGNFNorm.normalize| D
    L -->|Lexer.canonicalize| CL
    D -->|Fusion.fuse| F
    CL -->|inline regexes| F
    F -->|compile_parser| P

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef stage   fill:#eef2ff,stroke:#6366f1,color:#1e1b4b
    classDef accent  fill:#f0fdfa,stroke:#14b8a6,color:#134e4a
    classDef ok      fill:#ecfdf5,stroke:#10b981,color:#064e3b
```

### A Running Example

Throughout this book, we will return to a small arithmetic expression grammar to trace each transformation concretely. On the surface, a user writes:

```lean
open Lasp Lasp.Hoas Lasp.Lexer

inductive ArithTok where
  | num | plus | minus | star | lp | rp
  deriving DecidableEq, Repr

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
      (tok ArithTok.plus  $>> const% (fun (a b : Int) => a + b))
        <|> (tok ArithTok.minus $>> const% (fun (a b : Int) => a - b))
    chainl1 term addOp

compile_parser parseArith (arithLexer, arithGrammar)
```

Tracing what happens to `arithGrammar` at compile time previews the entire book:

1. **HOAS lowering** ([Chapter 1](./hoas-and-syntax.md)): `fix fun expr => ...` becomes a closed de Bruijn `Grammar` node `.fixRec` containing `.foldL1` (from `chainl1`), `.alt`, `.seq`, `.tok`, and `.var .here`.
2. **Lexer canonicalization** ([Chapter 2](./regex-and-lexing.md)): each rule's regex is checked non-nullable and intersected with the complement of all higher-priority rules, producing a `CanonicalLexer` whose rules are provably pairwise disjoint and consume at least one byte.
3. **Algebraic typechecking** ([Chapter 3](./type-system.md)): `Typecheck.typecheck` infers the exact 4-tuple type `(nullable, first, flast, guarded)` for every subexpression. For `expr`, well-founded Kleene fixed-point iteration converges in two steps to:
   - `nullable = false`
   - `first = {num, lp}`
   - `flast = {plus, minus, star}`
   - `guarded = true` (because the recursive call `expr` occurs strictly after `lp`)
   Notice that `term`'s `flast = {star}` is disjoint from `{plus, minus}` (`first` of `addOp`), and `expr`'s `flast = {plus, minus, star}` is disjoint from `{rp}`, so every sequence and loop is **separable** and every alternation is **apart**.
4. **DGNF normalization** ([Chapter 4](./dgnf-normalization.md)): `DGNFNorm.normalize` turns the nested `fixRec` and `foldL1` combinators into a flat table of nonterminals and $O(1)$-stack tail loops where every alternative starts with a distinct terminal (`num` or `lp` for `expr`; `star` for the `term` loop; `plus` or `minus` for the `expr` loop). No placeholder variables remain.
5. **Fusion & code generation** ([Chapters 5](./fusion.md) & [6](./metaprogramming-codegen.md)): `Fusion.fuse` inlines the regex for `num` (`[0-9]+`), `(`, `)`, `+`, `-`, `*`, and whitespace directly into each nonterminal and loop, erasing `ArithTok` completely. `compile_parser` compiles each nonterminal's dispatch table into a minimal Brzozowski-derivative DFA with inline integer parsing and emits a mutual block of specialized Lean 4 functions that Lean's kernel typechecks and compiles to native code.

---

## What Makes `lasp` Distinctive

Even if you have seen staged parsers in OCaml or Haskell, four design choices in `lasp` are genuinely distinctive to Lean 4's dependent type theory:

> **1. Zero `unsafeCoerce` across the entire compiler IR.**
> In Haskell or OCaml, storing heterogeneous nonterminal definitions (where one nonterminal returns `Int` and another returns `List Json`) in a flat table requires existential wrappers or unsafe casts. In `lasp`, every intermediate representation (`Grammar`, `AnnGrammar`, `DGNF`, `FusedGrammar`) indexes its nonterminal and loop tables by type-level signature lists `ntSig : List Type` and `loopSig : List Type` via `HList` and de Bruijn indices `Idx ntSig α`. Referencing an out-of-bounds or ill-typed nonterminal is a Lean type error.

> **2. Zero-fuel Kleene fixed-point typechecking with intrinsic derivations.**
> `Typecheck.typecheck` neither guesses a fuel limit nor discards its justification. It proves termination by well-founded induction on a finite token-universe lattice rank and returns a `CheckedGrammar` bundling the annotated AST with a kernel-checked `AnnChecked` derivation.

> **3. Total DGNF normalization backed by formal Theorem 3.7.**
> Because `norm_no_leftover_vars` and `normalize_validate_nil` formally prove that normalizing any `CheckedGrammar` leaves zero unresolved placeholders and zero DGNF violations, `DGNFNorm.normalize` is a **total function** (`CheckedGrammar → DGNF`, no `Except`) and the closed `DGNF` IR omits placeholder productions at the type level.

> **4. End-to-end semantic preservation with zero `sorry`s.**
> Theorem `compile_pipeline_sound` ([Lasp/Proofs/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF.lean)) composes normalization soundness (`normalize_sound`) and fusion soundness (`fuse_sound`) into a single biconditional relating raw byte strings $b$ directly to the user's surface grammar $g$:
>
> ```lean
> MatchesFusedWithTrail (Fusion.fuse lex (DGNFNorm.normalize cg)) bs ↔
> ∃ ts : List Tok, LexMatches lex bs ts ∧ MatchesG .nil cg.raw ts
> ```

---

## Roadmap

- **[Part I](./hoas-and-syntax.md)** covers the surface language: Kripke HOAS, de Bruijn grammars, dual-mode semantic actions, extended regular expressions, Brzozowski derivatives, `ByteSet` synthesis, and canonical lexing.
- **[Part II](./type-system.md)** develops the algebraic type system (`asp`), well-founded fixed-point type inference, and DGNF normalization.
- **[Part III](./fusion.md)** explains lexer–parser fusion, prefix-conflict analysis, and Lean 4 staged metaprogramming & codegen optimizations.
- **[Part IV](./proof-overview.md)** walks through the formal verification architecture and proof strategies behind every major theorem in [`Lasp/Proofs/`](https://github.com/tmoux/lasp/tree/main/Lasp/Proofs).
- **[Glossary & Theorem Reference](./glossary.md)** provides a quick index of core terms, IR types, and machine-checked theorems.
