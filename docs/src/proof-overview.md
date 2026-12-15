# Verification Map & Proof Architecture

*Sources: [`Lasp/Proofs/`](https://github.com/tmoux/lasp/tree/main/Lasp/Proofs)*

One of `lasp`'s main advantages over non-dependently-typed implementations is that the foundational theorems of *asp* (PLDI 2019) and *flap* (PLDI 2023)—and the compiler invariants they rely on—are **machine-checked directly against the executable Lean 4 compiler**, with zero `sorry`s.

This chapter maps out the entire formal verification suite under [`Lasp/Proofs/`](https://github.com/tmoux/lasp/tree/main/Lasp/Proofs), clarifies the exact boundary of the Trusted Computing Base (TCB), and highlights the proof-engineering patterns that keep ~8,400 lines of Lean 4 proofs modular, fast to elaborate, and maintainable.

---

## 1. The Theorem Dependency Graph

Every theorem in `lasp` builds bottom-up toward the end-to-end compilation theorem `compile_pipeline_sound`:

```mermaid
flowchart TD
    BS["<b>Proofs.ByteSet</b><br/>synthesizePred + nibble LUT"]:::surface
    RX["<b>Proofs.Regex</b><br/>deriv_correct + charClasses"]:::stage
    LX["<b>Proofs.Lexer</b><br/>disjoint + nonEmpty"]:::stage
    FU["<b>Proofs.Fusion</b><br/>fuse_sound"]:::accent

    TP["<b>Proofs.Types</b><br/>TpLe / TpLe4 + tpLe_tConcat"]:::surface
    TC["<b>Typecheck (intrinsic)</b><br/>zero-fuel LFP + AnnChecked"]:::stage
    GR["<b>Proofs.Grammar</b><br/>MatchesG + hasType_sound"]:::stage
    DGM["<b>Proofs.DGNF.*</b><br/>OpenSem · Elim · RecFix · Validate"]:::accent
    DG["<b>Proofs.DGNF</b><br/>normalize_sound + Thm 3.7"]:::accent

    E2E["<b>compile_pipeline_sound</b><br/>MatchesFusedWithTrail ↔ ∃ ts, LexMatches ∧ MatchesG"]:::ok

    BS --> RX --> LX --> FU --> E2E
    TP --> TC --> GR --> DGM --> DG --> E2E

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef stage   fill:#eef2ff,stroke:#6366f1,color:#1e1b4b
    classDef accent  fill:#f0fdfa,stroke:#14b8a6,color:#134e4a
    classDef ok      fill:#ecfdf5,stroke:#10b981,color:#064e3b
```

*(Alongside the main pipeline, [Proofs/Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Runtime.lean) independently verifies bounds safety and stop invariants for the `USize` bulk scanners used by codegen.)*

---

## 2. Two Complementary Layers of Verification

`lasp` splits its static guarantees across two layers:

### Layer 1: Intrinsic Guarantees (Enforced by Lean's Types in the Compiler IR)
These properties cannot even be violated without causing a Lean type error:
- **Well-scoped, well-typed grammar and nonterminal references**: `Idx ctx α`, `Idx ntSig α`, and `HList` eliminate out-of-bounds references and `unsafeCoerce`.
- **Sound typing derivations**: `Typecheck.typecheck` returns `CheckedGrammar` carrying `hAnn : AnnChecked .nil raw ann`.
- **Non-nullable lexer rules & fused productions**: `CanonRule`, `CanonicalLexer`, `FusedProd`, `FusedNT`, and `FusedGrammar` all carry `hNonNull : regex.nullable = false`.
- **Placeholder-free closed DGNF**: `ClosedNTDef` and `ClosedLoopDef` omit `VarProd` structurally; `DGNFNorm.normalize` is total.
- **Zero-fuel termination**: `runFixLoop` (typechecker), `DGNF.interp` (DGNF interpreter), and `interpFused` (fused interpreter) are all verified terminating by Lean's well-founded recursion checker.

### Layer 2: Extrinsic Theorems (Proved in `Lasp/Proofs/`)
These properties relate the executable compiler passes to clean mathematical denotational semantics (`Regex.Matches`, `MatchesG`, `MatchesDGNF`, `LexMatches`, `MatchesFusedWithTrail`), proved in separate proof modules so runtime code stays lean.

### Axiom Audit & Trusted Computing Base (TCB)

Running `#print axioms` on every core compiler theorem confirms:
- `Lasp.Typecheck.typecheck`, `Lasp.norm_no_leftover_vars`, `Lasp.normalize_validate_nil`, `Lasp.normalize_sound`, `Lasp.fuse_sound`, `Lasp.compile_pipeline_sound`, and `Lasp.Runtime.scanUntil1_stop` depend **strictly** on Lean's three standard axioms: `[propext, Classical.choice, Quot.sound]`.
- `Lasp.ByteSet.synthesizePred_sound` and `buildAsciiNibbleLut_sound` additionally use Lean 4's built-in `bv_decide` SAT-certificate axioms for 256-bit bitvector arithmetic.

What remains in the **Trusted Computing Base** (outside the formal theorems)?
1. **Lean 4's kernel, compiler, and C runtime** (and `bv_decide`'s LRAT checker for `ByteSet`).
2. **Semantics of `Lasp.Codegen` string emission and `cbits/lasp_simd.c`**: Formal semantic preservation stops at `FusedGrammar` (`compile_pipeline_sound`). It does not yet formally prove that the emitted Lean source in `Lasp.Codegen` or the C SIMD loops in `cbits/lasp_simd.c` have identical behavior to `interpFused`.
   - **Mitigations**: Every generated parser is re-parsed and **re-typechecked by Lean's kernel** (preventing type or bounds unsoundness), and `lasp-test` differentially verifies every compiled parser against both the unstaged `interpFused` oracle and `Std.Internal.Parsec` across all 10 benchmark grammars plus 6 Lean 4 stdlib drop-ins.
3. **Language recognition vs. semantic values**: `normalize_sound`, `fuse_sound`, and `compile_pipeline_sound` prove exact **language recognition equivalence** (`↔` on accepted token/byte lists), while `Action arr` enforces semantic action type safety intrinsically.

---

## 3. Proof-Engineering Patterns Worth Highlighting

Scaling formal proofs over a dependently typed normalizing compiler in Lean 4 surfaces real elaboration and maintainability challenges. Four patterns used across `Lasp/Proofs/` turned multi-thousand-line fragile proofs into clean, fast-building modules:

1. **Unified `SigMap`** ([Lasp/Ctx.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Ctx.lean)):
   Instead of four separate structures (`Oracle`, `NTPred`, `NTTypeMap`, `LoopTypeMap`) with duplicate `ext`/`weaken`/`pullback` lemmas, all four are thin `abbrev` aliases over one generic `SigMap sig V`.
2. **One induction principle per fixed point or loop**:
   - `matchesOpen_ind` ([OpenSem.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/OpenSem.lean)): Park fixed-point induction over open states—a single 15-line proof over derivation depth `n` that eliminates mutual recursion from every downstream simulation proof.
   - `runFixLoop_ind` ([Typecheck.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Typecheck.lean)): Single well-founded induction principle shared by boundedness, fixed-point, and Knaster–Tarski lemmas.
   - `scan_ge_of_step` / `scan_le_of_step` / `scan_stop_of_step` ([Runtime.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Runtime.lean)): Three generic `USize` scanner lemmas turning every concrete bulk-scanner proof into 1–3 lines.
3. **Composable state-extension combinators (`StateExt` / `TypedStateExt`)**:
   Every case of `DGNFNorm.norm` extends an `OpenState` monotonically via subcalls, `freshLoop`, and a trailing `freshNT`. Factoring the shared extension invariants into `StateExt` ([NormPost.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormPost.lean)) and `TypedStateExt` ([Validate.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Validate.lean)) with `refl`, `comp`, `freshLoop`, and `mkFreshNTPost` eliminated over 900 lines of repetitive field assembly across `NormCases.lean` and `Validate.lean`.
4. **Abstracting `NormStep` arguments to avoid `whnf` blowup**:
   When proving a theorem directly by recursion on `DGNFNorm.norm st env a`, Lean's unifier tends to unfold huge nested `DGNFNorm.norm` applications inside `NormStep` projections during `whnf`, causing elaboration timeouts. In [NormCases.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormCases.lean) and [NormFixRec.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormFixRec.lean), each constructor's proof is factored into a standalone lemma taking its recursive `s1 : NormStep ...`, `s2 : NormStep ...` as **opaque abstract parameters**! Each lemma elaborates independently in under a second, and [Proofs/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF.lean) simply dispatches to them.
