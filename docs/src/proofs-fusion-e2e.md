# Proving Lexer–Parser Fusion & End-to-End Correctness

*Sources: [Lasp/Proofs/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Fusion.lean), [Lasp/Proofs/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF.lean)*

In [Chapter 9](./proofs-dgnf-soundness.md), we proved that `DGNFNorm.normalize` preserves the exact **token language** of any `CheckedGrammar`. The final link in `lasp`'s verification chain is [Lasp/Proofs/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Fusion.lean), which connects **token streams** to **raw byte streams** across `Fusion.fuse` and composes everything into `compile_pipeline_sound`.

---

## 1. Three Denotational Semantics to Relate

To state what it means for lexer–parser fusion to be correct, we define three inductive language predicates in [Lasp/Proofs/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Fusion.lean):

1. **Closed DGNF token semantics (`MatchesDGNF g ts`)**:
   Defined by mutual induction (`MatchesDGNF_NT`, `MatchesDGNF_Loop`, `MatchesDGNF_Seq`) directly over the closed `DGNF` tables `g.nts` and `g.loops`:
   - `MatchesDGNF_NT g nid []` when `g.nts[nid].eps = some e`;
   - `MatchesDGNF_NT g nid (tp.tok :: w)` when `tp ∈ g.nts[nid].terms` and `MatchesDGNF_Seq g tp.seq w`;
   - `MatchesDGNF_Loop g lid w` matches zero or more iterations of `g.loops[lid].terms`.

2. **Canonical lexer tokenization (`LexMatches lex bs ts`)**:
   Captures when a byte list `bs : List UInt8` tokenizes under a `CanonicalLexer` into a token list `ts : List Tok` with arbitrary `lex.skipRegex*` chunks (`MatchesSkips`) interleaved before every token and at the end of the stream:
   ```lean
   inductive LexMatches (lex : CanonicalLexer arr S Tok Payload) : List UInt8 → List Tok → Prop where
     | nil {sk} :
         MatchesSkips lex.skipRegex sk →
         LexMatches lex sk []
     | cons {sk tokBytes rest t ts} :
         MatchesSkips lex.skipRegex sk →
         LexMatchesTok lex t tokBytes →
         LexMatches lex rest ts →
         LexMatches lex (sk ++ tokBytes ++ rest) (t :: ts)
   ```
   Here `LexMatchesTok lex t b` says there exists a canonical rule `cr ∈ lex.tokenRules` emitting token `t` with `cr.regex.Matches b`. `LexMatches` satisfies clean structural laws: `LexMatches.prependSkips`, `LexMatches.append`, and `LexMatches.split_append`.

3. **Fused byte-level semantics (`MatchesFused` & `MatchesFusedWithTrail`)**:
   Defined by mutual induction (`MatchesFused_NT`, `MatchesFused_Loop`, `MatchesFused_Seq`) directly over the token-free `FusedGrammar`:
   - A fused nonterminal may consume leading `skip` chunks (`MatchesFused_NT.skip`), take its `eps` branch on `[]`, or match a `FusedProd` regex `fp.regex.Matches b` followed by `MatchesFused_Seq fg fp.seq rest`.
   - Top-level `MatchesFusedWithTrail fg bs` allows trailing whitespace `MatchesSkips fg.skipRegex trail` after `MatchesFused fg main` (`bs = main ++ trail`), mirroring `parse` calling `skipWs` before checking EOF.

---

## 2. Proving `fuse_sound` Bidirectionally

The core fusion theorem in [Lasp/Proofs/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Fusion.lean) states:

```lean
theorem fuse_sound [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (g : DGNF arr Tok Payload α)
    (bs : List UInt8) :
    MatchesFusedWithTrail (Fusion.fuse lex g) bs ↔
    ∃ ts : List Tok, LexMatches lex bs ts ∧ MatchesDGNF g ts
```

### Why Trailing Skips Require Care

Consider the input `"  42   +  7  "`.
- In `LexMatches`, `"  42   "` can tokenize to `[num]` with `"   "` absorbed as a trailing skip in `LexMatches.nil`, and `"+  7  "` tokenizes to `[plus, num]` with `"  "` absorbed at the end.
- In `MatchesFused_NT`, however, a fused nonterminal absorbs skips **only before** its leading token (via `.skip`), *never* after its last token—leaving `"  "` at EOF for the top-level `MatchesFusedWithTrail`.

So how do we prove the completeness direction (`LexMatches ∧ MatchesDGNF → MatchesFusedWithTrail`) inductively across sequential compositions `.cons n1 rest`?

```mermaid
flowchart TD
    B["<b>1. Split Tokenized Input</b><br/>bs = b1 ++ b2 (for t1 ++ t2)"]:::surface
    S1["<b>2. IH on Leading NT n1</b><br/>b1 = main1 ++ trail1 (trailing skips isolated)"]:::stage
    SH["<b>3. Shift Trailing Skips Forward</b><br/>prependSkips ⇒ LexMatches (trail1 ++ b2) t2"]:::warn
    S2["<b>4. IH on Continuation rest</b><br/>trail1 ++ b2 = main2 ++ trail2"]:::stage
    RES["<b>5. Reassemble Fused Derivation</b><br/>bs = (main1 ++ main2) ++ trail2"]:::ok

    B --> S1 --> SH --> S2 --> RES

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef stage   fill:#eef2ff,stroke:#6366f1,color:#1e1b4b
    classDef warn    fill:#fffbeb,stroke:#f59e0b,color:#78350f
    classDef ok      fill:#ecfdf5,stroke:#10b981,color:#064e3b
```

By strengthening the inductive hypothesis for every `MatchesDGNF_NT`, `MatchesDGNF_Loop`, and `MatchesDGNF_Seq` to split any tokenized byte slice `b` into `(main, trail)` with `b = main ++ trail`, `MatchesFused ... main`, and `MatchesSkips lex.skipRegex trail`:
- At `.cons hN hRest`: `LexMatches.split_append` splits `bs = b1 ++ b2`; the IH on `hN` splits `b1 = main1 ++ trail1`; `LexMatches.prependSkips` shifts `trail1` onto the front of `b2`; and the IH on `hRest` absorbs `trail1` as leading skips inside `rest`, leaving only `trail2` at the very end!

### Key Structural Bridge Lemmas

Both directions rely on two lemmas connecting `Fusion.fuse` to the underlying `DGNF` tables:
- **Lookup preservation (`lookup_fuseNTs`, `lookup_fuseLoops`)**: Looking up `nid` in `(Fusion.fuse lex g).nts` yields the exact `FusedNT` built from `HList.lookup nid g.nts`.
- **Production bijection (`matchCanonRule_iff`)**: A `FusedProd fp` appears in `fuseTerms lex.tokenRules terms` **if and only if** it came from some `tp ∈ terms` and some `cr ∈ lex.tokenRules` with `ruleToken cr.action = some tp.tok` and `fp.regex = cr.regex` (and `fp.seq` matches `tp.seq` across the dependent payload equality cast `hEq ▸ h ▸ tp.seq`).

The forward (soundness) direction (`MatchesFused → ∃ ts, LexMatches ∧ MatchesDGNF`) then follows directly by mutual structural induction on `(MatchesFused_NT, MatchesFused_Loop, MatchesFused_Seq)`, using `LexMatches.prependSkips` on `.skip`, `LexMatches.cons` on `.prod`, and `LexMatches.append` on `.cons` and `.loop`.

---

## 3. The End-to-End Crown Jewel: `compile_pipeline_sound`

Composing `fuse_sound` ([Lasp/Proofs/Fusion.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Fusion.lean)) with `normalize_sound` ([Lasp/Proofs/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF.lean)) takes just 6 lines:

```lean
theorem compile_pipeline_sound [DecidableEq Tok] [TokenName Tok] [Action arr]
    {S α : Type}
    (lex : CanonicalLexer arr S Tok Payload)
    (cg : CheckedGrammar arr Tok Payload α)
    (bs : List UInt8) :
    MatchesFusedWithTrail (Fusion.fuse lex (DGNFNorm.normalize cg)) bs ↔
    ∃ ts : List Tok, LexMatches lex bs ts ∧ MatchesG .nil cg.raw ts := by
  rw [fuse_sound lex (DGNFNorm.normalize cg) bs]
  constructor
  · rintro ⟨ts, hLex, hDGNF⟩
    exact ⟨ts, hLex, (normalize_sound cg ts).mp hDGNF⟩
  · rintro ⟨ts, hLex, hG⟩
    exact ⟨ts, hLex, (normalize_sound cg ts).mpr hG⟩
```

### Reading the End-to-End Guarantee

For **any** canonicalized lexer `lex` (whose rules are provably pairwise disjoint and non-nullable) and **any** closed grammar `cg` accepted by `Typecheck.typecheck` (including arbitrary nesting of `alt`, `seq`, `letIn`, `foldL`, `foldL1`, and mutually recursive `fixRec`):

- **Left-hand side**: raw byte list `bs` is accepted by the **token-free fused grammar** produced by the total pipeline `Fusion.fuse lex (DGNFNorm.normalize cg)`.
- **Right-hand side**: there exists a token stream `ts` such that `lex` tokenizes `bs` into `ts` (`LexMatches`) **and** `ts` belongs to the Kleene least fixed-point language of the user's **original surface grammar** `cg.raw` (`MatchesG .nil cg.raw ts`).

Taken together with `canonicalize_pairwise_disjoint`, `hasType_alt_unambiguous`, `norm_no_leftover_vars`, and `normalize_validate_nil` (*flap* Theorem 3.7), `compile_pipeline_sound` gives a complete, machine-checked correctness guarantee for the entire `lasp` compiler frontend from raw bytes to context-free grammars.
