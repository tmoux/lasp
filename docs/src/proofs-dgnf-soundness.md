# Proving DGNF Normalization Soundness & Determinism

*Sources: [OpenSem.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/OpenSem.lean), [Elim.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Elim.lean), [RecFix.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/RecFix.lean), [NormPost.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormPost.lean), [NormCases.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormCases.lean), [NormFixRec.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormFixRec.lean), [Validate.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Validate.lean), [Proofs/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF.lean)*

Proving that `DGNFNorm.normalize` is correct is the deepest verification effort in `lasp`. For every closed, typechecked grammar `cg : CheckedGrammar`, we want to prove **three** properties simultaneously:

1. **No leftover placeholders** (*flap* Lemma 3.4 / Theorem 3.3): `norm_no_leftover_vars` — every `vars` list in every nonterminal and loop is `[]`, justifying the totality of `DGNFNorm.normalize`.
2. **Syntactic DGNF validity** (*flap* Theorem 3.7): `normalize_dgnf_nodup`, `normalize_dgnf_guarded_eps`, and `normalize_validate_nil` — leading tokens are pairwise distinct and every nullable nonterminal or loop in a sequence is guarded against its continuation.
3. **Exact token-language preservation** (*flap* Theorem 3.8): `normalize_sound` — `MatchesDGNF (DGNFNorm.normalize cg) w ↔ MatchesG .nil cg.raw w`.

In the *flap* paper, the proof sketches fit in a couple of pages because informal math glosses over intermediate placeholder states, signature weakenings, and fixed-point reasoning. Mechanizing the proof in Lean 4 reveals the exact algebraic structure underneath. This chapter walks through that structure from the ground up, with concrete examples at each step.

---

## 1. Big-Picture Architecture of the Proof

The proof splits cleanly into **two parallel structural inductions** over `AnnChecked Γ g a`—one for **semantics + placeholder elimination** (`norm_sound`) and one for **syntactic DGNF typing/determinism** (`norm_typed`)—both built on top of open-state semantics:

```mermaid
flowchart TD
    subgraph A["Track A · Semantic Preservation"]
        OS["<b>OpenSem.lean</b><br/>Oracle semantics + matchesOpen_ind + StateInv"]:::stage
        ER["<b>Elim.lean & RecFix.lean</b><br/>expandVars + copyRecDefs knot tying"]:::stage
        NC["<b>NormPost · NormCases · NormFixRec</b><br/>StateExt + per-constructor soundness"]:::accent
        NS["<b>Proofs/DGNF.lean</b><br/>norm_no_leftover_vars + normalize_sound"]:::ok

        OS --> ER --> NC --> NS
    end

    subgraph B["Track B · DGNF Determinism (Thm 3.7)"]
        PT["<b>Proofs/Types.lean</b><br/>TpLe / TpEquiv + tpLe_tConcat"]:::surface
        VA["<b>Validate.lean</b><br/>ProdsWellTyped + norm_typed"]:::stage
        T37["<b>DGNF Validity</b><br/>Nodup + guarded ε + validate = []"]:::ok

        PT --> VA --> T37
    end

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef stage   fill:#eef2ff,stroke:#6366f1,color:#1e1b4b
    classDef accent  fill:#f0fdfa,stroke:#14b8a6,color:#134e4a
    classDef ok      fill:#ecfdf5,stroke:#10b981,color:#064e3b
```

Why keep Track A (`norm_sound`) and Track B (`norm_typed`) separate?
- Track A needs **oracles**, **Kleene fixed points**, and **language equivalence**, but does *not* need `Nodup` or `seqValid`.
- Track B needs **`TpLe`/`TpEquiv` bounds**, **`Nodup`**, and **`separable`**, but does *not* need oracles or `MatchesG`.
Separating them keeps every induction hypothesis clean, focused, and fast to elaborate.

---

## 2. Open-State Oracle Semantics & Park Fixed-Point Induction

*Module: [Lasp/Proofs/DGNF/OpenSem.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/OpenSem.lean)*

### Why Ordinary Closed Semantics Cannot Induct Over `norm`

Suppose we try to prove `norm` preserves semantics by structural induction on `AnnGrammar`. Inside a recursive definition:

```lean
fix fun e => tok .num <|> (tok .lp *>> e <<* tok .rp)
```

Phase 1 (`allocPlaceholders`) creates an **empty** placeholder nonterminal $\alpha_0 := \texttt{OpenNTDef.empty}$ in `st.nts` *before* normalizing the body of `e`. Only after the body finishes normalizing will Phase 3 (`copyRecDefs`) overwrite $\alpha_0$ with the real productions.

During Phase 2, under ordinary closed DGNF semantics, $\alpha_0$ has no productions—so its language would be $\emptyset$, which disagrees with `MatchesG ρ body` (where `ρ` binds `e` to an arbitrary hypothetical language $L$)!

### Parameterizing by an Oracle $\Phi$

The fix is to parameterize the semantics of an `OpenState` by an **oracle** $\Phi : \texttt{Oracle Tok st.ntSig}$ (an `abbrev` for `SigMap st.ntSig (Option (TokLang Tok))`):
- On active placeholders $\alpha_i$, the oracle supplies a hypothetical language: $\Phi(\alpha_i) = \texttt{some } L_i$.
- On all real (non-placeholder) nonterminals $n$, the oracle is silent: $\Phi(n) = \texttt{none}$ (`OracleValid activePh Φ`).

Now a nonterminal `nid` in state `st` under oracle $\Phi$ matches a token string $w$ either because the oracle grants $w$ directly ($\Phi(\mathit{nid}) = \texttt{some } L \land L(w)$) **or** via one step of its own `OpenNTDef` productions (`eps`, `terms`, or `vars`):

```lean
mutual
def MatchesOpenNTN (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    Nat → ∀ {r}, Idx st.ntSig r → TokLang Tok
  | 0, _, _, _ => False
  | n + 1, _, nid, w =>
    (∃ L, Φ.get nid = some L ∧ L w) ∨
    (HList.lookup nid st.nts).MatchesDef (MatchesOpenNTN st Φ n) (MatchesOpenLoopN st Φ n) w

def MatchesOpenLoopN (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig) :
    Nat → ∀ {acc}, Idx st.loopSig acc → TokLang Tok
  | 0, _, _, _ => False
  | n + 1, _, lid, w =>
    w = [] ∨
    ∃ w1 w2, w = w1 ++ w2 ∧
      (HList.lookup lid st.loops).MatchesStep (MatchesOpenNTN st Φ n) (MatchesOpenLoopN st Φ n) w1 ∧
      MatchesOpenLoopN st Φ n lid w2
end

def MatchesOpen_NT st Φ nid w   := ∃ n, MatchesOpenNTN st Φ n nid w
def MatchesOpen_Loop st Φ lid w := ∃ n, MatchesOpenLoopN st Φ n lid w
```

### Concrete Example: The Operator $F$ and $\mathrm{lfp}(F)$

Think of a candidate semantics as a pair of language families $X = (X_N, X_L)$ assigning a token language to every nonterminal $i$ and every loop $l$ in `st`. Define the **one-step unfolding operator** $F(X) = (F_N(X), F_L(X))$:

- For each nonterminal $i$: $F_N(X)(i) = \Phi(i) \cup \mathcal{D}(X, \texttt{nts}[i])$, where $\mathcal{D}$ evaluates `eps`, `terms`, and `vars` using $X$.
- For each loop $l$: $F_L(X)(l) = \\{\varepsilon\\} \cup \mathcal{S}(X, \texttt{loops}[l]) \cdot X_L(l)$, where $\mathcal{S}$ evaluates one step of `loops[l]`.

Then:
- Step $0$ is $\bot = (\emptyset, \emptyset)$ (`MatchesOpenNTN ... 0 = False`).
- Step $n + 1$ is $F^{n+1}(\bot)$.
- `(MatchesOpen_NT, MatchesOpen_Loop)` is the Kleene union $\bigcup_{n \ge 0} F^n(\bot)$.

Trace $F^n(\bot)$ on the balanced-parentheses nonterminal $n_0 \to a \mid \texttt{(} n_0 \texttt{)}$ (with empty oracle $\Phi = \texttt{none}$):
- $F^0(\bot)(n_0) = \emptyset$
- $F^1(\bot)(n_0) = \\{a\\}$ (derivations of depth $0$)
- $F^2(\bot)(n_0) = \\{a, \texttt{(}a\texttt{)}\\}$ (derivations of depth $\le 1$)
- $F^3(\bot)(n_0) = \\{a, \texttt{(}a\texttt{)}, \texttt{((}a\texttt{))}\\}$ (derivations of depth $\le 2$)
- $\bigcup_{n \ge 0} F^n(\bot)(n_0) = \\{ \texttt{(}^k a \texttt{)}^k \mid k \ge 0 \\}$!

### Why Fuel `n` Exists, Why the LFP Exists, and Park Induction

1. **Purpose of `n : Nat`**: `n` is a **logical proof-level derivation-depth counter** (never executed at runtime). Because `OpenState` looks up nonterminal definitions dynamically inside a heterogeneous `HList` (`HList.lookup nid st.nts`), a plain `inductive` predicate in Lean would fail syntactic strict-positivity checks. Indexing by `n : Nat` gives structural recursion on `n`, and quantifying `∃ n` recovers the exact unbounded fixed point.
2. **Existence of the LFP**: The lattice of language families ordered pointwise by $\subseteq$ is a complete lattice, and $F$ is **monotone** (`matchesOpenN_mono`) and **Scott-continuous** (each `MatchesSeqN` inspects finitely many calls, proved in `matchesSeqN_exists_iff`). By **Kleene's Fixed-Point Theorem**, $\mathrm{lfp}(F)$ always exists, equals $\bigcup_{n \ge 0} F^n(\bot)$, and satisfies the exact unfolding equations `matchesOpen_NT_iff` and `matchesOpen_Loop_iff`.
3. **Park Fixed-Point Induction (`matchesOpen_ind`)**:
   By the Knaster–Tarski / Park induction principle, for *any* target properties $P = (P_N, P_L)$:

$$F(P) \subseteq P \implies \mathrm{lfp}(F) \subseteq P.$$

   In [OpenSem.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/OpenSem.lean), `matchesOpen_ind` proves this in 15 lines by induction on `n`:
   ```lean
   theorem matchesOpen_ind
       (st : OpenState arr Tok Payload) (Φ : Oracle Tok st.ntSig)
       (P_NT   : ∀ {r}, Idx st.ntSig r → TokLang Tok)
       (P_Loop : ∀ {acc}, Idx st.loopSig acc → TokLang Tok)
       -- Four one-step closure obligations (F(P) ⊆ P):
       (hOracle   : ∀ nid L w, Φ.get nid = some L → L w → P_NT nid w)
       (hNT       : ∀ nid w, (HList.lookup nid st.nts).MatchesDef P_NT P_Loop w → P_NT nid w)
       (hLoopNil  : ∀ lid, P_Loop lid [])
       (hLoopStep : ∀ lid w1 w2, (HList.lookup lid st.loops).MatchesStep P_NT P_Loop w1 →
                                 P_Loop lid w2 → P_Loop lid (w1 ++ w2)) :
       -- Conclusion (lfp(F) ⊆ P):
       (∀ nid w, MatchesOpen_NT st Φ nid w → P_NT nid w) ∧
       (∀ lid w, MatchesOpen_Loop st Φ lid w → P_Loop lid w)
   ```
   Every simulation lemma in the entire DGNF proof (`matchesOpen_sim`, `freshNT_NT_iff_any`, `freshLoop_NT_iff`, `elim_to_orig`, `orig_to_elim`, `copied_to_orig`, `orig_to_copied`, and `open_to_closed`) simply chooses $(P_N, P_L)$ and checks those 4 one-step cases—with **zero** manual fuel arithmetic or mutual induction!

---

## 3. The Inductive Invariant of `norm_sound` (`StateInv` & `NormPostData`)

What must `norm_sound` maintain as it walks through an `AnnGrammar`? Two predicates `activePh, isNull : NTPred st.ntSig` track (1) which NTs are currently live `fixRec` placeholders and (2) which of those placeholders have `nullable = true`.

### The Six Syntactic Invariants (`StateInv`)

```lean
structure StateInv [Action arr] (st : OpenState arr Tok Payload)
    (activePh isNull : NTPred st.ntSig) : Prop where
  phEmpty       : ∀ nid, activePh.get nid = true → HList.lookup nid st.nts = OpenNTDef.empty
  nullImpliesPh : ∀ nid, isNull.get nid = true → activePh.get nid = true
  ntPureNull    : ∀ nid vp, vp ∈ (HList.lookup nid st.nts).vars → isNull.get vp.varId = true →
                    vp.seq.extractPureMap.isSome = true
  loopNoNull    : ∀ lid vp, vp ∈ (HList.lookup lid st.loops).vars → isNull.get vp.varId = false
  ntVarsArePh   : ∀ nid vp, vp ∈ (HList.lookup nid st.nts).vars → activePh.get vp.varId = true
  loopVarsArePh : ∀ lid vp, vp ∈ (HList.lookup lid st.loops).vars → activePh.get vp.varId = true
```

Each field exists for a concrete, load-bearing reason:
- **`phEmpty`**: guarantees that active placeholders only match strings granted by the oracle $\Phi$ (no stray productions).
- **`ntVarsArePh` & `loopVarsArePh`**: guarantees that every `VarProd` references an active placeholder. At the end of normalization on a closed grammar, no active placeholders exist (`activePh = false` everywhere), which immediately proves `vars = []` everywhere (`norm_no_leftover_vars`)!
- **`ntPureNull` & `loopNoNull`**: Look at `DGNFNorm.expandVars` ([Chapter 4](./dgnf-normalization.md)): when expanding a `VarProd vp = (α, seq)` where `α` turned out to have `eps = some e`, `expandVars` only emits an `eps` production if `vp.seq.extractPureMap = some f`. Why does `expandVars` never drop an `eps` match? Because `separable` forbids sequencing a nullable expression before any nonterminal or loop (`seq`, `foldL`, `foldL1`), so any nullable placeholder can only be wrapped by `map`, `label`, or `alt`—keeping `vp.seq` pure (`ntPureNull`) and keeping nullable placeholders out of loops (`loopNoNull`)!

### The Compositional Postcondition (`NormPostData`)

In [NormPost.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormPost.lean), `NormPostData st ph nl Γ env g tp res k ph' nl'` states that `res = DGNFNorm.norm st env a` satisfies:

| Group | Fields | Role |
|---|---|---|
| **Signature growth** | `hShift : ShiftRen k res.ren` | Every old ID shifts by $+k$ (`(ren nid).toNat = nid.toNat + k`), giving injectivity (`shiftRen_inj`) needed to prove freshly allocated placeholders are distinct from old NTs. |
| **State extension** | `hSt'`, `phPres`, `nullPres`, `phFresh`, `ntNullPres`, `ntVarsEmptyPres` | Preserves `StateInv`, preserves `ph`/`nl`/`NTNullBound`/`vars = []` on old NTs, and `phFresh` ensures **no new active placeholders leak out** of a completed `norm` call! |
| **Result properties** | `valNotPh`, `valNullBound`, `valGuarded` | The returned NT `res.val` is not a placeholder, respects `tp.nullable` (for both `eps` and `vars`), and has `vars = []` whenever `tp.guarded = true`. |
| **Semantic preservation** | `sem` | For **any** valid oracle $\Phi'$ on `res.st`: (1) every old NT `res.ren nid` has the exact same language as in `st` under $\Phi'.\texttt{pullback } \texttt{res.ren}$, and (2) `res.val` matches `MatchesG ρ g w` whenever `EnvSatisfies ρ Γ` and `EnvSemInv`. |

All 11 non-`fixRec` cases in [NormCases.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormCases.lean) factor the first two groups into `StateExt` (`refl`, `comp`, `freshLoop`, `mkFreshNTPost`) and factor the suffix-appending semantics of `.seq`, `.foldL`, and `.foldL1` into a single reusable lemma `matchesDef_append_suffix`!

---

## 4. Deep Dive: The 4-Step Proof of `fixRec`

*Modules: [RecFix.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/RecFix.lean), [Elim.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Elim.lean), [NormFixRec.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/NormFixRec.lean)*

This is the centerpiece of the entire soundness proof. Given an outer valid oracle $\Phi'$ on the final state `stElim`, we must prove that every old NT keeps its language and that `alphas[idx]` matches `MatchesG ρ (.fixRec binds idx) w`.

Let $L_i^{\ast}(w) := \texttt{MatchesG }\rho\texttt{ (.fixRec binds }i\texttt{) }w$ be the true Kleene least fixed-point language family of the recursive block, and let $\Phi_{\mathrm{ov}}$ be `oracleOverride Φ' alphas Ls*`—the oracle on `sB.st` that agrees with $\Phi'$ everywhere except on the freshly allocated placeholders `alphas`, where it supplies $L^{\ast}$.

The proof bridges `sB.st` (under $\Phi_{\mathrm{ov}}$) $\leftrightarrow$ `stCopied` (under $\Phi'$) $\leftrightarrow$ `stElim` (under $\Phi'$) in two clean stages:

```mermaid
flowchart TD
    SB["<b>1. Normalized Bodies · sB.st (under Φ_ov)</b><br/>αi are empty; oracle supplies αi ↦ Ls* i"]:::surface
    CP["<b>2. Knot Tied · stCopied (under Φ')</b><br/>copyRecDefs overwrites αi := nts[bodyId_i]"]:::stage
    EL["<b>3. Placeholders Eliminated · stElim (under Φ')</b><br/>expandVars inlines αi into every head VarProd"]:::ok

    SB <-->|"Step 1 · RecFix.lean<br/>copied_to_orig & orig_to_copied"| CP
    CP <-->|"Step 2 · Elim.lean<br/>elim_to_orig & orig_to_elim"| EL

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef stage   fill:#eef2ff,stroke:#6366f1,color:#1e1b4b
    classDef ok      fill:#ecfdf5,stroke:#10b981,color:#064e3b
```

### Step 1: Tying the Knot (`stCopied` under $\Phi'$ $\iff$ `sB.st` under $\Phi_{\mathrm{ov}}$)

Look closely at the **asymmetry** between the two directions—this is where Kleene/Park fixed-point theory shines:

1. **Forward (`copied_to_orig`: `MatchesOpen_NT stCopied Φ' nid w → MatchesOpen_NT sB.st Φ_ov nid w`)**:
   - Instantiate `matchesOpen_ind` on `stCopied` under $\Phi'$.
   - On any non-`alpha` NT: its definition in `stCopied` is identical to `sB.st`, so the step is immediate.
   - On `nid = alphas[i]`: its definition in `stCopied` is `nts[bodyId_i]` (copied from `sB.st`). By IH, matching `nts[bodyId_i]` implies `MatchesOpen_NT sB.st Φ_ov bodyId_i w`. By the induction hypothesis `hB` on `normRecBinds`, `bodyId_i` under $\Phi_{\mathrm{ov}}$ matches `MatchesG (Ls* ++ ρ) (binds[i]) w`. By **`matchesG_fixRec_unfold`**, that equals $L_i^{\ast}(w)$—which is granted directly by $\Phi_{\mathrm{ov}}(\alpha_i) = \texttt{some } L_i^{\ast}$!

2. **Backward (`orig_to_copied`: `MatchesOpen_NT sB.st Φ_ov nid w → MatchesOpen_NT stCopied Φ' nid w`)**:
   - Why can't we just run `matchesOpen_ind` on `sB.st` directly? Because at the oracle case `nid = alphas[i]`, $\Phi_{\mathrm{ov}}$ gives $L_i^{\ast}(w)$ (`MatchesG ρ (.fixRec binds i) w`), and we need to prove `MatchesOpen_NT stCopied Φ' (alphas[i]) w`!
   - **Here is the key move**: Define $C_i(w)$ to hold iff `MatchesOpen_NT stCopied Φ' (alphas[i]) w`. First we prove that $C$ is a **pre-fixed point** of `binds`!
     - How? Suppose $w$ matches `MatchesG (C ++ ρ) (binds[i])`.
     - By `hB` instantiated with oracle $\Phi_C := \texttt{oracleOverride }\Phi'\text{ }\texttt{alphas}\text{ }C$, we get `MatchesOpen_NT sB.st Φ_C bodyId_i w`.
     - Now run `matchesOpen_ind` on `sB.st` under $\Phi_C$ with target `MatchesOpen_NT stCopied Φ'`! At the oracle case `nid = alphas[j]`, $\Phi_C$ gives $C_j(w)$, which *by definition* is `MatchesOpen_NT stCopied Φ' (alphas[j]) w`!
     - Hence `MatchesOpen_NT stCopied Φ' bodyId_i w`—and since `stCopied.nts[alphas[i]] = sB.st.nts[bodyId_i]`, that implies `MatchesOpen_NT stCopied Φ' (alphas[i]) w`, i.e., $C_i(w)$!
   - Now apply **`matchesG_fixRec_lfp`** ([Chapter 8](./proofs-regex-lexer-types.md)): since $C$ is a pre-fixed point of `binds` and $L^{\ast}$ is the **least** fixed point, $L_i^{\ast}(w) \implies C_i(w)$!
   - Finally, one call to `matchesOpen_ind` on `sB.st` under $\Phi_{\mathrm{ov}}$ lifts $L^{\ast} \subseteq C$ to every NT and loop in `sB.st`!

### Step 2: Eliminating Head Placeholders (`stElim` $\iff$ `stCopied`)

*Module: [Lasp/Proofs/DGNF/Elim.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Elim.lean)*

Remember that by `allGuarded` (`hGuard`), every copied placeholder $\alpha_i$ has **`(HList.lookup (alphas[i]) stCopied.nts).vars = []`**, and its `eps` is `some _` only when `isNull.get (alphas[i]) = true`.

Both directions (`elim_to_orig` and `orig_to_elim`) are single applications of `matchesOpen_ind`:
- **`elim_to_orig`**: If a production came from `expandVars` expanding `vp = (α, seq)` via a terminal `tp ∈ α.terms`, it matches `tp.tok :: (u1 ++ u2)` where `tp.seq` matches `u1` and `vp.seq` matches `u2`. Split that into `α` matching `tp.tok :: u1` followed by `vp.seq` matching `u2`—which is exactly `vp` in `stCopied`! If it came from `α.eps = some _` with pure map `f`, then `vp.seq` matches `[]` (`matchesSeqN_of_extractPureMap`), so `α` matches `[]` and `vp.seq` matches `[]`!
- **`orig_to_elim`**: Conversely, if `stCopied` used `vp = (α, seq)` with `α ∈ boundIds` matching `w1` and `vp.seq` matching `w2`:
  - `α` has `vars = []` (by `allGuarded`) and is not in $\Phi'$, so `α` matched either a terminal `tp ∈ α.terms` (giving the expanded terminal production in `stElim` via `matchesSeqN_append`), **or** `α.eps = some _` with `w1 = []`.
  - In the `eps` case, `valNullBound` implies `isNull.get α = true`; then **`StateInv.ntPureNull`** guarantees `vp.seq.extractPureMap.isSome = true` (so `expandVars` emitted `eps := some _`, and `matchesSeqN_extractPureMap_nil` forces `w2 = []`), matching `stElim`'s `eps` production!

Combining Step 1 and Step 2 proves that `stElim` under $\Phi'$ has the exact same language as `sB.st` under $\Phi_{\mathrm{ov}}$—so `alphas[idx]` matches `Ls* idx = MatchesG ρ (.fixRec binds idx)`!

---

## 5. Track B: Proving Total DGNF Determinism (*flap* Theorem 3.7)

*Module: [Lasp/Proofs/DGNF/Validate.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Validate.lean)*

To prove `normalize_dgnf_nodup`, `normalize_dgnf_guarded_eps`, and `normalize_validate_nil`, Track B assigns every nonterminal and loop an algebraic type via `ntT : NTTypeMap Tok st.ntSig` and `lpT : LoopTypeMap Tok st.loopSig` (both `SigMap` aliases) and tracks two compositional judgments:

### 1. Sequence Validity (`seqValid` & `seqEndTp`)

Given the accumulated algebraic type `p` of everything matched so far in a production (starting at `Tp.tTok tp.tok` for a terminal production, or `ntT.get vp.varId` for a variable production), `seqValid ntT lpT p s` checks that every subsequent call in `s : NTSeq` is **separable** from the accumulated prefix:
- `.nil` $\mapsto$ `True` (end type `p`).
- `.map _ rest` $\mapsto$ `seqValid ntT lpT p rest`.
- `.cons nid rest` $\mapsto$ `isEmptyType q = false ∧ separable p q = true ∧ seqValid ntT lpT (tConcat p q) rest` (where `q := ntT.get nid`).
- `.loop lid rest` $\mapsto$ `separable p (tStar q) = true ∧ seqValid ntT lpT (tConcat p (tStar q)) rest` (where `q := lpT.get lid`).

### 2. Production-Set Well-Typedness (`ProdsWellTyped`)

A nonterminal (or loop) with productions `(terms, vars)` and target bound `b : Tp Tok` satisfies `ProdsWellTyped ntT lpT terms vars b` when:
1. **`termsNodup`**: `(terms.map (·.tok)).Nodup` (pairwise-distinct leading tokens).
2. **`termsValid`**: every `tp ∈ terms` has `seqValid` starting from `tTok tp.tok` with `TpLe (seqEndTp ...) b`.
3. **`varsValid`**: every `vp ∈ vars` has `seqValid` starting from `ntT.get vp.varId` with `TpLe (seqEndTp ...) b`.
4. **`termsVarsDisj`**: no terminal's `tp.tok` belongs to any variable's `(ntT.get vp.varId).first`.
5. **`varsPairwiseDisj`**: distinct `VarProd`s have pairwise-disjoint `first` sets.

### How `norm_typed` Preserves `StateTyped`

Theorem `norm_typed` proves by structural induction on `AnnChecked` (using `TypedStateExt` combinators) that `DGNFNorm.norm` preserves `StateTyped` (every NT and loop satisfies `ProdsWellTyped`):
- **`.map`, `.seq`, `.foldL`, `.foldL1`**: all four invoke a single shared lemma `prodsWellTyped_append_suffix`, showing that appending a valid suffix `sfx` preserves `termsNodup`, `seqValid`, and all disjointness conditions (relying on the unconditional `tpLe_tConcat` from [Proofs/Types.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/Types.lean)).
- **`.alt`**: uses `Tp.apart_disjoint_first hApart` to merge `d1` and `d2` while preserving `termsNodup`, `termsVarsDisj`, and `varsPairwiseDisj`.
- **`.fixRec`**: `substNTDef_wellTyped` and `substLoopDef_wellTyped` prove that `expandVars` preserves `ProdsWellTyped`: because `termsVarsDisj` and `varsPairwiseDisj` hold *before* expansion and every expanded terminal token of `α_i` lies inside `(ntT.get α_i).first`, the newly expanded terminals can never collide with existing terminals or with each other!

### From `StateTyped` to `DGNF.validate = []`

Once `norm_typed` runs on the empty initial state:
- `normalize_dgnf_nodup` reads `termsNodup` directly off `StateTyped`.
- `checkSeqGuarded_eq_nil` proves that for any `seqValid` sequence starting with a non-empty prefix `p` (`c ∈ p.first`), every nullable NT or loop inside the sequence has its `FIRST` set disjoint from `seqFirst rest` (because `mem_flast_tConcat_of_right_first` places a nullable NT's `first` inside the prefix's `flast`, which `separable` guarantees is disjoint from `rest`'s `first`!).
- Combining both yields **`normalize_validate_nil : DGNF.validate (DGNFNorm.normalize cg) = []`**.

---

## 6. Closing the Loop: `normalize_sound`

*Module: [Lasp/Proofs/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF.lean)*

Everything comes together in 15 lines at the end of `Lasp/Proofs/DGNF.lean`:
1. Run `norm_sound` on `cg.hAnn` starting from `initSt = ⟨[], [], .nil, .nil⟩`.
2. By `norm_no_leftover_vars cg`, every `vars` list in `res.st` is `[]`.
3. `closed_NT_to_open` (structural induction on `MatchesDGNF_NT`) and `open_to_closed` (one call to `matchesOpen_ind`, dismissing `vars` via `norm_no_leftover_vars`) prove that closing `res.st` with `closeNTs` / `closeLoops` preserves exact languages under `Oracle.empty`.
4. Transitivity with `hPost.sem (Oracle.empty ...)` gives:

```lean
theorem normalize_sound [DecidableEq Tok] [Action arr]
    {α : Type} (cg : CheckedGrammar arr Tok Payload α) (w : List Tok) :
    MatchesDGNF (DGNFNorm.normalize cg) w ↔ MatchesG .nil cg.raw w
```
