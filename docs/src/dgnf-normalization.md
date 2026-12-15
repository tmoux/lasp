# Deterministic Greibach Normal Form (DGNF) & Normalization

*Sources: [Lasp/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/DGNF.lean), [Lasp/Proofs/DGNF/Validate.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Proofs/DGNF/Validate.lean)*

Once `Typecheck.typecheck` verifies that a grammar is unambiguous and guarded, we still cannot fuse it with a lexer directly: a surface `Grammar` has arbitrarily nested `seq`, `alt`, `letIn`, `foldL`, and mutually recursive `fixRec` nodes. To turn single-token lookahead into a flat dispatch table—and to inline token regexes directly into each nonterminal—we normalize the grammar into **Deterministic Greibach Normal Form (DGNF)**.

---

## 1. What Is Deterministic Greibach Normal Form?

Recall from formal language theory that a context-free grammar is in **Greibach Normal Form (GNF)** if every production begins with a terminal token: $A \to c \cdot B_1 \cdots B_k$. Because every production consumes a terminal immediately, there is never a chain of nonterminal-to-nonterminal calls before inspecting the next input token.

*flap* (Definition 2) strengthens GNF to **Deterministic Greibach Normal Form (DGNF)**, adding $\varepsilon$-productions and two determinism invariants. In `lasp`, a closed DGNF grammar also includes first-class $O(1)$-stack **tail loops** (`ClosedLoopDef`):

1. **No placeholder variables**: Every production of a nonterminal $n$ is either:
   - a **terminal production** $n \to c \cdot s$, where $c : \texttt{Tok}$ is a terminal token and $s$ is a typed continuation sequence (`NTSeq`), or
   - an optional **$\varepsilon$-production** $n \to \varepsilon$ (`eps : Option (arr Unit r)`).
   Every tail loop $l$ has terminal step productions $l \to c \cdot s$ (plus implicit loop exit when no step token matches).
2. **Pairwise-distinct leading tokens (`Nodup`)**: Within any nonterminal $n$ (or loop $l$), all terminal productions start with **distinct** tokens $c_1, \dots, c_m$. A single lookahead token $c$ therefore selects at most one production deterministically.
3. **Guarded $\varepsilon$-productions**: Whenever a nullable nonterminal $m$ (or any tail loop $l$) appears inside a sequence $\dots m \cdot s$, the tokens that can start $m$ are disjoint from the tokens that can start $s$:

$$F(m) \cap F(s) = \emptyset.$$

   This guarantees that when $m$ sees a token belonging to $s$, it takes its $\varepsilon$-branch immediately without ambiguity.

### Static Enforcement in Lean's Type System

Look at the closed DGNF IR in [Lasp/DGNF.lean](https://github.com/tmoux/lasp/blob/main/Lasp/DGNF.lean):

```lean
inductive NTSeq (ntSig loopSig : List Type) (arr : Type → Type → Type) :
    Type → Type → Type 1 where
  | nil  : NTSeq ntSig loopSig arr α α
  | cons : Idx ntSig x → NTSeq ntSig loopSig arr (α × x) β →
           NTSeq ntSig loopSig arr α β
  | map  : arr α β → NTSeq ntSig loopSig arr β γ →
           NTSeq ntSig loopSig arr α γ
  | loop : Idx loopSig α → NTSeq ntSig loopSig arr α β →
           NTSeq ntSig loopSig arr α β

structure TermProd (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (r : Type) : Type 1 where
  tok : Tok
  seq : NTSeq ntSig loopSig arr (Payload tok) r

structure ClosedNTDef (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (r : Type) : Type 1 where
  label : Option String
  terms : List (TermProd ntSig loopSig arr Tok Payload r)
  eps   : Option (arr Unit r)

structure DGNF (arr : Type → Type → Type) (Tok : Type) (Payload : Tok → Type)
    (α : Type) : Type 1 where
  ntSig   : List Type
  loopSig : List Type
  start   : Idx ntSig α
  nts     : HList (ClosedNTDef ntSig loopSig arr Tok Payload) ntSig
  loops   : HList (ClosedLoopDef ntSig loopSig arr Tok Payload) loopSig
```

Notice how `NTSeq` is a **continuation-passing typed pipeline**: a `TermProd` consumes token `tok` (producing `Payload tok`) and feeds that value into `seq : NTSeq ... (Payload tok) r`:
- `.cons nid rest` parses nonterminal `nid` (producing `x`), pairs it with the incoming value `α` to form `α × x`, and continues with `rest`;
- `.map f rest` applies `f : arr α β` and continues with `rest`;
- `.loop lid rest` runs tail loop `lid` with initial accumulator `α` and continues with `rest`;
- `.nil` returns the final result of type `r`.

Notice also that `ClosedNTDef` and `ClosedLoopDef` **have no `vars` field**: Invariant #1 (no unresolved placeholder variables) is enforced structurally by Lean's type system.

---

## 2. Open State & The `NormStep` Kripke State Monad

During normalization of a `fixRec` body, we temporarily encounter recursive references to variables whose bodies have not finished normalizing yet. So `DGNFNorm.norm` operates on an **open IR** (`OpenNTDef`, `OpenLoopDef`, `OpenState`) that includes a temporary list `vars : List (VarProd ...)` representing head-position placeholder productions $n \to \alpha \cdot s$.

Every call to `norm` allocates new nonterminals by prepending their result types to `st.ntSig`. To keep every previously allocated `Idx oldNtSig α` well-typed as the table grows, `norm` returns a **`NormStep`**:

```lean
structure NormStep (arr : Type → Type → Type) (Tok : Type) (Payload : Tok → Type)
    (oldNtSig : List Type) (F : List Type → Type 1) : Type 1 where
  st  : OpenState arr Tok Payload
  ren : Ren oldNtSig st.ntSig
  val : F st.ntSig
```

Think of `NormStep` as a **type-safe Kripke state monad**:
- `st` is the extended `OpenState` with new signature `st.ntSig`;
- `ren : Ren oldNtSig st.ntSig` embeds every old nonterminal ID into the new signature (`freshNT` uses `Ren.weaken := Idx.there`, and sequential steps compose via `Ren.comp s2.ren s1.ren`);
- `val : F st.ntSig` is the result (typically `Idx st.ntSig α`) indexed by the new signature.

Whenever `norm` normalizes two subexpressions sequentially (`seq`, `alt`, `letIn`, `foldL1`), it runs `s1 := norm st env g1`, weakens the environment via `HList.map (EnvBind.rename s1.ren) env`, runs `s2 := norm s1.st env1 g2`, and lifts `s1.val` into `s2.st.ntSig` via `n1 := s2.ren s1.val`. Every nonterminal reference stays statically in bounds with zero casts.

---

## 3. Compositional Normalization (`DGNFNorm.norm`)

### Leaf Rules (`eps`, `tok`, `bot`)
Each allocates one fresh nonterminal via `freshNT`:
- `eps v` $\mapsto$ `⟨terms := [], vars := [], eps := some v⟩`
- `tok c` $\mapsto$ `⟨terms := [⟨c, .nil⟩], vars := [], eps := none⟩`
- `bot` $\mapsto$ `OpenNTDef.empty`

### Post-Processing & Alternation (`map`, `label`, `alt`)
- **`map f g`**: Normalize `g` to `s1`. Append `.map f .nil` to the tail of every `tp.seq` in `d1.terms` and every `vp.seq` in `d1.vars` (`NTSeq.append` fuses adjacent `.map` steps automatically), and map `Action.actComp f` over `d1.eps`.
- **`alt g1 g2`**: Normalize `g1` and `g2` to `n1` and `n2`, then merge their definitions: `terms := d1.terms ++ d2.terms`, `vars := d1.vars ++ d2.vars`, `eps := d1.eps.orElse (fun _ => d2.eps)`. Because `apart tp1 tp2` holds, their leading tokens are disjoint and at most one branch has `eps = some _`.

### Sequencing (`seq g1 g2`)
- If `Tp.isEmptyType g1.tp || Tp.isEmptyType g2.tp`, immediately emit `OpenNTDef.empty` (dead-branch pruning).
- Otherwise, normalize `g1` to `n1` and `g2` to `n2`. Because `separable g1.tp g2.tp` guarantees `g1` is **non-nullable** (`d1.eps = none`), every derivation of `g1` begins with a production in `d1.terms` or `d1.vars`. We simply append `.cons n2 .nil` to every production of `d1` and set `eps := none`.

### First-Class Loops (`foldL` and `foldL1`)
- **`foldL step init body`** (parses $b^{\ast}$):
  - Empty `body` $\mapsto$ pure $\varepsilon$-nonterminal returning `init`.
  - Non-empty `body` $\mapsto$ normalize `body` to `s1` (non-nullable by `separable body.tp (tStar body.tp)`), allocate a fresh tail loop `lid := .here` via `freshLoop` holding `bd.terms` and `bd.vars`, and emit a wrapper NT with `eps := some init` and every production of `bd` followed by `.map firstStep (.loop lid .nil)` (where `firstStep x := step (init (), x)`).
- **`foldL1 step seed body`** (parses $s \cdot b^{\ast}$):
  - Empty `seed` $\mapsto$ `OpenNTDef.empty`; empty `body` $\mapsto$ normalize `seed` directly.
  - Otherwise, normalize `seed` and `body`, put `body` into a fresh loop `lid`, and append `.loop lid .nil` to every production of `seed`.

### Variables & Sharing (`var`, `letIn`)
- **`letIn g body`**: Normalize `g` to `s1`, bind `.envLet s1.val`, and normalize `body`.
- **`var idx`**:
  - `.envLet nid` $\mapsto$ return `⟨st, Ren.id, nid⟩` directly (true sharing, zero duplication).
  - `.envFix alpha` $\mapsto$ emit a fresh nonterminal containing a single **placeholder production** `vars := [⟨_, alpha, .nil⟩]`.

---

## 4. The 4-Phase `fixRec` Placeholder Elimination

Normalizing `.fixRec binds idx` resolves both direct and mutually recursive definitions in four clean phases:

```mermaid
flowchart TD
    P1["<b>Phase 1 · allocPlaceholders</b><br/>Allocate empty α0..αk-1 and bind envFix αi"]:::surface
    P2["<b>Phase 2 · normRecBinds</b><br/>Normalize bodies to b0..bk-1 (allGuarded ⇒ bi.vars = [])"]:::stage
    P3["<b>Phase 3 · copyRecDefs</b><br/>Overwrite αi := nts[bi] in place (ntSig unchanged)"]:::accent
    P4["<b>Phase 4 · eliminatePlaceholders</b><br/>Single-pass expandVars inlines αi into head VarProds"]:::ok

    P1 --> P2 --> P3 --> P4

    classDef surface fill:#f1f5f9,stroke:#64748b,color:#0f172a
    classDef stage   fill:#eef2ff,stroke:#6366f1,color:#1e1b4b
    classDef accent  fill:#f0fdfa,stroke:#14b8a6,color:#134e4a
    classDef ok      fill:#ecfdf5,stroke:#10b981,color:#064e3b
```

### Worked Example 1: Self-Recursion (`p = a | '(' p ')'`)

1. **Phase 1**: Allocate placeholder $\alpha_0 := \emptyset$.
2. **Phase 2**: Normalize body under `p ↦ envFix α0`:
   - `tok a` $\mapsto$ $n_1 : a \cdot \texttt{nil}$
   - `tok lp` $\mapsto$ $n_2 : \texttt{(} \cdot \texttt{nil}$
   - `var p` $\mapsto$ $n_3 : \texttt{vars} = [\alpha_0 \cdot \texttt{nil}]$
   - `tok rp` $\mapsto$ $n_4 : \texttt{)} \cdot \texttt{nil}$
   - `seq n2 (seq n3 n4)` $\mapsto$ $n_5 : \texttt{(} \cdot [\texttt{cons } n_3, \texttt{cons } n_4, \dots]$ (notice $n_3$ is in the *tail*, so $n_5.\texttt{vars} = []$!)
   - `alt n1 n5` $\mapsto$ $n_6 : a \cdot \texttt{nil} \mid \texttt{(} \cdot [\texttt{cons } n_3, \texttt{cons } n_4, \dots]$, with $n_6.\texttt{vars} = []$.
3. **Phase 3 (`copyRecDefs`)**: Overwrite $\alpha_0 := n_6$.
4. **Phase 4 (`eliminatePlaceholders`)**: Visit every NT and expand `vars` referencing $\alpha_0$. Here $n_3$ had `vars = [α0 · nil]`, so `expandVars` copies $\alpha_0$'s terminal productions into $n_3$, producing $n_3 : a \cdot \texttt{nil} \mid \texttt{(} \cdot [\texttt{cons } n_3, \texttt{cons } n_4, \dots]$ with `vars = []` everywhere! Return $\alpha_0$.

### Worked Example 2: Mutual Recursion with Head Expansion & Nullability

Now consider a subtle case that tests `expandVars`'s $\varepsilon$-handling:
```lean
-- Mutually recursive pair:
--   q = 'b' | ε          (nullable, guarded = true)
--   p = ('a' *> q)       (non-nullable, guarded = true)
-- Inside p, referencing q via (map f q) creates a head VarProd (α_q, .map f .nil)!
```
When `eliminatePlaceholders` expands a `VarProd vp = (α, seq)` whose target $\alpha$ is bound in `boundIds`:
1. Each terminal production `α → c · seq'` generates `c · (seq' ++ vp.seq)`.
2. Each variable production of `α` would generate a new `VarProd`—**except** `allGuarded` guarantees `α.vars = []`, so **zero** new `VarProd`s are ever created!
3. If `α.eps = some e`, `expandVars` extracts the pure map `f` from `vp.seq.extractPureMap` and produces `eps := some (f ∘ e)`. (Why is `vp.seq` *always* pure whenever `α` can be nullable? Because `separable` forbids sequencing a nullable expression before another nonterminal or loop—see `StateInv.ntPureNull` in [Chapter 9](./proofs-dgnf-soundness.md)!)

---

## 5. Why `DGNFNorm.normalize` Is Total

Because `norm_no_leftover_vars` proves that `vars = []` on every nonterminal and loop after normalizing any closed `CheckedGrammar`, and `normalize_validate_nil` (*flap* Theorem 3.7) proves every syntactic DGNF invariant holds, closing an `OpenState` into a closed `DGNF` simply strips the provably empty `vars` fields (`closeNTs`, `closeLoops`)—with **no `Except` and no runtime DGNF validation**:

```lean
def normalize [DecidableEq Tok] [Action arr]
    (cg : CheckedGrammar arr Tok Payload α) : DGNF arr Tok Payload α :=
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := norm initSt .nil cg.ann
  { ntSig   := res.st.ntSig
    loopSig := res.st.loopSig
    start   := res.val
    nts     := closeNTs res.st.nts
    loops   := closeLoops res.st.loops }
```
