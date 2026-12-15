# Kripke HOAS, Typed Syntax, and Dual-Mode Actions

*Sources: [Lasp/Ctx.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Ctx.lean), [Lasp/Grammar.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Grammar.lean), [Lasp/Hoas.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Hoas.lean), [Lasp/Action.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Action.lean)*

A parser combinator library that also compiles and formally verifies grammars faces a classic representation problem:

- **Users** want to write grammars with ordinary named binders (`fix fun expr => ...`, `let term := ...`, `<|>`). Nobody wants to write raw de Bruijn indices by hand.
- **Compilers and proofs** need a first-order, finite, inspectable syntax tree (`Grammar`) where binders are well-scoped de Bruijn indices (`Idx ctx α`) so structural recursion, type inference, normalization, and induction are straightforward.

`lasp` bridges these two worlds with **Kripke Higher-Order Abstract Syntax (HOAS)**, lowering directly into an **intrinsically typed de Bruijn AST** parameterized by a **dual-mode semantic action algebra**.

---

## 1. Intrinsically Typed de Bruijn Grammars (`Grammar` & `AnnGrammar`)

Every grammar variable in `lasp` is tracked in a type-level context `ctx : List Type`. A reference to a variable of type `α` in context `ctx` is a typed de Bruijn index (`Idx ctx α` in [Lasp/Ctx.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Ctx.lean)):

```lean
inductive Idx : List Type → Type → Type 1 where
  | here  : Idx (α :: ctx) α
  | there : Idx ctx α → Idx (β :: ctx) α
```

`Idx.here` refers to the innermost bound variable; `Idx.there i` shifts one binder outward. Out-of-bounds variable references are impossible to construct, and looking up a variable in a context-indexed heterogeneous list `HList f ctx` is total and returns a value of the exact type `f α` without casts:

```lean
inductive HList (f : Type → Type u) : List Type → Type (max 1 u) where
  | nil  : HList f []
  | cons : f α → HList f ctx → HList f (α :: ctx)

def HList.lookup : Idx ctx α → HList f ctx → f α
  | .here,    .cons x _  => x
  | .there i, .cons _ xs => lookup i xs
```

A **context renaming** `Ren ctx ctx'` is simply a polymorphic function mapping indices in `ctx` to indices of the same type in `ctx'`:

```lean
abbrev Ren (ctx ctx' : List Type) := ∀ {α : Type}, Idx ctx α → Idx ctx' α
```

With `Idx` in place, the core first-order syntax `Grammar arr Tok Payload ctx α` ([Lasp/Grammar.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Grammar.lean)) is a mutually inductive family with `RecBinds` (for mutually recursive definitions):

```lean
mutual
inductive Grammar (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) : List Type → Type → Type 1 where
  | eps    : arr Unit α → Grammar arr Tok Payload ctx α
  | tok    : (t : Tok) → Grammar arr Tok Payload ctx (Payload t)
  | bot    : Grammar arr Tok Payload ctx α
  | map    : arr α β → Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx β
  | seq    : Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx β →
             Grammar arr Tok Payload ctx (α × β)
  | alt    : Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx α →
             Grammar arr Tok Payload ctx α
  | var    : Idx ctx α → Grammar arr Tok Payload ctx α
  | letIn  : Grammar arr Tok Payload ctx α → Grammar arr Tok Payload (α :: ctx) β →
             Grammar arr Tok Payload ctx β
  | label  : String → Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx α
  | foldL  : arr (acc × α) acc → arr Unit acc → Grammar arr Tok Payload ctx α →
             Grammar arr Tok Payload ctx acc
  | foldL1 : arr (acc × α) acc → Grammar arr Tok Payload ctx acc →
             Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx acc
  | fixRec : {recs : List Type} →
             RecBinds arr Tok Payload (recs ++ ctx) recs →
             Idx recs α →
             Grammar arr Tok Payload ctx α

inductive RecBinds (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) : List Type → List Type → Type 1 where
  | nil  : RecBinds arr Tok Payload fullCtx []
  | cons : Grammar arr Tok Payload fullCtx α →
           RecBinds arr Tok Payload fullCtx rest →
           RecBinds arr Tok Payload fullCtx (α :: rest)
end
```

### Key Features of the AST

1. **Dependent token payloads (`Payload : Tok → Type`)**: Each token constructor `t : Tok` carries its own semantic payload type `Payload t`. For our arithmetic example, `Payload .num = Int` while `Payload .plus = Unit`. For grammars where every token carries `Unit`, `UnitPayload Tok := fun _ => Unit` provides a zero-boilerplate `EnumGrammar`.
2. **Explicit sharing (`letIn`)**: Unlike ordinary Lean `let`, which duplicates the AST at every occurrence, `share g fun x => ...` compiles to `.letIn g body`, normalizing `g` into a single shared nonterminal referenced by `x` without code blowup.
3. **First-class $O(1)$-stack loops (`foldL`, `foldL1`)**: Standard *asp* / *flap* can express repetition via right-recursive `fix`, which consumes $O(n)$ call stack on a sequence of $n$ items (such as a 100,000-row CSV or JSON array). Making left-folding Kleene star (`foldL` for $b^{\ast}$ and `foldL1` for $s \cdot b^{\ast}$) a first-class primitive lets the normalizer emit dedicated tail-recursive `ClosedLoopDef`s that run in constant stack space while still fitting cleanly into the algebraic type system.
4. **Mutual recursion (`fixRec`)**: A single `.fixRec binds idx` node binds an entire list of mutually recursive nonterminals `recs` in scope across all their right-hand sides (`recs ++ ctx`) and projects out component `idx : Idx recs α`. Single recursion (`fix`) is the special case `recs = [α]`, `idx = .here`.

### Why Both `Grammar` and `AnnGrammar` Exist

[Lasp/Grammar.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Grammar.lean) defines a twin AST `AnnGrammar`, identical in shape to `Grammar` except that every constructor carries its inferred algebraic type `Tp Tok`.

Why keep both?
- **Separation of concerns**: Users construct unannotated `Grammar` terms (via HOAS). The typechecker ([Lasp/Typecheck.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Typecheck.lean)) is the sole producer of `AnnGrammar`, attaching a formal proof `AnnChecked Γ raw ann` witnessing that every single subnode's annotation matches the formal typing judgment `HasType`.
- **$O(1)$ type access during normalization**: `DGNFNorm.norm` inspects `g1.tp`, `g2.tp`, `seed.tp`, and `body.tp` to detect empty languages (`Tp.isEmptyType`) and prune dead branches without re-running type inference on subtrees.

---

## 2. Kripke HOAS: Converting Higher-Order Binders Without Casts

How does a user write `fix fun expr => tok .num <|> between (tok .lp) (tok .rp) expr` and obtain a closed `Grammar ... [] Int` with zero `unsafeCoerce`?

The naive HOAS attempt (`Hoas α := Grammar [] α`) fails as soon as you enter a binder: inside `fix fun expr => ...`, `expr` is a variable in context `[Int]`, not `[]`. If you try indexing `Hoas` directly by `ctx`, then any `let factor := ...` defined inside `fix` is stuck at context `[Int]` and cannot be used inside a nested `share` or inner `fix` where the context has grown to `[β, Int]`.

The standard PL solution—**Kripke-style HOAS** (weakening-polymorphic HOAS)—makes every `Hoas` value polymorphic over *any future extension* of its creation context `ctx` via a renaming `Ren ctx ctx'` ([Lasp/Hoas.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Hoas.lean)):

```lean
structure Hoas (ctx : List Type) (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (α : Type) : Type 1 where
  run : ∀ {ctx' : List Type}, Ren ctx ctx' → Grammar arr Tok Payload ctx' α
```

Look how cleanly `fix` works with Kripke HOAS:

```lean
def fix (f : Hoas (α :: ctx) arr Tok Payload α → Hoas (α :: ctx) arr Tok Payload α) :
    Hoas ctx arr Tok Payload α :=
  ⟨fun r =>
    let v : Hoas (α :: ctx) arr Tok Payload α := ⟨fun r' => .var (r' .here)⟩
    let body := (f v).run (Ren.lift r)
    .fixRec (recs := [α]) (.cons body .nil) .here⟩
```

Trace what happens on `fix fun e => tok .num <|> (tok .lp *>> e <<* tok .rp)` when lowered with `toGrammar g := g.run Ren.id`:
1. `fix` receives `r = Ren.id : Ren [] []`.
2. It creates the bound variable placeholder `v : Hoas [Int] ... Int` whose `run` function takes any future renaming `r' : Ren [Int] ctx'` and emits `.var (r' .here)`.
3. It passes `v` to `f` and runs the resulting body under `Ren.lift r : Ren [Int] [Int]`.
4. At the occurrence of `e` (which is `v`), `v.run (Ren.lift Ren.id)` evaluates `(Ren.lift Ren.id) .here = .here`, emitting `.var .here : Grammar ... [Int] Int`.
5. If `e` had been used inside an *inner* `fix` (context `[β, Int]`), the inner `fix` would compose another `Ren.lift`, so `r' .here` would automatically evaluate to `.there .here`—no shifting pass, no capture bugs, and no casts.

> **Design highlight — Why `Hoas` is a `structure`, not an `abbrev`.**
> In Lean 4, an `abbrev` expanding to `∀ {ctx'}, Ren ctx ctx' → ...` would eagerly instantiate `{ctx'}` at `let`-bindings inside `fix` and conflict with typeclass resolution for `<|>` (`OrElse`). Wrapping the universally quantified function in a one-field `structure Hoas` keeps the quantifier intact across `let`-bindings and lets `instance : OrElse (Hoas ctx arr Tok Payload α)` resolve cleanly everywhere.

---

## 3. Dual-Mode Semantic Actions (`Action` and `SAct`)

In *flap* (MetaOCaml) and *hasp* (Template Haskell), semantic actions are quoted code fragments (`('a -> 'b) code` or `Code Q (a -> b)`). That works nicely for code generation, **but** if you also want to prove theorems about the grammar or run an unstaged reference interpreter for differential testing, you need ordinary total functions `α → β`.

`lasp` solves both needs simultaneously by parameterizing every IR over an abstract arrow type constructor `arr : Type → Type → Type` equipped with a Cartesian category typeclass `Action arr` ([Lasp/Action.lean](https://github.com/tmoux/lasp/blob/main/Lasp/Action.lean)):

```lean
class Action (arr : Type → Type → Type) where
  actId      : arr α α
  actUnit    : arr α Unit
  actConst   : arr Unit β → arr α β
  actComp    : arr β γ → arr α β → arr α γ
  actPair    : arr α β → arr α γ → arr α (β × γ)
  actFst     : arr (α × β) α
  actSnd     : arr (α × β) β
  actUsesArg : arr α β → Bool := fun _ => true
```

There are two instances:

1. **Plain Lean functions (`fun α β => α → β`)**: Zero overhead, used directly in formal proofs and unstaged specifications.
2. **Staged actions (`SAct α β`)**: A pair of both worlds at once:
   ```lean
   structure SAct (α β : Type) where
     fn   : α → β     -- kernel-typechecked function (for unstaged interpreter & tests)
     expr : ActExpr   -- algebraic AST of Lean source fragments (for codegen & fusion)
   ```

When `DGNFNorm.norm` composes semantic actions (`Action.actComp`), `SAct` simultaneously composes `f.fn ∘ g.fn` and algebraically simplifies `ActExpr.mkComp f.expr g.expr`:

```lean
def mkComp (f g : ActExpr) : ActExpr :=
  match f, g with
  | .id, g          => g
  | f, .id          => f
  | .unit, _        => .unit
  | .const s ty, _  => .const s ty
  | .fst, .pair a _ => a
  | .snd, .pair _ b => b
  | f, g            => .comp f g
```

### Dead-Payload Elimination via `usesArg`

Notice the `actUsesArg` method and `ActExpr.usesArg`. Suppose a grammar parses a keyword or punctuation token with `tok .plus $>> const% (...)` or `skipMany (tok .ident)`. The resulting `ActExpr` ends with `.const` or `.unit`, so `ActExpr.usesArg` statically returns `false`.

Downstream, `NTSeq.usesInput` propagates this liveness flag backward through the entire sequence of post-token actions. When `usesInput = false`, `Lasp.Codegen` **completely elides slicing, UTF-8 decoding, or integer parsing for that token's matched bytes**—turning token recognition into a pure cursor advance.

In user code, two Lean term elaborators (`act%` and `const%`, covered in [Chapter 6](./metaprogramming-codegen.md)) build `SAct` values directly from ordinary Lean terms while checking the elaborated lambda body (`body.hasLooseBVar 0`) to populate `usesArg` automatically.
