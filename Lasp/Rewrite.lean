import Lasp.Action
import Lasp.Grammar
import Lasp.Hoas

/-!
# Lasp.Rewrite

Typed, semantics-preserving, total grammar transformations that automatically
rewrite common non-LL(1) / left-recursive / unfactored patterns into equivalent
well-typed LL(1) grammars before typechecking and DGNF normalization:

1. **Direct Left-Recursion Elimination (`elimDirectLeftRec`)**:
   Rewrites single-nonterminal direct left recursion
   `S ::= S α₁ | … | S αₖ | β₁ | … | βₘ`
   into an O(1)-stack `foldL` (when `β = ε`) or `foldL1` (for general base `β`),
   combining multiple left-recursive branches via `Sum` (`Action.actInl` /
   `Action.actInr` / `Action.actCasePair`) and preserving exact left-associative
   semantic actions.
2. **Left-Factoring (`leftFactor`)**:
   Extracts shared finite token prefixes from `.alt` trees, e.g.
   `(tok a *>> g₁) <|> (tok a *>> g₂)` or `tok a <|> (tok a <*> g₂)`,
   recursing down multi-token prefixes with well-founded termination on `tokCount`
   (zero fuel parameters).
3. **Nullable-Left Sequencing Unfolding (`unfoldNullableSeq`)**:
   Mechanically unfolds `(g₁ <|> eps v) <*> g₂` / `(eps v <|> g₁) <*> g₂` /
   `eps v <*> g₂` into `(g₁ <*> g₂) <|> map (actPairLeft v) g₂`.

All three passes are formally verified in `Lasp.Proofs.Rewrite`.
-/

namespace Lasp
namespace Rewrite

section Helpers
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

/-- Pair a constant left value `v ()` with the right-hand parse result. -/
def actPairLeft [Action arr] {α β : Type} (v : arr Unit α) : arr β (α × β) :=
  Action.actPair (Action.actConst v) Action.actId

/-- Re-associate a left-nested step action `α × β₁ → γ₁` across an outer right component `γ₂`:
    `(a, (b₁, b₂)) ↦ (step₁ (a, b₁), b₂)`. -/
def actAssocStep [Action arr] {α β₁ γ₁ γ₂ : Type} (step₁ : arr (α × β₁) γ₁) :
    arr (α × (β₁ × γ₂)) (γ₁ × γ₂) :=
  Action.actPair
    (Action.actComp step₁
      (Action.actPair Action.actFst (Action.actComp Action.actFst Action.actSnd)))
    (Action.actComp Action.actSnd Action.actSnd)

/-- Extract a pure `eps` semantic action if the grammar matches only `[]`. -/
def extractEps? [Action arr] {ctx : List Type} :
    {α : Type} → Grammar arr Tok Payload ctx α → Option (arr Unit α)
  | _, .eps v => some v
  | _, .map f g => (extractEps? g).map (Action.actComp f)
  | _, .label _ g => extractEps? g
  | _, _ => none

/-- Combine a non-empty list of alternatives into a left-associated `.alt` tree. -/
def combineAlts {ctx : List Type} {α : Type} :
    Grammar arr Tok Payload ctx α → List (Grammar arr Tok Payload ctx α) →
    Grammar arr Tok Payload ctx α
  | acc, [] => acc
  | acc, g :: rest => combineAlts (.alt acc g) rest

end Helpers

-- ---------------------------------------------------------------------------
-- 1. Direct Left-Recursion Elimination → `foldL` / `foldL1`
-- ---------------------------------------------------------------------------

section ElimDirectLeftRec
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

/-- Existential decomposition of a left-recursive branch `map step (seq (var .here) suffix)`. -/
inductive PeelLeftVar (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (ctx : List Type) (α γ : Type) : Type 1 where
  | mk {β : Type}
      (step : arr (α × β) γ)
      (suffix : Grammar arr Tok Payload (α :: ctx) β) :
      PeelLeftVar arr Tok Payload ctx α γ

/-- Single-level view of a grammar starting with `.var .here`: either a bare self-reference
    (possibly mapped/labeled) or a self-reference followed by a non-trivial suffix. -/
inductive LeftVarView (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (ctx : List Type) (α γ : Type) : Type 1 where
  | bare (f : arr α γ)
  | withSuffix {β : Type}
      (step : arr (α × β) γ)
      (suffix : Grammar arr Tok Payload (α :: ctx) β)

/-- Peel a leftmost recursive self-call `.var .here` through `.map`, `.label`, and
    arbitrarily nested left-associated `.seq` chains. -/
def peelLeftVarView? [Action arr] {ctx : List Type} {α : Type} :
    {γ : Type} → (g : Grammar arr Tok Payload (α :: ctx) γ) →
    Option (LeftVarView arr Tok Payload ctx α γ)
  | _, .var .here => some (.bare Action.actId)
  | _, .var (.there _) => none
  | _, .map f g =>
    match peelLeftVarView? g with
    | some (.bare f1) => some (.bare (Action.actComp f f1))
    | some (.withSuffix step sfx) => some (.withSuffix (Action.actComp f step) sfx)
    | none => none
  | _, .label _ g => peelLeftVarView? g
  | _, .seq g1 g2 =>
    match peelLeftVarView? g1 with
    | some (.bare f1) =>
      some (.withSuffix (Action.actPair (Action.actComp f1 Action.actFst) Action.actSnd) g2)
    | some (.withSuffix step1 sfx1) =>
      some (.withSuffix (actAssocStep step1) (.seq sfx1 g2))
    | none => none
  | _, .eps _ | _, .tok _ | _, .bot | _, .alt _ _
  | _, .letIn _ _ | _, .foldL _ _ _ | _, .foldL1 _ _ _ | _, .fixRec _ _ => none
termination_by _ g => sizeOf g

def peelLeftVar? [Action arr] {ctx : List Type} {α : Type} {γ : Type}
    (g : Grammar arr Tok Payload (α :: ctx) γ) :
    Option (PeelLeftVar arr Tok Payload ctx α γ) :=
  match peelLeftVarView? g with
  | some (.withSuffix step sfx) => some ⟨step, sfx⟩
  | _ => none

/-- Partition a top-level `.alt` tree of a single-recursive body into
    `(leftRecursiveBranches, baseBranches)`. -/
def splitLeftRecAlts [Action arr] {ctx : List Type} {α : Type} :
    Grammar arr Tok Payload (α :: ctx) α →
    List (PeelLeftVar arr Tok Payload ctx α α) × List (Grammar arr Tok Payload (α :: ctx) α)
  | .alt g1 g2 =>
    let (r1, b1) := splitLeftRecAlts g1
    let (r2, b2) := splitLeftRecAlts g2
    (r1 ++ r2, b1 ++ b2)
  | g =>
    match peelLeftVar? g with
    | some br => ([br], [])
    | none => ([], [g])

/-- Combine multiple left-recursive branches into a single `Sum`-tagged step and suffix. -/
def combineLeftRecBranches [Action arr] {ctx : List Type} {α : Type} :
    PeelLeftVar arr Tok Payload ctx α α →
    List (PeelLeftVar arr Tok Payload ctx α α) →
    PeelLeftVar arr Tok Payload ctx α α
  | acc, [] => acc
  | ⟨step1, sfx1⟩, ⟨step2, sfx2⟩ :: rest =>
    combineLeftRecBranches
      ⟨Action.actCasePair step1 step2,
       .alt (.map Action.actInl sfx1) (.map Action.actInr sfx2)⟩
      rest

/-- Eliminate direct left recursion on a single-variable `fixRec` body:
    - `S ::= S α₁ | … | S αₖ | ε(z)` ↦ `fix S => foldL step z (α₁ ⊕ … ⊕ αₖ)`
    - `S ::= S α₁ | … | S αₖ | β`    ↦ `fix S => foldL1 step β (α₁ ⊕ … ⊕ αₖ)` -/
def elimDirectLeftRecBody [Action arr] {ctx : List Type} {α : Type}
    (body : Grammar arr Tok Payload (α :: ctx) α) :
    Grammar arr Tok Payload (α :: ctx) α :=
  match splitLeftRecAlts body with
  | (r0 :: rs, b0 :: bs) =>
    match combineLeftRecBranches r0 rs with
    | ⟨step, sfx⟩ =>
      let base := combineAlts b0 bs
      match extractEps? base with
      | some initVal => .foldL step initVal sfx
      | none => .foldL1 step base sfx
  | _ => body

/-- Post-process a `fixRec` node: if it binds a single nonterminal `[α]`, apply
    `elimDirectLeftRecBody` to its body. -/
def elimDirectLeftRecFix [Action arr] {ctx : List Type} :
    {recs : List Type} → {α : Type} →
    RecBinds arr Tok Payload (recs ++ ctx) recs → Idx recs α →
    Grammar arr Tok Payload ctx α
  | [_], _, .cons body .nil, .here =>
    .fixRec (.cons (elimDirectLeftRecBody body) .nil) .here
  | _, _, binds, idx => .fixRec binds idx

mutual
/-- Bottom-up direct left-recursion elimination pass across a `Grammar`. -/
def elimDirectLeftRec [Action arr] {ctx : List Type} :
    {α : Type} → Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx α
  | _, .eps v => .eps v
  | _, .tok t => .tok t
  | _, .bot => .bot
  | _, .map f g => .map f (elimDirectLeftRec g)
  | _, .seq g1 g2 => .seq (elimDirectLeftRec g1) (elimDirectLeftRec g2)
  | _, .alt g1 g2 => .alt (elimDirectLeftRec g1) (elimDirectLeftRec g2)
  | _, .var i => .var i
  | _, .letIn g1 g2 => .letIn (elimDirectLeftRec g1) (elimDirectLeftRec g2)
  | _, .label lbl g => .label lbl (elimDirectLeftRec g)
  | _, .foldL step init b => .foldL step init (elimDirectLeftRec b)
  | _, .foldL1 step s b => .foldL1 step (elimDirectLeftRec s) (elimDirectLeftRec b)
  | _, .fixRec binds idx => elimDirectLeftRecFix (elimDirectLeftRecRecBinds binds) idx

/-- Bottom-up direct left-recursion elimination on mutually recursive bindings. -/
def elimDirectLeftRecRecBinds [Action arr] {fullCtx : List Type} :
    {recs : List Type} → RecBinds arr Tok Payload fullCtx recs → RecBinds arr Tok Payload fullCtx recs
  | _, .nil => .nil
  | _, .cons g rest => .cons (elimDirectLeftRec g) (elimDirectLeftRecRecBinds rest)
end

end ElimDirectLeftRec

-- ---------------------------------------------------------------------------
-- 2. Left-Factoring (Common Prefix Extraction, Well-Founded on `tokCount`)
-- ---------------------------------------------------------------------------

section LeftFactor
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

/-- Count of `.tok` nodes reachable without crossing binding/loop boundaries.
    Used as the well-founded termination measure for multi-token left-factoring. -/
def tokCount {ctx : List Type} : {α : Type} → Grammar arr Tok Payload ctx α → Nat
  | _, .tok _ => 1
  | _, .map _ g => tokCount g
  | _, .label _ g => tokCount g
  | _, .seq g1 g2 => tokCount g1 + tokCount g2
  | _, .alt g1 g2 => tokCount g1 + tokCount g2
  | _, _ => 0

/-- Existential decomposition of a branch starting with a leading token `tok t`:
    `map act (seq (tok t) tail)`. -/
inductive PeelLeadTok (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (ctx : List Type) (γ : Type) : Type 1 where
  | mk {β : Type} (t : Tok)
      (act : arr (Payload t × β) γ)
      (tail : Grammar arr Tok Payload ctx β) :
      PeelLeadTok arr Tok Payload ctx γ

/-- Single-level view of a grammar starting with a leading token `tok t`. -/
inductive LeadTokView (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (ctx : List Type) (γ : Type) : Type 1 where
  | bare (t : Tok) (f : arr (Payload t) γ)
  | withTail {β : Type} (t : Tok)
      (act : arr (Payload t × β) γ)
      (tail : Grammar arr Tok Payload ctx β)

/-- Peel a leading `.tok t` through `.map`, `.label`, and left-associated `.seq` chains. -/
def peelLeadTokView? [Action arr] {ctx : List Type} :
    {γ : Type} → Grammar arr Tok Payload ctx γ →
    Option (LeadTokView arr Tok Payload ctx γ)
  | _, .tok t => some (.bare t Action.actId)
  | _, .map f g =>
    match peelLeadTokView? g with
    | some (.bare t f1) => some (.bare t (Action.actComp f f1))
    | some (.withTail t act tail) => some (.withTail t (Action.actComp f act) tail)
    | none => none
  | _, .label _ g => peelLeadTokView? g
  | _, .seq g1 g2 =>
    match peelLeadTokView? g1 with
    | some (.bare t f1) =>
      some (.withTail t (Action.actPair (Action.actComp f1 Action.actFst) Action.actSnd) g2)
    | some (.withTail t act1 tail1) =>
      some (.withTail t (actAssocStep act1) (.seq tail1 g2))
    | none => none
  | _, .eps _ | _, .bot | _, .alt _ _ | _, .var _
  | _, .letIn _ _ | _, .foldL _ _ _ | _, .foldL1 _ _ _ | _, .fixRec _ _ => none

/-- Peel a leading `.tok t` into `map act (seq (tok t) tail)`.
    A bare `.tok t` peels with `.eps Action.actId` as its suffix so `tok a <|> (tok a <*> g)`
    factors cleanly. -/
def peelLeadTok? [Action arr] {ctx : List Type} {γ : Type}
    (g : Grammar arr Tok Payload ctx γ) : Option (PeelLeadTok arr Tok Payload ctx γ) :=
  match peelLeadTokView? g with
  | some (.bare t f) => some ⟨t, Action.actComp f Action.actFst, .eps Action.actId⟩
  | some (.withTail t act tail) => some ⟨t, act, tail⟩
  | none => none

theorem peelLeadTokView?_tokCount [Action arr] {ctx : List Type} :
    {γ : Type} → (g : Grammar arr Tok Payload ctx γ) →
    (∀ {t : Tok} {f : arr (Payload t) γ}, peelLeadTokView? g = some (.bare t f) → 0 < tokCount g) ∧
    (∀ {β : Type} {t : Tok} {act : arr (Payload t × β) γ} {tail : Grammar arr Tok Payload ctx β},
      peelLeadTokView? g = some (.withTail t act tail) → tokCount tail < tokCount g)
  | _, .tok _ => ⟨fun _ => by simp [tokCount], fun h => by simp [peelLeadTokView?] at h⟩
  | _, .map _ g => by
    have ⟨ihB, ihT⟩ := peelLeadTokView?_tokCount g
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [peelLeadTokView?] at h
      cases hp : peelLeadTokView? g with
      | none => simp [hp] at h
      | some v =>
        cases v with
        | bare _ _ => exact ihB hp
        | withTail _ _ _ => simp [hp] at h
    · simp only [peelLeadTokView?] at h
      cases hp : peelLeadTokView? g with
      | none => simp [hp] at h
      | some v =>
        cases v with
        | bare _ _ => simp [hp] at h
        | withTail t0 act0 tail0 =>
          simp only [hp, Option.some.injEq, LeadTokView.withTail.injEq] at h
          rcases h with ⟨rfl, _, _, hEq⟩; cases hEq
          exact ihT hp
  | _, .label _ g => peelLeadTokView?_tokCount g
  | _, .seq g1 g2 => by
    have ⟨ihB, ihT⟩ := peelLeadTokView?_tokCount g1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [peelLeadTokView?] at h
      cases hp : peelLeadTokView? g1 with
      | none => simp [hp] at h
      | some v => cases v <;> simp [hp] at h
    · simp only [peelLeadTokView?] at h
      cases hp : peelLeadTokView? g1 with
      | none => simp [hp] at h
      | some v =>
        cases v with
        | bare t0 f0 =>
          simp only [hp, Option.some.injEq, LeadTokView.withTail.injEq] at h
          rcases h with ⟨rfl, _, _, hEq⟩; cases hEq
          have hPos := ihB hp
          simp only [tokCount]; omega
        | withTail t0 act0 tail0 =>
          simp only [hp, Option.some.injEq, LeadTokView.withTail.injEq] at h
          rcases h with ⟨rfl, _, _, hEq⟩; cases hEq
          have hLt := ihT hp
          simp only [tokCount]; omega
  | _, .eps _ | _, .bot | _, .alt _ _ | _, .var _
  | _, .letIn _ _ | _, .foldL _ _ _ | _, .foldL1 _ _ _ | _, .fixRec _ _ =>
    ⟨fun h => by simp [peelLeadTokView?] at h, fun h => by simp [peelLeadTokView?] at h⟩

theorem peelLeadTok?_tokCount_lt [Action arr] {ctx : List Type}
    {γ : Type} (g : Grammar arr Tok Payload ctx γ)
    {β : Type} {t : Tok} {act : arr (Payload t × β) γ} {tail : Grammar arr Tok Payload ctx β}
    (h : peelLeadTok? g = some ⟨t, act, tail⟩) :
    tokCount tail < tokCount g := by
  have ⟨hB, hT⟩ := peelLeadTokView?_tokCount g
  unfold peelLeadTok? at h
  cases hp : peelLeadTokView? g with
  | none => simp [hp] at h
  | some v =>
    cases v with
    | bare t0 f0 =>
      simp only [hp, Option.some.injEq, PeelLeadTok.mk.injEq] at h
      rcases h with ⟨rfl, _, _, hEq⟩; cases hEq
      simp only [tokCount]
      exact hB hp
    | withTail t0 act0 tail0 =>
      simp only [hp, Option.some.injEq, PeelLeadTok.mk.injEq] at h
      rcases h with ⟨rfl, _, _, hEq⟩; cases hEq
      exact hT hp

/-- An entry in the left-factoring grouping table: either a single unfactored branch
    (kept verbatim if no sibling shares its leading token) or a factored group of ≥ 2
    branches sharing leading token `t`. -/
inductive FactoredEntry (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (ctx : List Type) (α : Type) : Type 1 where
  | single (orig : Grammar arr Tok Payload ctx α)
      (peeled : Option (PeelLeadTok arr Tok Payload ctx α))
  | factored {β : Type} (t : Tok)
      (act : arr (Payload t × β) α)
      (tail : Grammar arr Tok Payload ctx β)

/-- Token-count budget of a `FactoredEntry` (used to establish `tokCount tail < total`). -/
def entryBudget {ctx : List Type} {α : Type} :
    FactoredEntry arr Tok Payload ctx α → Nat
  | .single orig _ => tokCount orig
  | .factored _ _ tail => tokCount tail + 2

def listBudget {ctx : List Type} {α : Type} :
    List (FactoredEntry arr Tok Payload ctx α) → Nat
  | [] => 0
  | e :: es => entryBudget e + listBudget es

/-- Insert a branch `g` into the grouping list, merging into an existing entry if it
    shares the same leading token `t`. -/
def insertBranch [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (g : Grammar arr Tok Payload ctx α)
    (entries : List (FactoredEntry arr Tok Payload ctx α)) :
    List (FactoredEntry arr Tok Payload ctx α) :=
  match peelLeadTok? g with
  | none => entries ++ [.single g none]
  | some p =>
    let rec go : List (FactoredEntry arr Tok Payload ctx α) →
        List (FactoredEntry arr Tok Payload ctx α)
      | [] => [.single g (some p)]
      | .single orig (some ⟨t1, act1, tail1⟩) :: rest =>
        match p with
        | ⟨t2, act2, tail2⟩ =>
          if h : t1 = t2 then
            let act2' : arr (Payload t1 × _) α := h ▸ act2
            .factored t1 (Action.actCasePair act1 act2')
              (.alt (.map Action.actInl tail1) (.map Action.actInr tail2)) :: rest
          else
            .single orig (some ⟨t1, act1, tail1⟩) :: go rest
      | .factored t1 act1 tail1 :: rest =>
        match p with
        | ⟨t2, act2, tail2⟩ =>
          if h : t1 = t2 then
            let act2' : arr (Payload t1 × _) α := h ▸ act2
            .factored t1 (Action.actCasePair act1 act2')
              (.alt (.map Action.actInl tail1) (.map Action.actInr tail2)) :: rest
          else
            .factored t1 act1 tail1 :: go rest
      | .single orig none :: rest =>
        .single orig none :: go rest
    go entries

theorem entryBudget_peel_le [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (g : Grammar arr Tok Payload ctx α)
    (entries : List (FactoredEntry arr Tok Payload ctx α))
    (hInv : ∀ e ∈ entries, match e with
      | .single orig (some ⟨_, _, tail⟩) => tokCount tail < tokCount orig
      | _ => True) :
    listBudget (insertBranch g entries) ≤ listBudget entries + tokCount g ∧
    (∀ e ∈ insertBranch g entries, match e with
      | .single orig (some ⟨_, _, tail⟩) => tokCount tail < tokCount orig
      | _ => True) := by
  unfold insertBranch
  cases hp : peelLeadTok? g with
  | none =>
    have hApp : ∀ (es : List (FactoredEntry arr Tok Payload ctx α)),
        listBudget (es ++ [.single g none]) = listBudget es + tokCount g := by
      intro es; induction es with
      | nil => simp [listBudget, entryBudget]
      | cons e es ih => simp only [List.cons_append, listBudget, ih]; omega
    refine ⟨by rw [hApp]; exact Nat.le_refl _, fun e hm => ?_⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact hInv e h1
    · simp only [List.mem_singleton] at h2; subst h2; trivial
  | some p =>
    rcases p with ⟨t2, act2, tail2⟩
    have hLt2 : tokCount tail2 < tokCount g := peelLeadTok?_tokCount_lt g hp
    dsimp only
    induction entries with
    | nil =>
      refine ⟨by simp [insertBranch.go, listBudget, entryBudget], fun e hm => ?_⟩
      simp only [insertBranch.go, List.mem_singleton] at hm; subst hm
      exact hLt2
    | cons e rest ih =>
      have hInvHead := hInv e (List.Mem.head _)
      have hInvRest : ∀ e' ∈ rest, match e' with
          | .single orig (some ⟨_, _, tail⟩) => tokCount tail < tokCount orig
          | _ => True := fun e' hm => hInv e' (List.Mem.tail _ hm)
      have ⟨hRestBud, hRestInv⟩ := ih hInvRest
      cases e with
      | single orig opt =>
        cases opt with
        | none =>
          simp only [insertBranch.go, listBudget, entryBudget] at hRestBud ⊢
          refine ⟨by omega, fun e' hm => ?_⟩
          cases hm with
          | head => trivial
          | tail _ hin => exact hRestInv e' hin
        | some p1 =>
          rcases p1 with ⟨t1, act1, tail1⟩
          simp only [insertBranch.go]
          by_cases hEq : t1 = t2
          · simp only [hEq, ↓reduceDIte, listBudget, entryBudget, tokCount]
            dsimp only at hInvHead
            refine ⟨by omega, fun e' hm => ?_⟩
            cases hm with
            | head => trivial
            | tail _ hin => exact hInvRest e' hin
          · simp only [hEq, ↓reduceDIte, listBudget, entryBudget]
            refine ⟨by omega, fun e' hm => ?_⟩
            cases hm with
            | head => exact hInvHead
            | tail _ hin => exact hRestInv e' hin
      | factored t1 act1 tail1 =>
        simp only [insertBranch.go]
        by_cases hEq : t1 = t2
        · simp only [hEq, ↓reduceDIte, listBudget, entryBudget, tokCount]
          refine ⟨by omega, fun e' hm => ?_⟩
          cases hm with
          | head => trivial
          | tail _ hin => exact hInvRest e' hin
        · simp only [hEq, ↓reduceDIte, listBudget, entryBudget]
          refine ⟨by omega, fun e' hm => ?_⟩
          cases hm with
          | head => trivial
          | tail _ hin => exact hRestInv e' hin

/-- Flatten a top-level `.alt` tree (pushing `.map` / `.label` through `.alt`) into a
    list of branches so multi-way factored suffixes expose all shared prefixes. -/
def flattenAlts {ctx : List Type} :
    {α : Type} → Grammar arr Tok Payload ctx α → List (Grammar arr Tok Payload ctx α)
  | _, .alt g1 g2 => flattenAlts g1 ++ flattenAlts g2
  | _, .map f g => (flattenAlts g).map (.map f)
  | _, .label _ g => flattenAlts g
  | _, g => [g]

def listTokCount {ctx : List Type} {α : Type} :
    List (Grammar arr Tok Payload ctx α) → Nat
  | [] => 0
  | g :: gs => tokCount g + listTokCount gs

theorem listTokCount_append {ctx : List Type} {α : Type}
    (xs ys : List (Grammar arr Tok Payload ctx α)) :
    listTokCount (xs ++ ys) = listTokCount xs + listTokCount ys := by
  induction xs with
  | nil => simp [listTokCount]
  | cons x xs ih => simp only [List.cons_append, listTokCount, ih]; omega

theorem listTokCount_map_map {ctx : List Type} {α β : Type} (f : arr α β)
    (xs : List (Grammar arr Tok Payload ctx α)) :
    listTokCount (xs.map (.map f)) = listTokCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listTokCount, tokCount, ih]

theorem listTokCount_flattenAlts {ctx : List Type} :
    {α : Type} → (g : Grammar arr Tok Payload ctx α) →
    listTokCount (flattenAlts g) = tokCount g
  | _, .alt g1 g2 => by
    simp only [flattenAlts, listTokCount_append, tokCount,
      listTokCount_flattenAlts g1, listTokCount_flattenAlts g2]
  | _, .map f g => by
    simp only [flattenAlts, listTokCount_map_map, tokCount, listTokCount_flattenAlts g]
  | _, .label _ g => by
    simp only [flattenAlts, tokCount, listTokCount_flattenAlts g]
  | _, .eps _ | _, .tok _ | _, .bot | _, .seq _ _ | _, .var _ | _, .letIn _ _
  | _, .foldL _ _ _ | _, .foldL1 _ _ _ | _, .fixRec _ _ => by
    simp [flattenAlts, listTokCount]

/-- Group a list of branches into `FactoredEntry` items. -/
def groupBranches [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type} :
    List (Grammar arr Tok Payload ctx α) →
    List (FactoredEntry arr Tok Payload ctx α) →
    List (FactoredEntry arr Tok Payload ctx α)
  | [], acc => acc
  | g :: gs, acc => groupBranches gs (insertBranch g acc)

theorem groupBranches_budget [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (gs : List (Grammar arr Tok Payload ctx α))
    (acc : List (FactoredEntry arr Tok Payload ctx α))
    (hInv : ∀ e ∈ acc, match e with
      | .single orig (some ⟨_, _, tail⟩) => tokCount tail < tokCount orig
      | _ => True) :
    listBudget (groupBranches gs acc) ≤ listBudget acc + listTokCount gs := by
  induction gs generalizing acc with
  | nil => simp [groupBranches, listTokCount]
  | cons g gs ih =>
    simp only [groupBranches, listTokCount]
    have ⟨hBud, hInv'⟩ := entryBudget_peel_le g acc hInv
    have hRest := ih (insertBranch g acc) hInv'
    omega

theorem entryBudget_le_listBudget {ctx : List Type} {α : Type}
    {e : FactoredEntry arr Tok Payload ctx α}
    {es : List (FactoredEntry arr Tok Payload ctx α)}
    (hm : e ∈ es) : entryBudget e ≤ listBudget es := by
  induction es with
  | nil => cases hm
  | cons hd tl ih =>
    cases hm with
    | head => simp only [listBudget]; omega
    | tail _ hin => have := ih hin; simp only [listBudget]; omega

mutual
/-- Recursively left-factor an `.alt` tree, extracting arbitrary-length common leading
    token prefixes. Terminates well-foundedly on `tokCount g` (every factored group
    strictly reduces `tokCount` by at least 2). -/
def leftFactorAlt [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (g : Grammar arr Tok Payload ctx α) : Grammar arr Tok Payload ctx α :=
  let entries := groupBranches (flattenAlts g) []
  have hBud : listBudget entries ≤ tokCount g := by
    have h := groupBranches_budget (flattenAlts g) [] (fun _ hm => by cases hm)
    simp only [listBudget, Nat.zero_add, listTokCount_flattenAlts] at h
    exact h
  match renderFactoredEntries (tokCount g) entries (fun e hm => Nat.le_trans (entryBudget_le_listBudget hm) hBud) with
  | [] => .bot
  | x :: xs => combineAlts x xs
termination_by (tokCount g, 1, 0)

def renderFactoredEntries [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (bound : Nat) : (es : List (FactoredEntry arr Tok Payload ctx α)) →
    (∀ e ∈ es, entryBudget e ≤ bound) →
    List (Grammar arr Tok Payload ctx α)
  | [], _ => []
  | .single orig _ :: rest, hAll =>
    orig :: renderFactoredEntries bound rest (fun e hm => hAll e (List.Mem.tail _ hm))
  | .factored t act tail :: rest, hAll =>
    have _hTailLt : tokCount tail < bound := by
      have hE := hAll (.factored t act tail) (List.Mem.head _)
      simp only [entryBudget] at hE; omega
    let tail' := leftFactorAlt tail
    .map act (.seq (.tok t) tail') ::
      renderFactoredEntries bound rest (fun e hm => hAll e (List.Mem.tail _ hm))
termination_by es _ => (bound, 0, es.length)
end

mutual
/-- Bottom-up left-factoring pass across a `Grammar`. -/
def leftFactor [DecidableEq Tok] [Action arr] {ctx : List Type} :
    {α : Type} → Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx α
  | _, .eps v => .eps v
  | _, .tok t => .tok t
  | _, .bot => .bot
  | _, .map f g => .map f (leftFactor g)
  | _, .seq g1 g2 => .seq (leftFactor g1) (leftFactor g2)
  | _, .alt g1 g2 => leftFactorAlt (.alt (leftFactor g1) (leftFactor g2))
  | _, .var i => .var i
  | _, .letIn g1 g2 => .letIn (leftFactor g1) (leftFactor g2)
  | _, .label lbl g => .label lbl (leftFactor g)
  | _, .foldL step init b => .foldL step init (leftFactor b)
  | _, .foldL1 step s b => .foldL1 step (leftFactor s) (leftFactor b)
  | _, .fixRec binds idx => .fixRec (leftFactorRecBinds binds) idx

/-- Bottom-up left-factoring on mutually recursive bindings. -/
def leftFactorRecBinds [DecidableEq Tok] [Action arr] {fullCtx : List Type} :
    {recs : List Type} → RecBinds arr Tok Payload fullCtx recs → RecBinds arr Tok Payload fullCtx recs
  | _, .nil => .nil
  | _, .cons g rest => .cons (leftFactor g) (leftFactorRecBinds rest)
end

end LeftFactor

-- ---------------------------------------------------------------------------
-- 3. Nullable-Left Sequencing Unfolding
-- ---------------------------------------------------------------------------

section UnfoldNullableSeq
variable {arr : Type → Type → Type} {Tok : Type} {Payload : Tok → Type}

/-- Structural decomposition of an explicitly nullable grammar into either a pure `eps v`
    or a choice `nonEps <|> eps v`. -/
inductive EpsSplit (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (ctx : List Type) (α : Type) : Type 1 where
  | pureEps (v : arr Unit α)
  | altEps (nonEps : Grammar arr Tok Payload ctx α) (v : arr Unit α)

/-- Recognize an explicitly nullable left-hand grammar (`eps v`, `g <|> eps v`,
    `eps v <|> g`, or wrapped in `.map`/`.label`). -/
def splitEps? [Action arr] {ctx : List Type} :
    {α : Type} → Grammar arr Tok Payload ctx α → Option (EpsSplit arr Tok Payload ctx α)
  | _, .eps v => some (.pureEps v)
  | _, .alt a b =>
    match extractEps? a, extractEps? b with
    | some v, none => some (.altEps b v)
    | none, some v => some (.altEps a v)
    | _, _ => none
  | _, .map f g =>
    match splitEps? g with
    | some (.pureEps v) => some (.pureEps (Action.actComp f v))
    | some (.altEps g' v) => some (.altEps (.map f g') (Action.actComp f v))
    | none => none
  | _, .label _ g => splitEps? g
  | _, _ => none

/-- Unfold a single `.seq g1 g2` node when `g1` has an explicit `eps` branch. -/
def unfoldNullableSeqStep [Action arr] {ctx : List Type} {α β : Type}
    (g1 : Grammar arr Tok Payload ctx α) (g2 : Grammar arr Tok Payload ctx β) :
    Grammar arr Tok Payload ctx (α × β) :=
  match splitEps? g1 with
  | some (.pureEps v) => .map (actPairLeft v) g2
  | some (.altEps g1' v) => .alt (.seq g1' g2) (.map (actPairLeft v) g2)
  | none => .seq g1 g2

mutual
/-- Bottom-up nullable-left sequencing unfolding pass across a `Grammar`. -/
def unfoldNullableSeq [Action arr] {ctx : List Type} :
    {α : Type} → Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx α
  | _, .eps v => .eps v
  | _, .tok t => .tok t
  | _, .bot => .bot
  | _, .map f g => .map f (unfoldNullableSeq g)
  | _, .seq g1 g2 => unfoldNullableSeqStep (unfoldNullableSeq g1) (unfoldNullableSeq g2)
  | _, .alt g1 g2 => .alt (unfoldNullableSeq g1) (unfoldNullableSeq g2)
  | _, .var i => .var i
  | _, .letIn g1 g2 => .letIn (unfoldNullableSeq g1) (unfoldNullableSeq g2)
  | _, .label lbl g => .label lbl (unfoldNullableSeq g)
  | _, .foldL step init b => .foldL step init (unfoldNullableSeq b)
  | _, .foldL1 step s b => .foldL1 step (unfoldNullableSeq s) (unfoldNullableSeq b)
  | _, .fixRec binds idx => .fixRec (unfoldNullableSeqRecBinds binds) idx

/-- Bottom-up nullable-left sequencing unfolding on mutually recursive bindings. -/
def unfoldNullableSeqRecBinds [Action arr] {fullCtx : List Type} :
    {recs : List Type} → RecBinds arr Tok Payload fullCtx recs → RecBinds arr Tok Payload fullCtx recs
  | _, .nil => .nil
  | _, .cons g rest => .cons (unfoldNullableSeq g) (unfoldNullableSeqRecBinds rest)
end

end UnfoldNullableSeq

-- ---------------------------------------------------------------------------
-- 4. Combined Rewrite Pipeline
-- ---------------------------------------------------------------------------

/-- Apply all three verified semantics-preserving rewrites in canonical order:
    1. Direct left-recursion elimination (`elimDirectLeftRec`)
    2. Multi-token left-factoring (`leftFactor`)
    3. Nullable-left sequencing unfolding (`unfoldNullableSeq`) -/
def rewrite [DecidableEq Tok] [Action arr] {ctx : List Type} {α : Type}
    (g : Grammar arr Tok Payload ctx α) : Grammar arr Tok Payload ctx α :=
  unfoldNullableSeq (leftFactor (elimDirectLeftRec g))

/-- Rewrite a closed HOAS grammar before typechecking. -/
def rewriteHoas [DecidableEq Tok] [Action arr] {α : Type}
    (g : Hoas [] arr Tok Payload α) : Grammar arr Tok Payload [] α :=
  rewrite (Hoas.toGrammar g)

end Rewrite
end Lasp
