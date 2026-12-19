import Lasp.Action
import Lasp.Ctx
import Lasp.Grammar
import Lasp.Token
import Lasp.Typecheck
import Lasp.Types

/-!
# Lasp.DGNF

Strongly-typed Deterministic Greibach Normal Form (DGNF) IR and compositional
normalizer (`flap` §3, Fig. 4).

Key type-level strengthenings over Haskell `hasp`:
1. **Zero `unsafeCoerce`**: Every nonterminal table (`nts`) and tail-loop table
   (`loops`) is an `HList` indexed by exact type signatures `ntSig`, `loopSig`.
   `Idx ntSig α` guarantees statically that every referenced NT exists and
   produces type `α`.
2. **Placeholder-free closed IR**: `ClosedNTDef` and `ClosedLoopDef` omit
   `VarProd` completely, so `flap` Definition 2 invariant #1 (no unresolved
   placeholders) is enforced statically by Lean's type system.
-/

namespace Lasp

/-- Typed sequence of nonterminals, tail-loop calls, and semantic maps
    transforming an incoming value `α` into result `β`. -/
inductive NTSeq (ntSig loopSig : List Type) (arr : Type → Type → Type) :
    Type → Type → Type 1 where
  | nil  : NTSeq ntSig loopSig arr α α
  | cons : Idx ntSig x → NTSeq ntSig loopSig arr (α × x) β →
           NTSeq ntSig loopSig arr α β
  | map  : arr α β → NTSeq ntSig loopSig arr β γ →
           NTSeq ntSig loopSig arr α γ
  | loop : Idx loopSig α → NTSeq ntSig loopSig arr α β →
           NTSeq ntSig loopSig arr α β

namespace NTSeq

/-- Rename all NT and loop indices inside an `NTSeq`. -/
def rename (rNT : Ren ntSig ntSig') (rLoop : Ren loopSig loopSig') :
    NTSeq ntSig loopSig arr α β → NTSeq ntSig' loopSig' arr α β
  | .nil => .nil
  | .cons nid rest => .cons (rNT nid) (rename rNT rLoop rest)
  | .map f rest => .map f (rename rNT rLoop rest)
  | .loop lid rest => .loop (rLoop lid) (rename rNT rLoop rest)

/-- Append two `NTSeq`s, automatically fusing adjacent `map` steps. -/
def append [Action arr] :
    NTSeq ntSig loopSig arr α β → NTSeq ntSig loopSig arr β γ →
    NTSeq ntSig loopSig arr α γ
  | .nil, k => k
  | .cons nid rest, k => .cons nid (append rest k)
  | .map f .nil, .map g rest => .map (Action.actComp g f) rest
  | .map f rest, k => .map f (append rest k)
  | .loop lid rest, k => .loop lid (append rest k)

/-- If an `NTSeq` contains no nonterminal or loop calls, extract its pure action. -/
def extractPureMap [Action arr] : NTSeq ntSig loopSig arr α β → Option (arr α β)
  | .nil => some Action.actId
  | .map f rest => (fun g => Action.actComp g f) <$> extractPureMap rest
  | .cons _ _ => none
  | .loop _ _ => none

/-- Number of steps in an `NTSeq`. -/
def length : NTSeq ntSig loopSig arr α β → Nat
  | .nil => 0
  | .cons _ rest => rest.length + 1
  | .map _ rest => rest.length + 1
  | .loop _ rest => rest.length + 1

/-- True iff the `NTSeq` may inspect its incoming argument `α` (dead-payload analysis). -/
def usesInput [Action arr] : NTSeq ntSig loopSig arr α β → Bool
  | .nil => true
  | .cons _ rest => usesInput rest
  | .map f rest => Action.actUsesArg f && usesInput rest
  | .loop _ _ => true

end NTSeq

/-- A DGNF terminal production `n → tok seq`. -/
structure TermProd (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (r : Type) : Type 1 where
  tok : Tok
  seq : NTSeq ntSig loopSig arr (Payload tok) r

namespace TermProd

def rename (rNT : Ren ntSig ntSig') (rLoop : Ren loopSig loopSig')
    (p : TermProd ntSig loopSig arr Tok Payload r) :
    TermProd ntSig' loopSig' arr Tok Payload r :=
  ⟨p.tok, p.seq.rename rNT rLoop⟩

end TermProd

/-- Closed, placeholder-free DGNF nonterminal definition (`flap` Definition 2). -/
structure ClosedNTDef (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (r : Type) : Type 1 where
  label : Option String
  terms : List (TermProd ntSig loopSig arr Tok Payload r)
  eps   : Option (arr Unit r)

/-- Closed, placeholder-free O(1)-stack tail-loop nonterminal definition. -/
structure ClosedLoopDef (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (acc : Type) : Type 1 where
  label : Option String
  elem  : Type
  step  : arr (acc × elem) acc
  terms : List (TermProd ntSig loopSig arr Tok Payload elem)

/-- Complete closed DGNF grammar with exact dependent type tables (zero `unsafeCoerce`). -/
structure DGNF (arr : Type → Type → Type) (Tok : Type) (Payload : Tok → Type)
    (α : Type) : Type 1 where
  ntSig   : List Type
  loopSig : List Type
  start   : Idx ntSig α
  nts     : HList (ClosedNTDef ntSig loopSig arr Tok Payload) ntSig
  loops   : HList (ClosedLoopDef ntSig loopSig arr Tok Payload) loopSig

structure DGNFStats where
  ntCount   : Nat
  loopCount : Nat
  prodCount : Nat
  deriving BEq, DecidableEq, Repr

namespace DGNF

private def countNTs {ns ls : List Type} :
    {sig : List Type} → HList (ClosedNTDef ns ls arr Tok Payload) sig → Nat
  | [], .nil => 0
  | _ :: _, .cons d ds =>
    d.terms.length + (if d.eps.isSome then 1 else 0) + countNTs ds

private def countLoops {ns ls : List Type} :
    {sig : List Type} → HList (ClosedLoopDef ns ls arr Tok Payload) sig → Nat
  | [], .nil => 0
  | _ :: _, .cons d ds =>
    d.terms.length + 1 + countLoops ds

def stats (g : DGNF arr Tok Payload α) : DGNFStats :=
  { ntCount := g.ntSig.length
    loopCount := g.loopSig.length
    prodCount := countNTs g.nts + countLoops g.loops }

end DGNF

-- ---------------------------------------------------------------------------
-- Open IR (used exclusively during `normalize` before placeholder elimination)
-- ---------------------------------------------------------------------------

/-- Temporary placeholder production `n → α seq` used only inside `fixRec`
    normalization and statically eliminated before constructing `DGNF`. -/
structure VarProd (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (r : Type) : Type 1 where
  targetType : Type
  varId      : Idx ntSig targetType
  seq        : NTSeq ntSig loopSig arr targetType r

namespace VarProd

def rename (rNT : Ren ntSig ntSig') (rLoop : Ren loopSig loopSig')
    (vp : VarProd ntSig loopSig arr r) : VarProd ntSig' loopSig' arr r :=
  ⟨vp.targetType, rNT vp.varId, vp.seq.rename rNT rLoop⟩

end VarProd

structure OpenNTDef (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (r : Type) : Type 1 where
  label : Option String
  terms : List (TermProd ntSig loopSig arr Tok Payload r)
  vars  : List (VarProd ntSig loopSig arr r)
  eps   : Option (arr Unit r)

namespace OpenNTDef

def empty : OpenNTDef ntSig loopSig arr Tok Payload r :=
  ⟨none, [], [], none⟩

def rename (rNT : Ren ntSig ntSig') (rLoop : Ren loopSig loopSig')
    (d : OpenNTDef ntSig loopSig arr Tok Payload r) :
    OpenNTDef ntSig' loopSig' arr Tok Payload r :=
  { label := d.label
    terms := d.terms.map (TermProd.rename rNT rLoop)
    vars  := d.vars.map (VarProd.rename rNT rLoop)
    eps   := d.eps }

end OpenNTDef

structure OpenLoopDef (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) (acc : Type) : Type 1 where
  label : Option String
  elem  : Type
  step  : arr (acc × elem) acc
  terms : List (TermProd ntSig loopSig arr Tok Payload elem)
  vars  : List (VarProd ntSig loopSig arr elem)

namespace OpenLoopDef

def rename (rNT : Ren ntSig ntSig') (rLoop : Ren loopSig loopSig')
    (d : OpenLoopDef ntSig loopSig arr Tok Payload acc) :
    OpenLoopDef ntSig' loopSig' arr Tok Payload acc :=
  { label := d.label
    elem  := d.elem
    step  := d.step
    terms := d.terms.map (TermProd.rename rNT rLoop)
    vars  := d.vars.map (VarProd.rename rNT rLoop) }

end OpenLoopDef

/-- Open normalization state carrying growing signatures `ntSig`, `loopSig`. -/
structure OpenState (arr : Type → Type → Type) (Tok : Type) (Payload : Tok → Type) : Type 1 where
  ntSig   : List Type
  loopSig : List Type
  nts     : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig
  loops   : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig

/-- Result of a normalization step: updated `OpenState`, a context renaming from
    the old `ntSig` to the new `ntSig` (so callers can weaken existing IDs),
    and the returned value indexed by the new state's `ntSig`. -/
structure NormStep (arr : Type → Type → Type) (Tok : Type) (Payload : Tok → Type)
    (oldNtSig : List Type) (F : List Type → Type 1) : Type 1 where
  st  : OpenState arr Tok Payload
  ren : Ren oldNtSig st.ntSig
  val : F st.ntSig

/-- Environment binding during normalization (either a `let`-bound NT or a `fix` placeholder). -/
inductive EnvBind (ntSig : List Type) (α : Type) : Type 1 where
  | envFix : Idx ntSig α → EnvBind ntSig α
  | envLet : Idx ntSig α → EnvBind ntSig α

namespace EnvBind

def rename (r : Ren ntSig ntSig') : EnvBind ntSig α → EnvBind ntSig' α
  | .envFix i => .envFix (r i)
  | .envLet i => .envLet (r i)

end EnvBind

abbrev NormEnv (ntSig : List Type) (ctx : List Type) :=
  HList (EnvBind ntSig) ctx

namespace DGNFNorm

/-- Update a single entry in an `HList` at typed index `idx`. -/
def hupdate : Idx sig α → f α → HList f sig → HList f sig
  | .here, v, .cons _ rest => .cons v rest
  | .there i, v, .cons x rest => .cons x (hupdate i v rest)

/-- Allocate a fresh NT definition (prepending `α` to `st.ntSig` and weakening all existing refs). -/
def freshNT (st : OpenState arr Tok Payload)
    (defNT : OpenNTDef st.ntSig st.loopSig arr Tok Payload α) :
    NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α) :=
  let rNT : Ren st.ntSig (α :: st.ntSig) := Ren.weaken
  let rLoop : Ren st.loopSig st.loopSig := Ren.id
  let defNT' := defNT.rename rNT rLoop
  let nts' := HList.map (OpenNTDef.rename rNT rLoop) st.nts
  let loops' := HList.map (OpenLoopDef.rename rNT rLoop) st.loops
  let st' : OpenState arr Tok Payload :=
    { ntSig := α :: st.ntSig
      loopSig := st.loopSig
      nts := .cons defNT' nts'
      loops := loops' }
  ⟨st', rNT, .here⟩

/-- Allocate a fresh tail-loop definition (preserving `st.ntSig` definitionally!). -/
def freshLoop (st : OpenState arr Tok Payload)
    (defLoop : OpenLoopDef st.ntSig st.loopSig arr Tok Payload acc) :
    HList (OpenNTDef st.ntSig (acc :: st.loopSig) arr Tok Payload) st.ntSig ×
    HList (OpenLoopDef st.ntSig (acc :: st.loopSig) arr Tok Payload) (acc :: st.loopSig) :=
  let rNT : Ren st.ntSig st.ntSig := Ren.id
  let rLoop : Ren st.loopSig (acc :: st.loopSig) := Ren.weaken
  let defLoop' := defLoop.rename rNT rLoop
  let nts' := HList.map (OpenNTDef.rename rNT rLoop) st.nts
  let loops' := HList.map (OpenLoopDef.rename rNT rLoop) st.loops
  (nts', .cons defLoop' loops')

/-- Allocate fresh empty placeholders for all bindings in `recs`. -/
def allocPlaceholders (st : OpenState arr Tok Payload) :
    (recs : List Type) →
    NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs)
  | [] => ⟨st, Ren.id, .nil⟩
  | α :: rest =>
    let step1 := freshNT st (OpenNTDef.empty (r := α))
    let step2 := allocPlaceholders step1.st rest
    let id1 : Idx step2.st.ntSig α := step2.ren step1.val
    ⟨step2.st, Ren.comp step2.ren step1.ren, .cons id1 step2.val⟩

def collectIds : HList (Idx sig) recs → List Nat
  | .nil => []
  | .cons i rest => i.toNat :: collectIds rest

def toFixEnv : HList (Idx sig) recs → HList (EnvBind sig) recs
  | .nil => .nil
  | .cons i rest => .cons (.envFix i) (toFixEnv rest)

def copyRecDefs {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig) :
    {recs : List Type} →
    HList (Idx ntSig) recs →
    HList (Idx ntSig) recs →
    HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig
  | [], .nil, .nil => nts
  | _ :: _, .cons alpha alphas, .cons bodyId bodyIds =>
    let bodyDef := HList.lookup bodyId nts
    copyRecDefs (hupdate alpha bodyDef nts) alphas bodyIds

/-- Unfold the leading nullable steps of a continuation `s : NTSeq ... x r` given an
    ε-value `e : arr Unit x` for the prefix, producing head-position `(terms, vars, eps)`.
    Powers both full LL(1) nullable-left `.seq` and placeholder elimination `expandVars`. -/
def expandNullSeq [Action arr] {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig) :
    {x r : Type} → arr Unit x → NTSeq ntSig loopSig arr x r →
    List (TermProd ntSig loopSig arr Tok Payload r) ×
    List (VarProd ntSig loopSig arr r) ×
    Option (arr Unit r)
  | _, _, e, .nil => ([], [], some e)
  | _, _, e, .map f rest => expandNullSeq nts loops (Action.actComp f e) rest
  | _, _, e, .cons nid rest =>
      let d := HList.lookup nid nts
      let pairSfx := NTSeq.map (Action.actPair (Action.actConst e) Action.actId) rest
      let ts := d.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq pairSfx⟩
      let vs := d.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq pairSfx⟩
      match d.eps with
      | none => (ts, vs, none)
      | some e2 =>
          let (ts2, vs2, eps2) := expandNullSeq nts loops (Action.actPair e e2) rest
          (ts ++ ts2, vs ++ vs2, eps2)
  | _, _, e, .loop lid rest =>
      let d := HList.lookup lid loops
      let stepSfx := NTSeq.map
        (Action.actComp d.step (Action.actPair (Action.actConst e) Action.actId))
        (.loop lid rest)
      let ts := d.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq stepSfx⟩
      let vs := d.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq stepSfx⟩
      let (ts2, vs2, eps2) := expandNullSeq nts loops e rest
      (ts ++ ts2, vs ++ vs2, eps2)

/-- Expand and eliminate every `VarProd` whose target `varId.toNat` is in `boundIds`. -/
def expandVars [Action arr]
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (boundIds : List Nat) :
    List (VarProd ntSig loopSig arr r) →
    List (TermProd ntSig loopSig arr Tok Payload r) ×
    List (VarProd ntSig loopSig arr r) ×
    Option (arr Unit r)
  | [] => ([], [], none)
  | vp :: rest =>
    let (accT, accV, accE) := expandVars nts loops boundIds rest
    if !boundIds.contains vp.varId.toNat then
      (accT, vp :: accV, accE)
    else
      let alphaDef := HList.lookup vp.varId nts
      let newTerms := alphaDef.terms.map fun tp =>
        ⟨tp.tok, NTSeq.append tp.seq vp.seq⟩
      let newVars := alphaDef.vars.map fun av =>
        ⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩
      let (nullTerms, nullVars, newEps) :=
        match alphaDef.eps with
        | none => ([], [], none)
        | some epsAct => expandNullSeq nts loops epsAct vp.seq
      let mergedEps := newEps.orElse (fun _ => accE)
      (newTerms ++ nullTerms ++ accT, newVars ++ nullVars ++ accV, mergedEps)

def substNTDef [Action arr]
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (boundIds : List Nat)
    (d : OpenNTDef ntSig loopSig arr Tok Payload r) :
    OpenNTDef ntSig loopSig arr Tok Payload r :=
  let (extraTerms, keptVars, extraEps) := expandVars nts loops boundIds d.vars
  let inheritedLabel :=
    match d.label, d.terms, d.vars with
    | none, [], [vp] =>
      if boundIds.contains vp.varId.toNat then
        (HList.lookup vp.varId nts).label
      else
        none
    | _, _, _ => d.label
  { label := inheritedLabel
    terms := d.terms ++ extraTerms
    vars  := keptVars
    eps   := d.eps.orElse (fun _ => extraEps) }

def substLoopDef [Action arr]
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (boundIds : List Nat)
    (d : OpenLoopDef ntSig loopSig arr Tok Payload acc) :
    OpenLoopDef ntSig loopSig arr Tok Payload acc :=
  let (extraTerms, keptVars, _) := expandVars nts loops boundIds d.vars
  { d with terms := d.terms ++ extraTerms, vars := keptVars }

/-- Right-to-left (oldest-to-newest) substitution over `nts`, ensuring that whenever
    `expandNullSeq` unfolds a `.cons target` in `vp.seq`, `target` (which has strictly
    larger `Idx.toNat`) has already had all `boundIds` eliminated. -/
def elimNTsAux [Action arr] {fullSig loopSig : List Type} (boundIds : List Nat)
    (loops : HList (OpenLoopDef fullSig loopSig arr Tok Payload) loopSig)
    (cur : HList (OpenNTDef fullSig loopSig arr Tok Payload) fullSig) :
    {sub : List Type} → Ren sub fullSig →
    HList (OpenNTDef fullSig loopSig arr Tok Payload) fullSig
  | [], _ => cur
  | _ :: _, f =>
    let cur' := elimNTsAux boundIds loops cur (fun i => f (.there i))
    let nid := f .here
    let d := HList.lookup nid cur'
    hupdate nid (substNTDef cur' loops boundIds d) cur'

def eliminatePlaceholders [Action arr] {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (boundIds : List Nat) :
    HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig ×
    HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig :=
  let nts' := elimNTsAux boundIds loops nts Ren.id
  let loops' := HList.map (substLoopDef nts' loops boundIds) loops
  (nts', loops')

/-- Combine `d1` and `d2` (for `n2`) into the `OpenNTDef` for `seq g1 g2`, including
    `d2`'s productions paired with `e1 ()` whenever `d1.eps = some e1` (full LL(1)). -/
def mkSeqDef [Action arr] {ntSig loopSig : List Type} {α β : Type}
    (d1 : OpenNTDef ntSig loopSig arr Tok Payload α)
    (n2 : Idx ntSig β)
    (d2 : OpenNTDef ntSig loopSig arr Tok Payload β) :
    OpenNTDef ntSig loopSig arr Tok Payload (α × β) :=
  let seqTerms := d1.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.cons n2 .nil)⟩
  let seqVars := d1.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.cons n2 .nil)⟩
  match d1.eps with
  | none => ⟨d1.label, seqTerms, seqVars, none⟩
  | some e1 =>
      let pairAct : arr β (α × β) := Action.actPair (Action.actConst e1) Action.actId
      let epsTerms := d2.terms.map fun tp => ⟨tp.tok, NTSeq.append tp.seq (.map pairAct .nil)⟩
      let epsVars := d2.vars.map fun vp => ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map pairAct .nil)⟩
      let seqEps := d2.eps.map (Action.actPair e1)
      ⟨d1.label, seqTerms ++ epsTerms, seqVars ++ epsVars, seqEps⟩

mutual
/-- Compositional DGNF normalization (`flap` Fig. 4, extended to full unrestricted LL(1)). -/
def norm [DecidableEq Tok] [Action arr]
    (st : OpenState arr Tok Payload)
    {ctx : List Type} (env : NormEnv st.ntSig ctx) :
    {α : Type} → AnnGrammar arr Tok Payload ctx α →
    NormStep arr Tok Payload st.ntSig (fun sig => Idx sig α)
  | _, .eps _ v =>
    freshNT st ⟨none, [], [], some v⟩
  | _, .tok _ c =>
    freshNT st ⟨none, [⟨c, .nil⟩], [], none⟩
  | _, .bot _ =>
    freshNT st OpenNTDef.empty
  | _, .map _ f g =>
    let s1 := norm st env g
    let d1 := HList.lookup s1.val s1.st.nts
    let mappedTerms := d1.terms.map fun tp =>
      ⟨tp.tok, NTSeq.append tp.seq (.map f .nil)⟩
    let mappedVars := d1.vars.map fun vp =>
      ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map f .nil)⟩
    let s2 := freshNT s1.st
      ⟨d1.label, mappedTerms, mappedVars, d1.eps.map (Action.actComp f)⟩
    ⟨s2.st, Ren.comp s2.ren s1.ren, s2.val⟩
  | _, .seq _ g1 g2 =>
    if Tp.isEmptyType g1.tp || Tp.isEmptyType g2.tp then
      freshNT st OpenNTDef.empty
    else
      let s1 := norm st env g1
      let env1 := HList.map (EnvBind.rename s1.ren) env
      let s2 := norm s1.st env1 g2
      let n1 : Idx s2.st.ntSig _ := s2.ren s1.val
      let n2 : Idx s2.st.ntSig _ := s2.val
      let d1 := HList.lookup n1 s2.st.nts
      let d2 := HList.lookup n2 s2.st.nts
      let s3 := freshNT s2.st (mkSeqDef d1 n2 d2)
      ⟨s3.st, Ren.comp s3.ren (Ren.comp s2.ren s1.ren), s3.val⟩
  | _, .alt _ g1 g2 =>
    let s1 := norm st env g1
    let env1 := HList.map (EnvBind.rename s1.ren) env
    let s2 := norm s1.st env1 g2
    let n1 : Idx s2.st.ntSig _ := s2.ren s1.val
    let n2 : Idx s2.st.ntSig _ := s2.val
    let d1 := HList.lookup n1 s2.st.nts
    let d2 := HList.lookup n2 s2.st.nts
    let s3 := freshNT s2.st
      ⟨none, d1.terms ++ d2.terms, d1.vars ++ d2.vars, d1.eps.orElse (fun _ => d2.eps)⟩
    ⟨s3.st, Ren.comp s3.ren (Ren.comp s2.ren s1.ren), s3.val⟩
  | _, .var _ idx =>
    match HList.lookup idx env with
    | .envLet nid => ⟨st, Ren.id, nid⟩
    | .envFix alpha =>
      freshNT st ⟨none, [], [⟨_, alpha, .nil⟩], none⟩
  | _, .letIn _ g body =>
    let s1 := norm st env g
    let env1 : NormEnv s1.st.ntSig (_ :: ctx) :=
      .cons (.envLet s1.val) (HList.map (EnvBind.rename s1.ren) env)
    let s2 := norm s1.st env1 body
    ⟨s2.st, Ren.comp s2.ren s1.ren, s2.val⟩
  | _, .label _ lbl g =>
    let s1 := norm st env g
    let d1 := HList.lookup s1.val s1.st.nts
    let s2 := freshNT s1.st { d1 with label := some lbl }
    ⟨s2.st, Ren.comp s2.ren s1.ren, s2.val⟩
  | _, .foldL _ step initVal body =>
    if Tp.isEmptyType body.tp then
      freshNT st ⟨none, [], [], some initVal⟩
    else
      let s1 := norm st env body
      let bd := HList.lookup s1.val s1.st.nts
      let (ntsL, loopsL) := freshLoop s1.st ⟨bd.label, _, step, bd.terms, bd.vars⟩
      let stL : OpenState arr Tok Payload :=
        ⟨s1.st.ntSig, _ :: s1.st.loopSig, ntsL, loopsL⟩
      let bd' := HList.lookup s1.val ntsL
      let lid : Idx (_ :: s1.st.loopSig) _ := .here
      let firstStep := Action.actComp step (Action.actPair (Action.actConst initVal) Action.actId)
      let wrapT := bd'.terms.map fun tp =>
        ⟨tp.tok, NTSeq.append tp.seq (.map firstStep (.loop lid .nil))⟩
      let wrapV := bd'.vars.map fun vp =>
        ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.map firstStep (.loop lid .nil))⟩
      let s2 := freshNT stL ⟨bd'.label, wrapT, wrapV, some initVal⟩
      ⟨s2.st, Ren.comp s2.ren s1.ren, s2.val⟩
  | _, .foldL1 _ step seed body =>
    if Tp.isEmptyType seed.tp then
      freshNT st OpenNTDef.empty
    else if Tp.isEmptyType body.tp then
      norm st env seed
    else
      let s1 := norm st env seed
      let env1 := HList.map (EnvBind.rename s1.ren) env
      let s2 := norm s1.st env1 body
      let seedId := s2.ren s1.val
      let bodyId := s2.val
      let bd := HList.lookup bodyId s2.st.nts
      let (ntsL, loopsL) := freshLoop s2.st ⟨bd.label, _, step, bd.terms, bd.vars⟩
      let stL : OpenState arr Tok Payload :=
        ⟨s2.st.ntSig, _ :: s2.st.loopSig, ntsL, loopsL⟩
      let sd' := HList.lookup seedId ntsL
      let lid : Idx (_ :: s2.st.loopSig) _ := .here
      let wrapT := sd'.terms.map fun tp =>
        ⟨tp.tok, NTSeq.append tp.seq (.loop lid .nil)⟩
      let wrapV := sd'.vars.map fun vp =>
        ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.loop lid .nil)⟩
      let s3 := freshNT stL ⟨sd'.label, wrapT, wrapV, none⟩
      ⟨s3.st, Ren.comp s3.ren (Ren.comp s2.ren s1.ren), s3.val⟩
  | _, .fixRec (recs := recs) _ binds idx =>
    -- 1. Allocate fresh placeholders α_1..α_k
    let sP := allocPlaceholders st recs
    let recEnv : NormEnv sP.st.ntSig (recs ++ ctx) :=
      HList.append (toFixEnv sP.val) (HList.map (EnvBind.rename sP.ren) env)
    -- 2. Normalize all mutually recursive bodies
    let sB := normRecBinds sP.st recEnv binds
    let alphas : HList (Idx sB.st.ntSig) recs := HList.map sB.ren sP.val
    let alphaIds := collectIds alphas
    -- 3. Copy body productions into α_i (preserves ntSig definitionally!)
    let ntsCopied := copyRecDefs sB.st.nts alphas sB.val
    -- 4. Eliminate all head occurrences of α_1..α_k across the grammar
    let (ntsElim, loopsElim) := eliminatePlaceholders ntsCopied sB.st.loops alphaIds
    let stElim : OpenState arr Tok Payload :=
      ⟨sB.st.ntSig, sB.st.loopSig, ntsElim, loopsElim⟩
    let resId : Idx sB.st.ntSig _ := HList.lookup idx alphas
    ⟨stElim, Ren.comp sB.ren sP.ren, resId⟩

def normRecBinds [DecidableEq Tok] [Action arr]
    (st : OpenState arr Tok Payload)
    {fullCtx : List Type} (env : NormEnv st.ntSig fullCtx) :
    {recs : List Type} → AnnRecBinds arr Tok Payload fullCtx recs →
    NormStep arr Tok Payload st.ntSig (fun sig => HList (Idx sig) recs)
  | [], .nil => ⟨st, Ren.id, .nil⟩
  | _ :: _, .cons g rest =>
    let s1 := norm st env g
    let env1 := HList.map (EnvBind.rename s1.ren) env
    let s2 := normRecBinds s1.st env1 rest
    let id1 := s2.ren s1.val
    ⟨s2.st, Ren.comp s2.ren s1.ren, .cons id1 s2.val⟩
end

def closeNTs {ntSig loopSig : List Type} :
    {sig : List Type} →
    HList (OpenNTDef ntSig loopSig arr Tok Payload) sig →
    HList (ClosedNTDef ntSig loopSig arr Tok Payload) sig
  | [], .nil => .nil
  | _ :: _, .cons d ds => .cons ⟨d.label, d.terms, d.eps⟩ (closeNTs ds)

def closeLoops {ntSig loopSig : List Type} :
    {sig : List Type} →
    HList (OpenLoopDef ntSig loopSig arr Tok Payload) sig →
    HList (ClosedLoopDef ntSig loopSig arr Tok Payload) sig
  | [], .nil => .nil
  | _ :: _, .cons d ds => .cons ⟨d.label, d.elem, d.step, d.terms⟩ (closeLoops ds)

/-- Normalize a closed, typechecked grammar into a statically placeholder-free `DGNF`.
    Total: `norm_no_leftover_vars` proves every `vars` list in `res.st` is empty. -/
def normalize [DecidableEq Tok] [Action arr]
    (cg : CheckedGrammar arr Tok Payload α) :
    DGNF arr Tok Payload α :=
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := norm initSt .nil cg.ann
  { ntSig := res.st.ntSig
    loopSig := res.st.loopSig
    start := res.val
    nts := closeNTs res.st.nts
    loops := closeLoops res.st.loops }

end DGNFNorm

-- ---------------------------------------------------------------------------
-- Formal DGNF Invariant Validator (`flap` Definition 2)
-- ---------------------------------------------------------------------------

inductive DGNFViolation where
  | duplicateHeadToken (owner : Nat) (tokName : String)
  | unguardedEpsilon (owner : Nat) (tokName : String)
  deriving BEq, DecidableEq, Repr

namespace DGNF

def ntFirst [DecidableEq Tok] {ns ls : List Type}
    (nts : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (nid : Idx ns r) : TokSet Tok :=
  (HList.lookup nid nts).terms.foldr (fun tp acc => TokSet.insert tp.tok acc) []

def ntNullable {ns ls : List Type}
    (nts : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (nid : Idx ns r) : Bool :=
  (HList.lookup nid nts).eps.isSome

def loopFirst [DecidableEq Tok] {ns ls : List Type}
    (loops : HList (ClosedLoopDef ns ls arr Tok Payload) ls)
    (lid : Idx ls acc) : TokSet Tok :=
  (HList.lookup lid loops).terms.foldr (fun tp acc => TokSet.insert tp.tok acc) []

def seqFirst [DecidableEq Tok] {ns ls : List Type}
    (nts : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (loops : HList (ClosedLoopDef ns ls arr Tok Payload) ls) :
    NTSeq ns ls arr x y → TokSet Tok
  | .nil => []
  | .map _ rest => seqFirst nts loops rest
  | .cons nid rest =>
    let f := ntFirst nts nid
    if ntNullable nts nid then TokSet.union f (seqFirst nts loops rest) else f
  | .loop lid rest =>
    TokSet.union (loopFirst loops lid) (seqFirst nts loops rest)

def checkSeqGuarded [DecidableEq Tok] [TokenName Tok] {ns ls : List Type}
    (nts : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (loops : HList (ClosedLoopDef ns ls arr Tok Payload) ls)
    (owner : Nat) : NTSeq ns ls arr x y → List DGNFViolation
  | .nil => []
  | .map _ rest => checkSeqGuarded nts loops owner rest
  | .cons nid rest =>
    let here :=
      if ntNullable nts nid then
        let ov := TokSet.inter (ntFirst nts nid) (seqFirst nts loops rest)
        ov.map (fun t => .unguardedEpsilon owner (TokenName.tokenName t))
      else []
    here ++ checkSeqGuarded nts loops owner rest
  | .loop lid rest =>
    let ov := TokSet.inter (loopFirst loops lid) (seqFirst nts loops rest)
    let here := ov.map (fun t => .unguardedEpsilon owner (TokenName.tokenName t))
    here ++ checkSeqGuarded nts loops owner rest

def checkDistinct [DecidableEq Tok] [TokenName Tok] {ns ls : List Type}
    (owner : Nat) (seen : TokSet Tok) :
    List (TermProd ns ls arr Tok Payload r) → List DGNFViolation
  | [] => []
  | tp :: ps =>
    if seen.contains tp.tok then
      .duplicateHeadToken owner (TokenName.tokenName tp.tok) :: checkDistinct owner seen ps
    else
      checkDistinct owner (tp.tok :: seen) ps

def validateNTs [DecidableEq Tok] [TokenName Tok] {ns ls : List Type}
    (allNTs : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (allLoops : HList (ClosedLoopDef ns ls arr Tok Payload) ls)
    (idx : Nat) :
    {sig : List Type} → HList (ClosedNTDef ns ls arr Tok Payload) sig →
    List DGNFViolation
  | [], .nil => []
  | _ :: _, .cons d ds =>
    checkDistinct idx [] d.terms ++
    (d.terms.flatMap (fun tp => checkSeqGuarded allNTs allLoops idx tp.seq)) ++
    validateNTs allNTs allLoops (idx + 1) ds

def validateLoops [DecidableEq Tok] [TokenName Tok] {ns ls : List Type}
    (allNTs : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (allLoops : HList (ClosedLoopDef ns ls arr Tok Payload) ls)
    (idx : Nat) :
    {sig : List Type} → HList (ClosedLoopDef ns ls arr Tok Payload) sig →
    List DGNFViolation
  | [], .nil => []
  | _ :: _, .cons d ds =>
    checkDistinct idx [] d.terms ++
    (d.terms.flatMap (fun tp => checkSeqGuarded allNTs allLoops idx tp.seq)) ++
    validateLoops allNTs allLoops (idx + 1) ds

/-- Verify all formal invariants of a closed DGNF grammar (`flap` Definition 2):
    1. No placeholders remain (guaranteed statically by `ClosedNTDef`/`ClosedLoopDef`).
    2. Strictly distinct head tokens per NT and loop (determinism).
    3. Guarded ε-productions in every production sequence. -/
def validate [DecidableEq Tok] [TokenName Tok] (g : DGNF arr Tok Payload α) :
    List DGNFViolation :=
  validateNTs g.nts g.loops 0 g.nts ++ validateLoops g.nts g.loops 0 g.loops

-- ---------------------------------------------------------------------------
-- Unstaged DGNF Interpreter (`flap` Fig. 8, zero `unsafeCoerce`)
-- ---------------------------------------------------------------------------

/-- Execute a closed DGNF grammar on a token list (zero-fuel well-founded recursion). -/
def interp [DecidableEq Tok]
    (g : DGNF (fun a b => a → b) Tok Payload α)
    (tokens : List (TokenVal Tok Payload)) :
    Option (α × List (TokenVal Tok Payload)) :=
  (parseNT g.start tokens).map (·.val)
where
  findTerm {r : Type} (actual : TokenVal Tok Payload) :
      List (TermProd g.ntSig g.loopSig (fun a b => a → b) Tok Payload r) →
      Option { tp : TermProd g.ntSig g.loopSig (fun a b => a → b) Tok Payload r // tp.tok = actual.1 }
    | [] => none
    | tp :: ps =>
      if h : tp.tok = actual.1 then some ⟨tp, h⟩ else findTerm actual ps

  parseNT {r : Type} (nid : Idx g.ntSig r) (stream : List (TokenVal Tok Payload)) :
      Option { res : r × List (TokenVal Tok Payload) // res.2.length ≤ stream.length } :=
    let d := HList.lookup nid g.nts
    match stream with
    | [] => d.eps.map fun epsFn => ⟨(epsFn (), []), Nat.le_refl _⟩
    | tokVal :: rest =>
      match findTerm tokVal d.terms with
      | some ⟨tp, h⟩ =>
        (runSeq tp.seq (h ▸ tokVal.2) rest).map fun ⟨res, hLe⟩ =>
          ⟨res, Nat.le_succ_of_le hLe⟩
      | none =>
        d.eps.map fun epsFn => ⟨(epsFn (), tokVal :: rest), Nat.le_refl _⟩
  termination_by (stream.length, 0, 0)

  parseLoop {acc : Type} (lid : Idx g.loopSig acc) (cur : acc)
      (stream : List (TokenVal Tok Payload)) :
      Option { res : acc × List (TokenVal Tok Payload) // res.2.length ≤ stream.length } :=
    let d := HList.lookup lid g.loops
    match stream with
    | [] => some ⟨(cur, []), Nat.le_refl _⟩
    | tokVal :: rest =>
      match findTerm tokVal d.terms with
      | none => some ⟨(cur, tokVal :: rest), Nat.le_refl _⟩
      | some ⟨tp, h⟩ =>
        match runSeq tp.seq (h ▸ tokVal.2) rest with
        | none => none
        | some ⟨(item, stream'), hLe⟩ =>
          (parseLoop lid (d.step (cur, item)) stream').map fun ⟨res, hLe2⟩ =>
            ⟨res, Nat.le_trans hLe2 (Nat.le_succ_of_le hLe)⟩
  termination_by (stream.length, 0, 0)
  decreasing_by
    · simp_wf; exact Prod.Lex.left _ _ (by simp)
    · simp_wf; exact Prod.Lex.left _ _ (Nat.lt_succ_of_le hLe)

  runSeq {x r : Type} :
      (seq : NTSeq g.ntSig g.loopSig (fun a b => a → b) x r) → x →
      (s : List (TokenVal Tok Payload)) →
      Option { res : r × List (TokenVal Tok Payload) // res.2.length ≤ s.length }
    | .nil, v, s => some ⟨(v, s), Nat.le_refl _⟩
    | .cons nid rest, v, s =>
      match parseNT nid s with
      | none => none
      | some ⟨(xVal, s'), hLe⟩ =>
        (runSeq rest (v, xVal) s').map fun ⟨res, hLe2⟩ =>
          ⟨res, Nat.le_trans hLe2 hLe⟩
    | .map fn rest, v, s =>
      runSeq rest (fn v) s
    | .loop lid rest, v, s =>
      match parseLoop lid v s with
      | none => none
      | some ⟨(v', s'), hLe⟩ =>
        (runSeq rest v' s').map fun ⟨res, hLe2⟩ =>
          ⟨res, Nat.le_trans hLe2 hLe⟩
  termination_by seq _ s => (s.length, 1, seq.length)
  decreasing_by
    · simp_wf; exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    · simp_wf
      dsimp only at hLe
      by_cases hLt : s'.length < s.length
      · exact Prod.Lex.left _ _ hLt
      · have hEq : s'.length = s.length := by omega
        rw [hEq]
        exact Prod.Lex.right _ (Prod.Lex.right _ (by simp [NTSeq.length]))
    · simp_wf; exact Prod.Lex.right _ (Prod.Lex.right _ (by simp [NTSeq.length]))
    · simp_wf; exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    · simp_wf
      dsimp only at hLe
      by_cases hLt : s'.length < s.length
      · exact Prod.Lex.left _ _ hLt
      · have hEq : s'.length = s.length := by omega
        rw [hEq]
        exact Prod.Lex.right _ (Prod.Lex.right _ (by simp [NTSeq.length]))

end DGNF
end Lasp
