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

/-- Expand and eliminate every `VarProd` whose target `varId.toNat` is in `boundIds`. -/
def expandVars [Action arr]
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (boundIds : List Nat) :
    List (VarProd ntSig loopSig arr r) →
    List (TermProd ntSig loopSig arr Tok Payload r) ×
    List (VarProd ntSig loopSig arr r) ×
    Option (arr Unit r)
  | [] => ([], [], none)
  | vp :: rest =>
    let (accT, accV, accE) := expandVars nts boundIds rest
    if !boundIds.contains vp.varId.toNat then
      (accT, vp :: accV, accE)
    else
      let alphaDef := HList.lookup vp.varId nts
      let newTerms := alphaDef.terms.map fun tp =>
        ⟨tp.tok, NTSeq.append tp.seq vp.seq⟩
      let newVars := alphaDef.vars.map fun av =>
        ⟨av.targetType, av.varId, NTSeq.append av.seq vp.seq⟩
      let newEps :=
        match alphaDef.eps with
        | none => none
        | some epsAct =>
          match vp.seq.extractPureMap with
          | some f => some (Action.actComp f epsAct)
          | none => none -- unreachable on well-typed grammars (separability)
      let mergedEps := newEps.orElse (fun _ => accE)
      (newTerms ++ accT, newVars ++ accV, mergedEps)

def substNTDef [Action arr]
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (boundIds : List Nat)
    (d : OpenNTDef ntSig loopSig arr Tok Payload r) :
    OpenNTDef ntSig loopSig arr Tok Payload r :=
  let (extraTerms, keptVars, extraEps) := expandVars nts boundIds d.vars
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
    (boundIds : List Nat)
    (d : OpenLoopDef ntSig loopSig arr Tok Payload acc) :
    OpenLoopDef ntSig loopSig arr Tok Payload acc :=
  let (extraTerms, keptVars, _) := expandVars nts boundIds d.vars
  { d with terms := d.terms ++ extraTerms, vars := keptVars }

def eliminatePlaceholders [Action arr] {ntSig loopSig : List Type}
    (nts : HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig)
    (loops : HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig)
    (boundIds : List Nat) :
    HList (OpenNTDef ntSig loopSig arr Tok Payload) ntSig ×
    HList (OpenLoopDef ntSig loopSig arr Tok Payload) loopSig :=
  let nts' := HList.map (substNTDef nts boundIds) nts
  let loops' := HList.map (substLoopDef nts boundIds) loops
  (nts', loops')

mutual
/-- Compositional DGNF normalization (`flap` Fig. 4) preserving full dependent typing. -/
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
      let seqTerms := d1.terms.map fun tp =>
        ⟨tp.tok, NTSeq.append tp.seq (.cons n2 .nil)⟩
      let seqVars := d1.vars.map fun vp =>
        ⟨vp.targetType, vp.varId, NTSeq.append vp.seq (.cons n2 .nil)⟩
      let s3 := freshNT s2.st ⟨d1.label, seqTerms, seqVars, none⟩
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

/-- Errors that could occur if closing an ill-typed open state (unreachable after `typecheck`). -/
inductive DGNFError where
  | leftoverPlaceholder (ntIndex : Nat)
  deriving BEq, DecidableEq, Repr

private def closeNTs {ntSig loopSig : List Type} :
    {sig : List Type} →
    HList (OpenNTDef ntSig loopSig arr Tok Payload) sig →
    Except DGNFError (HList (ClosedNTDef ntSig loopSig arr Tok Payload) sig)
  | [], .nil => .ok .nil
  | _ :: _, .cons d ds => do
    if !d.vars.isEmpty then
      .error (.leftoverPlaceholder 0)
    else
      let rest ← closeNTs ds
      .ok (.cons ⟨d.label, d.terms, d.eps⟩ rest)

private def closeLoops {ntSig loopSig : List Type} :
    {sig : List Type} →
    HList (OpenLoopDef ntSig loopSig arr Tok Payload) sig →
    Except DGNFError (HList (ClosedLoopDef ntSig loopSig arr Tok Payload) sig)
  | [], .nil => .ok .nil
  | _ :: _, .cons d ds => do
    if !d.vars.isEmpty then
      .error (.leftoverPlaceholder 0)
    else
      let rest ← closeLoops ds
      .ok (.cons ⟨d.label, d.elem, d.step, d.terms⟩ rest)

/-- Normalize a closed, typechecked grammar into a statically placeholder-free `DGNF`. -/
def normalize [DecidableEq Tok] [Action arr]
    (cg : CheckedGrammar arr Tok Payload α) :
    Except DGNFError (DGNF arr Tok Payload α) := do
  let initSt : OpenState arr Tok Payload := ⟨[], [], .nil, .nil⟩
  let res := norm initSt .nil cg.ann
  let closedNTs ← closeNTs res.st.nts
  let closedLoops ← closeLoops res.st.loops
  .ok {
    ntSig := res.st.ntSig
    loopSig := res.st.loopSig
    start := res.val
    nts := closedNTs
    loops := closedLoops
  }

end DGNFNorm

-- ---------------------------------------------------------------------------
-- Formal DGNF Invariant Validator (`flap` Definition 2)
-- ---------------------------------------------------------------------------

inductive DGNFViolation where
  | duplicateHeadToken (owner : Nat) (tokName : String)
  | unguardedEpsilon (owner : Nat) (tokName : String)
  deriving BEq, DecidableEq, Repr

namespace DGNF

private def ntFirst [DecidableEq Tok] {ns ls : List Type}
    (nts : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (nid : Idx ns r) : TokSet Tok :=
  (HList.lookup nid nts).terms.foldr (fun tp acc => TokSet.insert tp.tok acc) []

private def ntNullable {ns ls : List Type}
    (nts : HList (ClosedNTDef ns ls arr Tok Payload) ns)
    (nid : Idx ns r) : Bool :=
  (HList.lookup nid nts).eps.isSome

private def loopFirst [DecidableEq Tok] {ns ls : List Type}
    (loops : HList (ClosedLoopDef ns ls arr Tok Payload) ls)
    (lid : Idx ls acc) : TokSet Tok :=
  (HList.lookup lid loops).terms.foldr (fun tp acc => TokSet.insert tp.tok acc) []

private def seqFirst [DecidableEq Tok] {ns ls : List Type}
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

private def checkSeqGuarded [DecidableEq Tok] [TokenName Tok] {ns ls : List Type}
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

private def checkDistinct [DecidableEq Tok] [TokenName Tok] {ns ls : List Type}
    (owner : Nat) (seen : TokSet Tok) :
    List (TermProd ns ls arr Tok Payload r) → List DGNFViolation
  | [] => []
  | tp :: ps =>
    if seen.contains tp.tok then
      .duplicateHeadToken owner (TokenName.tokenName tp.tok) :: checkDistinct owner seen ps
    else
      checkDistinct owner (tp.tok :: seen) ps

private def validateNTs [DecidableEq Tok] [TokenName Tok] {ns ls : List Type}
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

private def validateLoops [DecidableEq Tok] [TokenName Tok] {ns ls : List Type}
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

/-- Execute a closed DGNF grammar on a token list (with explicit step fuel for totality). -/
def interp [DecidableEq Tok]
    (g : DGNF (fun a b => a → b) Tok Payload α)
    (tokens : List (TokenVal Tok Payload))
    (fuel : Nat := tokens.length * 64 + 256) :
    Option (α × List (TokenVal Tok Payload)) :=
  parseNT fuel g.start tokens
where
  matchTerms (f : Nat) (actual : TokenVal Tok Payload) :
      {r : Type} → List (TermProd g.ntSig g.loopSig (fun a b => a → b) Tok Payload r) →
      Option (List (TokenVal Tok Payload) → Option (r × List (TokenVal Tok Payload)))
    | _, [] => none
    | _, tp :: ps =>
      if h : tp.tok = actual.1 then
        some (fun rest => runSeq f tp.seq (h ▸ actual.2) rest)
      else
        matchTerms f actual ps

  parseNT (fuel : Nat) {r : Type} (nid : Idx g.ntSig r)
      (stream : List (TokenVal Tok Payload)) : Option (r × List (TokenVal Tok Payload)) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      let d := HList.lookup nid g.nts
      match stream with
      | [] => d.eps.map (fun epsFn => (epsFn (), []))
      | tokVal :: rest =>
        match matchTerms f tokVal d.terms with
        | some runMatched => runMatched rest
        | none => d.eps.map (fun epsFn => (epsFn (), stream))

  parseLoop (fuel : Nat) {acc : Type} (lid : Idx g.loopSig acc) (cur : acc)
      (stream : List (TokenVal Tok Payload)) : Option (acc × List (TokenVal Tok Payload)) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      let d := HList.lookup lid g.loops
      match stream with
      | [] => some (cur, [])
      | tokVal :: rest =>
        match matchTerms f tokVal d.terms with
        | none => some (cur, stream)
        | some runBody =>
          match runBody rest with
          | none => none
          | some (item, stream') =>
            parseLoop f lid (d.step (cur, item)) stream'

  runSeq (fuel : Nat) {x r : Type} :
      NTSeq g.ntSig g.loopSig (fun a b => a → b) x r → x →
      List (TokenVal Tok Payload) → Option (r × List (TokenVal Tok Payload))
    | .nil, v, s => some (v, s)
    | .cons nid rest, v, s =>
      match fuel with
      | 0 => none
      | f + 1 =>
        match parseNT f nid s with
        | none => none
        | some (xVal, s') => runSeq f rest (v, xVal) s'
    | .map fn rest, v, s =>
      runSeq fuel rest (fn v) s
    | .loop lid rest, v, s =>
      match fuel with
      | 0 => none
      | f + 1 =>
        match parseLoop f lid v s with
        | none => none
        | some (v', s') => runSeq f rest v' s'

end DGNF
end Lasp
