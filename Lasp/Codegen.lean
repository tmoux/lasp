import Lean
import Std.Data.HashMap
import Std.Data.HashSet
import Lasp.Action
import Lasp.Ctx
import Lasp.DGNF
import Lasp.Error
import Lasp.Fusion
import Lasp.Grammar
import Lasp.Hoas
import Lasp.Lexer
import Lasp.Regex
import Lasp.Regex.ByteSet
import Lasp.Rewrite
import Lasp.Runtime
import Lasp.Token
import Lasp.Typecheck

/-!
# Lasp.Codegen

Staged metaprogramming compiler for `lasp`.
Provides the compile-time command:

```lean
compile_parser parseMyLang (myLexer, myGrammar)
```

At compile time (during Lean command elaboration):
1. Runs `Lexer.canonicalize`, `Typecheck.typecheck` (producing an intrinsically
   verified `AnnChecked` derivation), total `DGNFNorm.normalize` (provably
   placeholder-free, deterministic, and ε-guarded by `norm_no_leftover_vars`
   and `normalize_validate_nil`), and `Fusion.fuse` — failing compilation with a
   clear Lean error if any static unambiguity, guardedness, or non-nullability
   invariant is violated.
2. Lowers the `FusedGrammar` into an erased `Type 0` `CompiledPlan`, infers exact
   types for every nonterminal and loop, and builds memoized Brzozowski-derivative
   DFAs using `charClassesMany` and `ByteSet.synthesizePred`.
3. Emits a specialized, zero-copy `USize`-indexed Lean 4 parser module (with
   unit-NT unboxed `USize` specialization, shared accumulator-free skip loops,
   self-loop bulk scanners, and dead-payload elimination), parsed and typechecked
   directly by Lean's elaborator and compiled via LCNF → C → `-O3`.
-/

namespace Lasp.Codegen

-- ---------------------------------------------------------------------------
-- 1. Erased `Type 0` Compilation Plan
-- ---------------------------------------------------------------------------

inductive PlanPayload where
  | unit
  | const (expr : ActExpr)
  | slice
  | withFn (expr : ActExpr)
  | withSpan (expr : ActExpr)
  | int
  deriving Repr, BEq

inductive PlanStep where
  | consNT (ntIdx : Nat)
  | map (expr : ActExpr)
  | callLoop (loopIdx : Nat)
  deriving Repr, BEq

structure PlanProd where
  priority    : Nat
  rawRegex    : Regex
  payload     : PlanPayload
  seq         : List PlanStep
  usesPayload : Bool
  deriving Repr, BEq

structure PlanNT where
  ntIdx       : Nat
  errorId     : Nat
  prods       : List PlanProd
  skipRules   : List PriorityRegex
  rejectRules : List PriorityRegex
  eps         : Option ActExpr
  deriving Repr, BEq, Inhabited

structure PlanLoop where
  loopIdx     : Nat
  errorId     : Nat
  step        : ActExpr
  prods       : List PlanProd
  skipRules   : List PriorityRegex
  rejectRules : List PriorityRegex
  deriving Repr, BEq, Inhabited

structure CompiledPlan where
  startNT             : Nat
  rawSkipRegex        : Regex
  skipRules           : List PriorityRegex
  trailingRejectRules : List PriorityRegex
  nts                 : Array PlanNT
  loops               : Array PlanLoop
  errorTable          : Array (List ErrorItem)
  dgnfStats           : DGNFStats
  fusedStats          : FusedStats
  deriving Repr

-- ---------------------------------------------------------------------------
-- 2. Erasing `FusedGrammar` → `CompiledPlan` (runs inside `evalExpr` in Type 0)
-- ---------------------------------------------------------------------------

private def erasePayload : {v : Type} → FusedPayload SAct ByteArray v → PlanPayload
  | _, .unit => .unit
  | _, .const c => .const c.expr
  | _, .slice => .slice
  | _, .withFn f => .withFn f.expr
  | _, .withSpan f => .withSpan f.expr
  | _, .int => .int

private def eraseSeq : {x y : Type} → NTSeq ntSig loopSig SAct x y → List PlanStep
  | _, _, .nil => []
  | _, _, .cons nid rest => .consNT nid.toNat :: eraseSeq rest
  | _, _, .map f rest => .map f.expr :: eraseSeq rest
  | _, _, .loop lid rest => .callLoop lid.toNat :: eraseSeq rest

private def eraseProd (p : FusedProd ntSig loopSig SAct ByteArray r) : PlanProd :=
  let pl := erasePayload p.payload
  let sq := eraseSeq p.seq
  let uses := p.seq.usesInput
  { priority := p.priority, rawRegex := p.rawRegex, payload := pl, seq := sq, usesPayload := uses }

private def eraseNTs (idx : Nat) :
    {sig : List Type} → HList (FusedNT ntSig loopSig SAct ByteArray) sig → List PlanNT
  | [], .nil => []
  | _ :: _, .cons d ds =>
    let skipPRs :=
      if d.skipRules.isEmpty && d.skip != .bot then [⟨0, d.skip⟩] else d.skipRules
    let rejPRs :=
      if d.rejectRules.isEmpty && d.reject != .bot then [⟨0, d.reject⟩] else d.rejectRules
    let pnt : PlanNT :=
      { ntIdx := idx
        errorId := d.errorId
        prods := d.prods.map eraseProd
        skipRules := skipPRs
        rejectRules := rejPRs
        eps := d.eps.map (·.expr) }
    pnt :: eraseNTs (idx + 1) ds

private def eraseLoops (idx : Nat) :
    {sig : List Type} → HList (FusedLoop ntSig loopSig SAct ByteArray) sig → List PlanLoop
  | [], .nil => []
  | _ :: _, .cons d ds =>
    let skipPRs :=
      if d.skipRules.isEmpty && d.skip != .bot then [⟨0, d.skip⟩] else d.skipRules
    let rejPRs :=
      if d.rejectRules.isEmpty && d.reject != .bot then [⟨0, d.reject⟩] else d.rejectRules
    let pl : PlanLoop :=
      { loopIdx := idx
        errorId := d.errorId
        step := d.step.expr
        prods := d.prods.map eraseProd
        skipRules := skipPRs
        rejectRules := rejPRs }
    pl :: eraseLoops (idx + 1) ds

/--
Full compile-time compilation pipeline (`Type 0` return value):
`Lexer.canonicalize` → `Typecheck.typecheck` → `DGNFNorm.normalize` →
`Fusion.fuse` → `CompiledPlan`.
(Both placeholder elimination and DGNF determinism/ε-guardedness are formally proved
in `Lasp.Proofs.DGNF`, so no runtime `DGNF.validate` check is required.)
-/
def buildPlan {Tok : Type} [DecidableEq Tok] [TokenName Tok]
    {Payload : Tok → Type} {α : Type}
    (lex : StagedLexer ByteArray Tok Payload)
    (g : Hoas [] SAct Tok Payload α) :
    Except String CompiledPlan :=
  match Lexer.canonicalize lex with
  | .error e => .error s!"Lexer error: {e}"
  | .ok canonLex =>
    match Typecheck.typecheck (Rewrite.rewrite (Hoas.toGrammar g)) with
    | .error e => .error s!"Grammar typecheck error: {e}"
    | .ok checked =>
      let dgnf := DGNFNorm.normalize checked
      let fused := Fusion.fuse canonLex dgnf
      let skipPRs :=
        if fused.skipRules.isEmpty && fused.rawSkipRegex != .bot then [⟨0, fused.rawSkipRegex⟩]
        else fused.skipRules
      .ok {
        startNT := fused.start.toNat
        rawSkipRegex := fused.rawSkipRegex
        skipRules := skipPRs
        trailingRejectRules := fused.trailingRejectRules
        nts := (eraseNTs 0 fused.nts).toArray
        loops := (eraseLoops 0 fused.loops).toArray
        errorTable := fused.errorTable
        dgnfStats := dgnf.stats
        fusedStats := Fusion.stats fused
      }

-- ---------------------------------------------------------------------------
-- 3. Type Reconstruction for Emitted Mutual NT / Loop Definitions
-- ---------------------------------------------------------------------------

private inductive TyDesc where
  | unknown
  | unit
  | raw (s : String)
  | prod (a b : TyDesc)
  | sum (a b : TyDesc)
  deriving BEq, Repr, Inhabited

namespace TyDesc

/-- Strip matching outer parentheses from a type string. -/
private partial def stripParens (s : String) : String :=
  let t := s.trimAscii.toString
  if t.startsWith "(" && t.endsWith ")" then
    -- Only strip if the opening '(' matches the very last ')'
    let chars := t.toList
    let rec check (depth : Int) (idx : Nat) : List Char → Bool
      | [] => true
      | c :: cs =>
        let d' := if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth
        if d' == 0 && !cs.isEmpty then false
        else check d' (idx + 1) cs
    if check 0 0 chars then
      stripParens (t.drop 1 |>.dropEnd 1 |>.toString)
    else t
  else t

/-- Split a type string on the first top-level occurrence of `sep` (respecting parentheses). -/
private def splitTop (s : String) (sep : Char) : Option (String × String) := Id.run do
  let chars := s.toList
  let mut depth : Int := 0
  let mut idx := 0
  for c in chars do
    if c == '(' || c == '[' || c == '{' then depth := depth + 1
    else if c == ')' || c == ']' || c == '}' then depth := depth - 1
    else if depth == 0 && c == sep then
      let lhs := (String.ofList (chars.take idx)).trimAscii.toString
      let rhs := (String.ofList (chars.drop (idx + 1))).trimAscii.toString
      return some (lhs, rhs)
    idx := idx + 1
  return none

partial def parse (s : String) : TyDesc :=
  let t := stripParens s
  if t.isEmpty then .unknown
  else if t == "Unit" || t == "PUnit" then .unit
  else
    -- Respect operator precedence: `→` loosest, then `⊕`, then `×`
    match splitTop t '→' with
    | some _ => .raw t
    | none =>
      match splitTop t '⊕' with
      | some (a, b) => .sum (parse a) (parse b)
      | none =>
        match splitTop t '×' with
        | some (a, b) => .prod (parse a) (parse b)
        | none => .raw t

partial def render : TyDesc → String
  | .unknown => "Unit"
  | .unit => "Unit"
  | .raw s => s
  | .prod a b => s!"(({a.render}) × ({b.render}))"
  | .sum a b => s!"(({a.render}) ⊕ ({b.render}))"

def merge (a b : TyDesc) : TyDesc :=
  match a, b with
  | .unknown, x => x
  | x, .unknown => x
  | .prod a1 a2, .prod b1 b2 => .prod (merge a1 b1) (merge a2 b2)
  | .sum a1 a2, .sum b1 b2 => .sum (merge a1 b1) (merge a2 b2)
  | x, _ => x

/-- Extract codomain of an arrow type `A → B` represented as a `TyDesc`. -/
def codomainOf : TyDesc → TyDesc
  | .raw s =>
    match splitTop (stripParens s) '→' with
    | some (_, rhs) => parse rhs
    | none => .unknown
  | _ => .unknown

end TyDesc

private partial def inferActCod (inTy : TyDesc) : ActExpr → TyDesc
  | .id => inTy
  | .unit => .unit
  | .const _ cod => if cod.isEmpty then .unknown else TyDesc.parse cod
  | .comp f g => inferActCod (inferActCod inTy g) f
  | .pair f g => .prod (inferActCod inTy f) (inferActCod inTy g)
  | .fst => match inTy with | .prod a _ => a | _ => .unknown
  | .snd => match inTy with | .prod _ b => b | _ => .unknown
  | .app =>
    match inTy with
    | .prod fnTy _ => fnTy.codomainOf
    | _ => .unknown
  | .inl => .sum inTy .unknown
  | .inr => .sum .unknown inTy
  | .casePair f g =>
    match inTy with
    | .prod a (.sum b c) => TyDesc.merge (inferActCod (.prod a b) f) (inferActCod (.prod a c) g)
    | .prod a _ => TyDesc.merge (inferActCod (.prod a .unknown) f) (inferActCod (.prod a .unknown) g)
    | _ => TyDesc.merge (inferActCod .unknown f) (inferActCod .unknown g)
  | .raw _ _ _ cod => if cod.isEmpty then .unknown else TyDesc.parse cod

private partial def inferStepAccTy : ActExpr → TyDesc
  | .unit => .unit
  | .raw _ _ dom cod =>
    if !cod.isEmpty then TyDesc.parse cod
    else
      match TyDesc.parse dom with
      | .prod a _ => a
      | _ => .unknown
  | .casePair f g => TyDesc.merge (inferStepAccTy f) (inferStepAccTy g)
  | .comp f _ => inferActCod .unknown f
  | _ => .unknown

private def inferPayloadTy : PlanPayload → TyDesc
  | .unit => .unit
  | .int => .raw "Int"
  | .slice => .raw "ByteArray"
  | .const e => inferActCod .unit e
  | .withFn e => inferActCod (.raw "ByteArray") e
  | .withSpan e => inferActCod (.raw "Lasp.Runtime.ByteSpan") e

private def inferPlanTypes (plan : CompiledPlan) (startTySrc : String) :
    Array TyDesc × Array TyDesc × Array TyDesc := Id.run do
  let mut ntTys : Array TyDesc := Array.replicate plan.nts.size .unknown
  let mut loopAccTys : Array TyDesc := Array.replicate plan.loops.size .unknown
  let mut loopElemTys : Array TyDesc := Array.replicate plan.loops.size .unknown
  if plan.startNT < ntTys.size then
    ntTys := ntTys.set! plan.startNT (TyDesc.parse startTySrc)
  -- Seed loop accumulator types from loop step actions if available
  for l in plan.loops do
    let accTy := inferStepAccTy l.step
    if l.loopIdx < loopAccTys.size then
      loopAccTys := loopAccTys.set! l.loopIdx (TyDesc.merge loopAccTys[l.loopIdx]! accTy)
  -- Iterate fixed-point propagation
  for _ in [0 : 24] do
    for nt in plan.nts do
      let mut curNtTy := ntTys[nt.ntIdx]!
      match nt.eps with
      | some e =>
        curNtTy := TyDesc.merge curNtTy (inferActCod .unit e)
      | none => pure ()
      for prod in nt.prods do
        let mut curTy := inferPayloadTy prod.payload
        for step in prod.seq do
          match step with
          | .consNT nid =>
            let subTy := ntTys[nid]!
            curTy := .prod curTy subTy
          | .map e =>
            curTy := inferActCod curTy e
          | .callLoop lid =>
            let lTy := loopAccTys[lid]!
            let mTy := TyDesc.merge curTy lTy
            curTy := mTy
            loopAccTys := loopAccTys.set! lid mTy
        curNtTy := TyDesc.merge curNtTy curTy
      ntTys := ntTys.set! nt.ntIdx curNtTy
    -- Propagate through loops too
    for l in plan.loops do
      let mut curElemTy := loopElemTys[l.loopIdx]!
      for prod in l.prods do
        let mut curTy := inferPayloadTy prod.payload
        for step in prod.seq do
          match step with
          | .consNT nid =>
            curTy := .prod curTy ntTys[nid]!
          | .map e =>
            curTy := inferActCod curTy e
          | .callLoop lid =>
            let mTy := TyDesc.merge curTy loopAccTys[lid]!
            curTy := mTy
            loopAccTys := loopAccTys.set! lid mTy
        curElemTy := TyDesc.merge curElemTy curTy
      loopElemTys := loopElemTys.set! l.loopIdx curElemTy
  return (ntTys, loopAccTys, loopElemTys)

-- ---------------------------------------------------------------------------
-- 4. Memoized Brzozowski DFA Construction
-- ---------------------------------------------------------------------------

private inductive AcceptKind where
  | prod (idx : Nat)
  | skip
  | reject
  deriving BEq, Repr, Hashable

private structure DFAState where
  id       : Nat
  accept?  : Option AcceptKind
  selfLoop : Option ByteSet
  edges    : List (ByteSet × Nat)
  deriving BEq, Repr, Hashable, Inhabited

private structure CompiledDFA where
  states            : Array DFAState
  needsLongestMatch : Bool
  deriving BEq, Repr, Hashable

private abbrev DFAKey := List Regex × List Regex × List Regex

private def isDeadKey (k : DFAKey) : Bool :=
  k.1.all (· == .bot) && k.2.1.all (· == .bot) && k.2.2.all (· == .bot)

/-- Option B priority-ordered accepting-kind resolution (matches `Fusion.longestMatchPriority`):
    among all nullable entries across `prods`, `skipRules`, and `rejectRules`, the candidate
    with strictly smallest `priority : Nat` wins equal-length ties (zero `mkCompl`). -/
private def keyAccept (prodPrios skipPrios rejPrios : Array Nat) (k : DFAKey) :
    Option AcceptKind := Id.run do
  let mut winPrio : Option Nat := none
  let mut winKind : Option AcceptKind := none
  let mut idx := 0
  for r in k.1 do
    if r.nullable then
      let prio := prodPrios[idx]!
      match winPrio with
      | none => winPrio := some prio; winKind := some (.prod idx)
      | some wp => if prio < wp then winPrio := some prio; winKind := some (.prod idx)
    idx := idx + 1
  let mut sIdx := 0
  for r in k.2.1 do
    if r.nullable then
      let prio := skipPrios[sIdx]!
      match winPrio with
      | none => winPrio := some prio; winKind := some .skip
      | some wp => if prio < wp then winPrio := some prio; winKind := some .skip
    sIdx := sIdx + 1
  let mut rIdx := 0
  for r in k.2.2 do
    if r.nullable then
      let prio := rejPrios[rIdx]!
      match winPrio with
      | none => winPrio := some prio; winKind := some .reject
      | some wp => if prio < wp then winPrio := some prio; winKind := some .reject
    rIdx := rIdx + 1
  return winKind

private def stepKey (b : UInt8) (k : DFAKey) : DFAKey :=
  (k.1.map (·.deriv b), k.2.1.map (·.deriv b), k.2.2.map (·.deriv b))

private def acceptKindTag : Option AcceptKind → Nat
  | none => 0
  | some .skip => 1
  | some .reject => 2
  | some (.prod i) => i + 3

/-- Partition the 256-byte alphabet into the coarsest equivalence classes refined by
    every transition `ByteSet` in `dfa`. Returns `(classes, repBytes)`. -/
private def dfaByteClasses (dfa : CompiledDFA) : Array ByteSet × Array UInt8 := Id.run do
  let mut seen : Std.HashSet ByteSet := {}
  let mut uniq : Array ByteSet := #[]
  let addSet (s : ByteSet) (sn : Std.HashSet ByteSet) (uq : Array ByteSet) :
      Std.HashSet ByteSet × Array ByteSet :=
    if s.isEmpty || s.isFull || sn.contains s then (sn, uq)
    else (sn.insert s, uq.push s)
  for st in dfa.states do
    match st.selfLoop with
    | some sl =>
      let (sn, uq) := addSet sl seen uniq
      seen := sn; uniq := uq
    | none => pure ()
    for (es, _) in st.edges do
      let (sn, uq) := addSet es seen uniq
      seen := sn; uniq := uq
  let mut classes : Array ByteSet := #[ByteSet.full]
  for s in uniq do
    let mut next : Array ByteSet := Array.mkEmpty (classes.size * 2)
    for c in classes do
      let i1 := c.inter s
      let i2 := c.diff s
      if !i1.isEmpty then next := next.push i1
      if !i2.isEmpty then next := next.push i2
    classes := next
  let repBytes := classes.map fun c => c.firstByte.getD 0
  return (classes, repBytes)

/-- Moore DFA minimization preserving exact accepting-tag and reject-tag distinctions.
    Collapses equivalent Brzozowski derivative states before codegen. -/
private def minimizeDFA (dfa : CompiledDFA) : CompiledDFA := Id.run do
  let n := dfa.states.size
  if n <= 1 then return dfa
  let (classes, repBytes) := dfaByteClasses dfa
  let numClasses := classes.size
  if numClasses == 0 then return dfa
  -- Build flat transition table `trans[s * numClasses + c] = dst` (sentinel `n` = dead)
  let mut trans : Array Nat := Array.replicate (n * numClasses) n
  for s in [0 : n] do
    let st := dfa.states[s]!
    let rowBase := s * numClasses
    for c in [0 : numClasses] do
      let b := repBytes[c]!
      let dst? : Option Nat :=
        match st.selfLoop with
        | some sl => if sl.mem b then some s else none
        | none => none
      match dst? with
      | some d => trans := trans.set! (rowBase + c) d
      | none =>
        for (es, dst) in st.edges do
          if es.mem b then
            trans := trans.set! (rowBase + c) dst
            break
  -- Initial partition grouped by exact `AcceptKind` (none / skip / reject / prod i)
  let mut tagToBlk : Std.HashMap Nat Nat := {}
  let mut blocks : Array (Array Nat) := #[]
  let mut part : Array Nat := Array.replicate n 0
  for s in [0 : n] do
    let tag := acceptKindTag dfa.states[s]!.accept?
    match tagToBlk.get? tag with
    | some bi =>
      blocks := blocks.set! bi (blocks[bi]!.push s)
      part := part.set! s bi
    | none =>
      let bi := blocks.size
      tagToBlk := tagToBlk.insert tag bi
      blocks := blocks.push #[s]
      part := part.set! s bi
  -- Moore partition refinement
  let mut changed := true
  while changed do
    changed := false
    let mut newBlocks : Array (Array Nat) := Array.mkEmpty blocks.size
    for blk in blocks do
      if blk.size <= 1 then
        newBlocks := newBlocks.push blk
      else
        let mut sigToSub : Std.HashMap (Array Nat) Nat := {}
        let mut subBlocks : Array (Array Nat) := #[]
        for s in blk do
          let rowBase := s * numClasses
          let mut sig : Array Nat := Array.mkEmpty numClasses
          for c in [0 : numClasses] do
            let d := trans[rowBase + c]!
            sig := sig.push (if d == n then n else part[d]!)
          match sigToSub.get? sig with
          | some si =>
            subBlocks := subBlocks.set! si (subBlocks[si]!.push s)
          | none =>
            let si := subBlocks.size
            sigToSub := sigToSub.insert sig si
            subBlocks := subBlocks.push #[s]
        if subBlocks.size > 1 then
          changed := true
        for sb in subBlocks do
          newBlocks := newBlocks.push sb
    if changed then
      blocks := newBlocks
      for bi in [0 : blocks.size] do
        for s in blocks[bi]! do
          part := part.set! s bi
  let m := blocks.size
  if m >= n then
    let needsLM := dfa.states.any fun st => st.accept?.isSome && !st.edges.isEmpty
    return { dfa with needsLongestMatch := needsLM }
  -- Re-index reachable minimized states in BFS order starting from `part[0]` (new state 0)
  let startBlk := part[0]!
  let mut blkToNew : Array Nat := Array.replicate m m
  blkToNew := blkToNew.set! startBlk 0
  let mut bfsQueue : Array Nat := #[startBlk]
  let mut qHead := 0
  while qHead < bfsQueue.size do
    let blk := bfsQueue[qHead]!
    qHead := qHead + 1
    let rep := blocks[blk]![0]!
    let rowBase := rep * numClasses
    for c in [0 : numClasses] do
      let dstOld := trans[rowBase + c]!
      if dstOld < n then
        let dstBlk := part[dstOld]!
        if blkToNew[dstBlk]! == m then
          let nid := bfsQueue.size
          blkToNew := blkToNew.set! dstBlk nid
          bfsQueue := bfsQueue.push dstBlk
  let mut minStates : Array DFAState := Array.mkEmpty bfsQueue.size
  for nid in [0 : bfsQueue.size] do
    let blk := bfsQueue[nid]!
    let rep := blocks[blk]![0]!
    let acc := dfa.states[rep]!.accept?
    let rowBase := rep * numClasses
    let mut selfSet := ByteSet.empty
    let mut edgeDsts : Array Nat := #[]
    let mut edgeSets : Std.HashMap Nat ByteSet := {}
    for c in [0 : numClasses] do
      let dstOld := trans[rowBase + c]!
      if dstOld < n then
        let dstNew := blkToNew[part[dstOld]!]!
        let cls := classes[c]!
        if dstNew == nid then
          selfSet := selfSet.union cls
        else
          match edgeSets.get? dstNew with
          | some prev => edgeSets := edgeSets.insert dstNew (prev.union cls)
          | none =>
            edgeDsts := edgeDsts.push dstNew
            edgeSets := edgeSets.insert dstNew cls
    let selfOpt := if selfSet.isEmpty then none else some selfSet
    let edges := edgeDsts.toList.map fun d => (edgeSets.getD d ByteSet.empty, d)
    minStates := minStates.push ⟨nid, acc, selfOpt, edges⟩
  let needsLM := minStates.any fun st => st.accept?.isSome && !st.edges.isEmpty
  return { states := minStates, needsLongestMatch := needsLM }

/-- Build and Moore-minimize a priority-tagged Option B DFA directly over raw (`mkCompl`-free)
    `PriorityRegex` rules for productions, skips, and rejects. -/
private def buildDFA (prodRules skipRules rejRules : List PriorityRegex) : CompiledDFA := Id.run do
  let activeSkips := skipRules.filter (·.regex != .bot)
  let activeRejs := rejRules.filter (·.regex != .bot)
  let prodPrios := (prodRules.map (·.priority)).toArray
  let skipPrios := (activeSkips.map (·.priority)).toArray
  let rejPrios := (activeRejs.map (·.priority)).toArray
  let startKey : DFAKey := (prodRules.map (·.regex), activeSkips.map (·.regex), activeRejs.map (·.regex))
  if isDeadKey startKey then
    return { states := #[⟨0, none, none, []⟩], needsLongestMatch := false }
  let mut keyToId : Std.HashMap DFAKey Nat := ({} : Std.HashMap DFAKey Nat).insert startKey 0
  let mut idToKey : Array DFAKey := #[startKey]
  let mut queue : Array Nat := #[0]
  let mut qHead := 0
  let mut states : Array DFAState := #[]
  while qHead < queue.size do
    let sid := queue[qHead]!
    qHead := qHead + 1
    let k := idToKey[sid]!
    let acc := keyAccept prodPrios skipPrios rejPrios k
    let allRegexes := (k.2.1 ++ k.2.2 ++ k.1).filter (· != .bot)
    let classes := Regex.charClassesMany allRegexes
    let mut selfSet := ByteSet.empty
    let mut edgeDsts : Array Nat := #[]
    let mut edgeSets : Std.HashMap Nat ByteSet := {}
    for cls in classes do
      match cls.firstByte with
      | none => pure ()
      | some b =>
        let nk := stepKey b k
        if !isDeadKey nk then
          let dst ← match keyToId.get? nk with
            | some id => pure id
            | none =>
              let id := idToKey.size
              keyToId := keyToId.insert nk id
              idToKey := idToKey.push nk
              queue := queue.push id
              pure id
          if dst == sid then
            selfSet := selfSet.union cls
          else
            match edgeSets.get? dst with
            | some prev => edgeSets := edgeSets.insert dst (prev.union cls)
            | none =>
              edgeDsts := edgeDsts.push dst
              edgeSets := edgeSets.insert dst cls
    let selfOpt := if selfSet.isEmpty then none else some selfSet
    let edges := edgeDsts.toList.map fun d => (edgeSets.getD d ByteSet.empty, d)
    states := states.push ⟨sid, acc, selfOpt, edges⟩
  let needsLM := states.any fun st => st.accept?.isSome && !st.edges.isEmpty
  return minimizeDFA { states, needsLongestMatch := needsLM }

/-- Compute the set of possible first bytes of a regex (for disjoint skip-loop factoring). -/
private def firstBytes (r : Regex) : ByteSet := Id.run do
  let mut acc := ByteSet.empty
  for cls in Regex.charClasses r do
    match cls.firstByte with
    | some b =>
      if r.deriv b != .bot then
        acc := acc.union cls
    | none => pure ()
  return acc

/-- Union of raw regexes in a `List PriorityRegex`. -/
private def unionPriorityRegexes (prs : List PriorityRegex) : Regex :=
  prs.foldl (fun acc pr => Regex.mkAlt acc pr.regex) .bot

/--
Exact backtracking-safe skip-factoring conflict check over raw (`mkCompl`-free) regexes:
returns `true` iff some string matched by `skipR` is either also matched by `nonSkipR`
or is a proper prefix of a string matched by `nonSkipR`.
-/
private def hasSkipPrefixConflict (skipR nonSkipR : Regex) (maxStates : Nat := 1024) : Bool :=
  if skipR == .bot || nonSkipR == .bot then false
  else if ByteSet.disjoint (firstBytes skipR) (firstBytes nonSkipR) then false
  else Fusion.hasPrefixOrOverlap skipR nonSkipR maxStates

-- ---------------------------------------------------------------------------
-- 5. Lean 4 Source Code Generation
-- ---------------------------------------------------------------------------

/-- Configurable options for staged DFA code generation. -/
structure CompileOptions where
  /-- Maximum DFA state count emitted as direct Lean code; larger DFAs compile
      to compact L1-resident byte-table DFAs driven by `Lasp.Runtime.runTableDFA`. -/
  maxDirectStates : Nat := 16
  deriving Repr, BEq, Inhabited

private structure GenState where
  luts       : Array (String × ByteSet) := #[]
  nibbleLuts : Array (String × ByteSet) := #[]
  dfaCache   : Std.HashMap CompiledDFA String := {}
  dfaTblCmds : Array String := #[]
  dfaCmds    : Array String := #[]

private abbrev GenM := StateM GenState

private def internLut (s : ByteSet) : GenM String := do
  let st ← get
  match st.luts.find? (fun p => p.2 == s) with
  | some (name, _) => return name
  | none =>
    let name := s!"lut_{st.luts.size}"
    set ({ st with luts := st.luts.push (name, s) } : GenState)
    return name

private def internNibbleLut (s : ByteSet) : GenM String := do
  let st ← get
  match st.nibbleLuts.find? (fun p => p.2 == s) with
  | some (name, _) => return name
  | none =>
    let name := s!"nlut_{st.nibbleLuts.size}"
    set ({ st with nibbleLuts := st.nibbleLuts.push (name, s) } : GenState)
    return name

/-- Render a synthesized `ByteSetPred` (proved exact by `synthesizePred_sound`!) on byte var `bVar`. -/
private def renderByteSetCond (s : ByteSet) (bVar : String) : GenM String := do
  match ByteSet.synthesizePred s with
  | .empty => return "false"
  | .any => return "true"
  | .eq c => return s!"({bVar} == ({c.toNat} : UInt8))"
  | .range lo hi =>
    return s!"(({lo.toNat} : UInt8) <= {bVar} && {bVar} <= ({hi.toNat} : UInt8))"
  | .orRange mask lo hi =>
    return s!"(let m := {bVar} ||| ({mask.toNat} : UInt8); ({lo.toNat} : UInt8) <= m && m <= ({hi.toNat} : UInt8))"
  | .bitmask64 base mask =>
    return s!"(let d := {bVar}.toUInt64 - ({base.toNat} : UInt64); d < 64 && ((({mask} : UInt64) >>> d) &&& 1) != 0)"
  | .lut sFull =>
    let lutName ← internLut sFull
    return s!"(Lasp.Runtime.lutMem {lutName} {bVar})"

/-- Render an inline self-loop advance over `ByteSet s` from `posVar` (100% first-order, zero closures!). -/
private def renderSelfLoopAdvance (s : ByteSet) (posVar : String) : GenM String := do
  -- If the complement has 1..4 stop bytes, use dedicated `scanUntil{1..4}`!
  let stopBytes := s.compl.toList
  match stopBytes with
  | [c0] =>
    return s!"Lasp.Runtime.scanUntil1 bs len hlen {posVar} ({c0.toNat} : UInt8)"
  | [c0, c1] =>
    return s!"Lasp.Runtime.scanUntil2 bs len hlen {posVar} ({c0.toNat} : UInt8) ({c1.toNat} : UInt8)"
  | [c0, c1, c2] =>
    return s!"Lasp.Runtime.scanUntil3 bs len hlen {posVar} ({c0.toNat} : UInt8) ({c1.toNat} : UInt8) ({c2.toNat} : UInt8)"
  | [c0, c1, c2, c3] =>
    return s!"Lasp.Runtime.scanUntil4 bs len hlen {posVar} ({c0.toNat} : UInt8) ({c1.toNat} : UInt8) ({c2.toNat} : UInt8) ({c3.toNat} : UInt8)"
  | _ =>
    match ByteSet.synthesizePred s with
    | .empty => return posVar
    | .any => return "len"
    | .eq c =>
      return s!"Lasp.Runtime.scanWhileEq bs len hlen {posVar} ({c.toNat} : UInt8)"
    | .range lo hi =>
      return s!"Lasp.Runtime.scanWhileRange bs len hlen {posVar} ({lo.toNat} : UInt8) ({hi.toNat} : UInt8)"
    | .orRange mask lo hi =>
      return s!"Lasp.Runtime.scanWhileOrRange bs len hlen {posVar} ({mask.toNat} : UInt8) ({lo.toNat} : UInt8) ({hi.toNat} : UInt8)"
    | .bitmask64 base mask =>
      return s!"Lasp.Runtime.scanWhileBitmask64Fast bs len hlen {posVar} ({base.toNat} : UInt8) ({base.toNat} : UInt64) ({mask} : UInt64)"
    | .lut sFull =>
      if sFull.isAsciiOnly then
        let nlutName ← internNibbleLut sFull
        return s!"Lasp.Runtime.scanWhileAsciiLut bs len hlen {posVar} {nlutName}"
      else
        let lutName ← internLut sFull
        return s!"Lasp.Runtime.scanWhileLut bs len hlen {posVar} {lutName}"

private def renderPayloadExpr (pl : PlanPayload) (uses : Bool) (startVar endVar : String) : String :=
  if !uses then
    match pl with
    | .unit => "()"
    | .const e => e.applySrc "()"
    | .int => "(0 : Int)"
    | .slice => "ByteArray.empty"
    | .withFn e => e.applySrc "ByteArray.empty"
    | .withSpan e => e.applySrc "Lasp.Runtime.ByteSpan.empty"
  else
    match pl with
    | .unit => "()"
    | .const e => e.applySrc "()"
    | .int => s!"Lasp.Runtime.parseAsciiIntFast bs len hlen {startVar} {endVar}"
    | .slice => s!"Lasp.Runtime.sliceBytes bs {startVar} {endVar}"
    | .withFn e => e.applySrc s!"(Lasp.Runtime.sliceBytes bs {startVar} {endVar})"
    | .withSpan e => e.applySrc s!"(Lasp.Runtime.ByteSpan.mk bs {startVar} {endVar})"

private def digitByteSet : ByteSet := ByteSet.range 48 57

/-- Extract a short literal byte sequence (1..4 bytes) if `r` matches a single fixed literal. -/
private def regexToLiteralBytes : Regex → Option (List UInt8)
  | .bytes s =>
    match s.toList with
    | [c] => some [c]
    | _ => none
  | .seq r1 r2 =>
    match regexToLiteralBytes r1, regexToLiteralBytes r2 with
    | some l1, some l2 =>
      let comb := l1 ++ l2
      if comb.length <= 4 then some comb else none
    | _, _ => none
  | _ => none

/-- Check if `r` matches `[0-9]+` exactly (via its minimal 2-state DFA). -/
private def isDigitPlusRegex (r : Regex) : Bool :=
  let dfa := buildDFA [⟨0, r⟩] [] []
  if dfa.states.size == 2 then
    let st0 := dfa.states[0]!
    let st1 := dfa.states[1]!
    st0.accept?.isNone && st0.selfLoop.isNone &&
    st1.accept? == some (.prod 0) && st1.edges.isEmpty &&
    st1.selfLoop == some digitByteSet &&
    match st0.edges with
    | [(s, 1)] => s == digitByteSet
    | _ => false
  else false

/-- Check if a `PlanNT` is a short literal (1..4 byte) unit leaf NT that can be inlined at call sites.
    Safe whenever `firstBytes rejUnion` is disjoint from `{firstByte}` (so no reject token can win). -/
private def literalLeafInfo (plan : CompiledPlan) (ntTys : Array TyDesc) (skipFB : ByteSet)
    (nid : Nat) : Option (List UInt8 × Bool) :=
  if h : nid < plan.nts.size then
    let nt := plan.nts[nid]
    if ntTys[nid]! == .unit && nt.eps.isNone then
      match nt.prods with
      | [prod] =>
        if prod.seq.isEmpty then
          match regexToLiteralBytes prod.rawRegex with
          | some (c0 :: rest) =>
            let s0 := ByteSet.singleton c0
            let rejUnion := unionPriorityRegexes nt.rejectRules
            if ByteSet.disjoint (firstBytes rejUnion) s0 then
              if nt.skipRules.isEmpty then some (c0 :: rest, false)
              else if nt.skipRules == plan.skipRules &&
                      plan.trailingRejectRules.isEmpty &&
                      (ByteSet.disjoint skipFB s0 ||
                       !hasSkipPrefixConflict plan.rawSkipRegex (Regex.mkAlt prod.rawRegex rejUnion)) then
                some (c0 :: rest, true)
              else none
            else none
          | _ => none
        else none
      | _ => none
    else none
  else none

/-- Check if a `PlanNT` is a `[0-9]+` `Int` leaf NT that can be fused & inlined at call sites. -/
private def intLeafInfo (plan : CompiledPlan) (ntTys : Array TyDesc) (skipFB : ByteSet)
    (nid : Nat) : Option Bool :=
  if h : nid < plan.nts.size then
    let nt := plan.nts[nid]
    if ntTys[nid]! == .raw "Int" && nt.eps.isNone then
      match nt.prods with
      | [prod] =>
        if prod.seq.isEmpty && prod.payload == .int && isDigitPlusRegex prod.rawRegex then
          let rejUnion := unionPriorityRegexes nt.rejectRules
          if ByteSet.disjoint (firstBytes rejUnion) digitByteSet then
            if nt.skipRules.isEmpty then some false
            else if nt.skipRules == plan.skipRules &&
                    plan.trailingRejectRules.isEmpty &&
                    (ByteSet.disjoint skipFB digitByteSet ||
                     !hasSkipPrefixConflict plan.rawSkipRegex (Regex.mkAlt prod.rawRegex rejUnion)) then
              some true
            else none
          else none
        else none
      | _ => none
    else none
  else none

/-- Render nested inline byte checks for a literal byte sequence `cs` starting at `curP`. -/
private def renderLiteralChecks (cs : List UInt8) (curP : String) (failExpr : String)
    (tag : String) (idx : Nat) (indent : String) (onMatch : String → String → String) : String :=
  match cs with
  | [] => onMatch curP indent
  | c :: rest =>
    let hName := s!"h_{tag}_{idx}"
    let nextP := s!"({curP} + 1)"
    s!"{indent}if {hName} : {curP} < len then\n" ++
    s!"{indent}  if Lasp.Runtime.getByte bs len hlen {curP} {hName} == ({c.toNat} : UInt8) then\n" ++
    renderLiteralChecks rest nextP failExpr tag (idx + 1) (indent ++ "    ") onMatch ++
    s!"{indent}  else {failExpr}\n" ++
    s!"{indent}else {failExpr}\n"

private def actUsesVal : ActExpr → Bool
  | .unit => false
  | .const _ _ => false
  | .raw _ uses _ _ => uses
  | _ => true

private def seqNeedsVal (retUnit : Bool) : List PlanStep → Bool
  | [] => !retUnit
  | .map e :: rest =>
    if !seqNeedsVal retUnit rest then false else actUsesVal e
  | .consNT _ :: rest => seqNeedsVal retUnit rest
  | .callLoop _ :: _ => true

/-- Render executing a `List PlanStep` starting from `(valVar, posVar)` and returning
    either a packed unboxed `UInt64` (when `retUnit = true`) or `Lasp.Runtime.ParseRes <retTy>`. -/
private def renderSeqSteps (plan : CompiledPlan) (ntTys : Array TyDesc) (skipFB : ByteSet)
    (steps : List PlanStep) (valVar posVar : String)
    (retUnit : Bool) (indent : String) (stepCounter : Nat := 0) : String :=
  match steps with
  | [] =>
    if retUnit then s!"{indent}({posVar}).toUInt64\n"
    else s!"{indent}Lasp.Runtime.ParseRes.ok {posVar} {valVar}\n"
  | step :: rest =>
    let k := stepCounter
    let needNext := seqNeedsVal retUnit rest
    match step with
    | .map e =>
      if !needNext then
        renderSeqSteps plan ntTys skipFB rest "()" posVar retUnit indent (k + 1)
      else
        let nextVal := s!"v_{k}"
        let rhs := e.applySrc valVar
        s!"{indent}let {nextVal} := {rhs}\n" ++
        renderSeqSteps plan ntTys skipFB rest nextVal posVar retUnit indent (k + 1)
    | .consNT nid =>
      let subUnit := ntTys[nid]! == .unit
      let subErrId := plan.nts[nid]!.errorId
      let nextPos := s!"p_{k}"
      let nextVal := s!"v_{k}"
      match literalLeafInfo plan ntTys skipFB nid with
      | some (cs, needsSkip) =>
        let skipLine := if needsSkip then s!"{indent}let {nextPos}_s := skipWs bs len hlen {posVar}\n" else ""
        let curP := if needsSkip then s!"{nextPos}_s" else posVar
        let failExpr :=
          if retUnit then s!"Lasp.Runtime.packUnitErr ({subErrId} : UInt32) {curP}"
          else s!"Lasp.Runtime.ParseRes.mkErr ({subErrId} : UInt32) {curP}"
        skipLine ++
        renderLiteralChecks cs curP failExpr s!"lit_{k}" 0 indent fun endP ind' =>
          let bindVal := if needNext then s!"{ind'}let {nextVal} := ({valVar}, ())\n" else ""
          s!"{ind'}let {nextPos} := {endP}\n" ++
          bindVal ++
          renderSeqSteps plan ntTys skipFB rest (if needNext then nextVal else "()") nextPos retUnit ind' (k + 1)
      | none =>
        match intLeafInfo plan ntTys skipFB nid with
        | some needsSkip =>
          let skipLine := if needsSkip then s!"{indent}let {nextPos}_s := skipWs bs len hlen {posVar}\n" else ""
          let curP := if needsSkip then s!"{nextPos}_s" else posVar
          let failExpr :=
            if retUnit then s!"Lasp.Runtime.packUnitErr ({subErrId} : UInt32) {curP}"
            else s!"Lasp.Runtime.ParseRes.mkErr ({subErrId} : UInt32) {curP}"
          let subX := if needNext then s!"x_{k}" else "_"
          let bindVal := if needNext then s!"{indent}      let {nextVal} := ({valVar}, {subX})\n" else ""
          skipLine ++
          s!"{indent}if h_{k} : {curP} < len then\n" ++
          s!"{indent}  let b_{k} := Lasp.Runtime.getByte bs len hlen {curP} h_{k}\n" ++
          s!"{indent}  if (48 : UInt8) <= b_{k} && b_{k} <= (57 : UInt8) then\n" ++
          s!"{indent}    Lasp.Runtime.scanParseUIntInline bs len hlen {curP} ({curP} + 1) b_{k} fun {nextPos} {subX} =>\n" ++
          bindVal ++
          renderSeqSteps plan ntTys skipFB rest (if needNext then nextVal else "()") nextPos retUnit (indent ++ "      ") (k + 1) ++
          s!"{indent}  else {failExpr}\n" ++
          s!"{indent}else {failExpr}\n"
        | none =>
          if subUnit then
            let resVar := s!"r_{k}"
            let errProp :=
              if retUnit then resVar
              else s!"Lasp.Runtime.ParseRes.mkErr (Lasp.Runtime.unpackUnitErrId {resVar}) (Lasp.Runtime.unpackUnitErrPos {resVar})"
            let bindVal := if needNext then s!"{indent}let {nextVal} := ({valVar}, ())\n" else ""
            s!"{indent}let {resVar} := nt_{nid} bs len hlen {posVar}\n" ++
            s!"{indent}if Lasp.Runtime.isUnitErr {resVar} then {errProp} else\n" ++
            s!"{indent}let {nextPos} := {resVar}.toUSize\n" ++
            bindVal ++
            renderSeqSteps plan ntTys skipFB rest (if needNext then nextVal else "()") nextPos retUnit indent (k + 1)
          else
            let subX := if needNext then s!"x_{k}" else "_"
            let bindVal := if needNext then s!"{indent}  let {nextVal} := ({valVar}, {subX})\n" else ""
            let errProp :=
              if retUnit then "Lasp.Runtime.packUnitErr eid epos"
              else "Lasp.Runtime.ParseRes.mkErr eid epos"
            s!"{indent}match nt_{nid} bs len hlen {posVar} with\n" ++
            s!"{indent}| Lasp.Runtime.ParseRes.err eid epos => {errProp}\n" ++
            s!"{indent}| Lasp.Runtime.ParseRes.ok {nextPos} {subX} =>\n" ++
            bindVal ++
            renderSeqSteps plan ntTys skipFB rest (if needNext then nextVal else "()") nextPos retUnit (indent ++ "  ") (k + 1)
    | .callLoop lid =>
      let nextPos := s!"p_{k}"
      let nextVal := if needNext then s!"v_{k}" else "_"
      let errProp :=
        if retUnit then "Lasp.Runtime.packUnitErr eid epos"
        else "Lasp.Runtime.ParseRes.mkErr eid epos"
      s!"{indent}match loop_{lid} bs len hlen {posVar} {valVar} with\n" ++
      s!"{indent}| Lasp.Runtime.ParseRes.err eid epos => {errProp}\n" ++
      s!"{indent}| Lasp.Runtime.ParseRes.ok {nextPos} {nextVal} =>\n" ++
      renderSeqSteps plan ntTys skipFB rest (if needNext then nextVal else "()") nextPos retUnit (indent ++ "  ") (k + 1)

/-- Render a single known production/skip/eps action for an NT directly (used for inlining).
    When `preValVar = some v`, skips re-computing `payload` (used for fused single-pass int parsing). -/
private def renderNTAction (plan : CompiledPlan) (ntTys : Array TyDesc) (skipFB : ByteSet)
    (nt : PlanNT) (retUnit : Bool) (hasInlineSkip : Bool)
    (kind : Option AcceptKind) (startVar endVar : String) (indent : String)
    (preValVar : Option String := none) : String :=
  let ntFail :=
    if retUnit then s!"Lasp.Runtime.packUnitErr ({nt.errorId} : UInt32) {startVar}"
    else s!"Lasp.Runtime.ParseRes.mkErr ({nt.errorId} : UInt32) {startVar}"
  match kind with
  | some .skip =>
    if hasInlineSkip then
      match nt.eps with
      | some e =>
        if retUnit then s!"{indent}({startVar}).toUInt64\n"
        else s!"{indent}Lasp.Runtime.ParseRes.ok {startVar} ({e.applySrc "()"})\n"
      | none => s!"{indent}{ntFail}\n"
    else s!"{indent}nt_{nt.ntIdx} bs len hlen {endVar}\n"
  | some (.prod i) =>
    match nt.prods[i]? with
    | some prod =>
      match preValVar with
      | some v =>
        renderSeqSteps plan ntTys skipFB prod.seq v endVar retUnit indent
      | none =>
        if seqNeedsVal retUnit prod.seq then
          let plExpr := renderPayloadExpr prod.payload prod.usesPayload startVar endVar
          s!"{indent}let tokVal := {plExpr}\n" ++
          renderSeqSteps plan ntTys skipFB prod.seq "tokVal" endVar retUnit indent
        else
          renderSeqSteps plan ntTys skipFB prod.seq "()" endVar retUnit indent
    | none => s!"{indent}{ntFail}\n"
  | _ =>
    match nt.eps with
    | some e =>
      if retUnit then s!"{indent}({startVar}).toUInt64\n"
      else s!"{indent}Lasp.Runtime.ParseRes.ok {startVar} ({e.applySrc "()"})\n"
    | none => s!"{indent}{ntFail}\n"

/-- Render the `finish` dispatcher for an NT (dispatching on winning `bestKind`, `tokStart`, `bestPos`). -/
private def renderNTFinish (plan : CompiledPlan) (ntTys : Array TyDesc) (skipFB : ByteSet)
    (nt : PlanNT) (retUnit : Bool) (hasInlineSkip : Bool)
    (kindVar startVar endVar : String) (indent : String) : String :=
  let epsFallback :=
    match nt.eps with
    | some e =>
      if retUnit then s!"({startVar}).toUInt64"
      else s!"Lasp.Runtime.ParseRes.ok {startVar} ({e.applySrc "()"})"
    | none =>
      if retUnit then s!"Lasp.Runtime.packUnitErr ({nt.errorId} : UInt32) {startVar}"
      else s!"Lasp.Runtime.ParseRes.mkErr ({nt.errorId} : UInt32) {startVar}"
  let skipBranch :=
    if hasInlineSkip then ""
    else s!"{indent}| 1 => nt_{nt.ntIdx} bs len hlen {endVar}\n"
  let prodBranches := Id.run do
    let mut acc := ""
    let mut i := 0
    for prod in nt.prods do
      let code := i + 3
      if seqNeedsVal retUnit prod.seq then
        let plExpr := renderPayloadExpr prod.payload prod.usesPayload startVar endVar
        let body := renderSeqSteps plan ntTys skipFB prod.seq "tokVal" endVar retUnit (indent ++ "  ")
        acc := acc ++ s!"{indent}| {code} =>\n{indent}  let tokVal := {plExpr}\n{body}"
      else
        let body := renderSeqSteps plan ntTys skipFB prod.seq "()" endVar retUnit (indent ++ "  ")
        acc := acc ++ s!"{indent}| {code} =>\n{body}"
      i := i + 1
    return acc
  s!"{indent}match {kindVar} with\n" ++
  skipBranch ++
  prodBranches ++
  s!"{indent}| _ => {epsFallback}\n"

/-- Render a single known production/skip/exit action for a Loop directly (used for inlining). -/
private def renderLoopAction (plan : CompiledPlan) (ntTys : Array TyDesc) (skipFB : ByteSet)
    (l : PlanLoop) (elemTy : TyDesc) (hasInlineSkip : Bool)
    (kind : Option AcceptKind) (startVar endVar : String) (indent : String)
    (preValVar : Option String := none) : String :=
  let dropElem := !(actUsesVal l.step)
  let rec emitLoopSeq (steps : List PlanStep) (vVar pVar : String) (ind : String) (k : Nat) : String :=
    match steps with
    | [] =>
      let elemArg :=
        match elemTy with
        | .sum _ _ => s!"({vVar} : {elemTy.render})"
        | _ => vVar
      let nextAcc := l.step.applySrc s!"(acc, {elemArg})"
      s!"{ind}loop_{l.loopIdx} bs len hlen {pVar} ({nextAcc})\n"
    | step :: rest =>
      let needNext := seqNeedsVal dropElem rest
      match step with
      | .map e =>
        if !needNext then
          emitLoopSeq rest "()" pVar ind (k + 1)
        else
          s!"{ind}let v_{k} := {e.applySrc vVar}\n" ++
          emitLoopSeq rest s!"v_{k}" pVar ind (k + 1)
      | .consNT nid =>
        let subErrId := plan.nts[nid]!.errorId
        match literalLeafInfo plan ntTys skipFB nid with
        | some (cs, needsSkip) =>
          let skipLine := if needsSkip then s!"{ind}let p_{k}_s := skipWs bs len hlen {pVar}\n" else ""
          let curP := if needsSkip then s!"p_{k}_s" else pVar
          let failExpr := s!"Lasp.Runtime.ParseRes.mkErr ({subErrId} : UInt32) {curP}"
          skipLine ++
          renderLiteralChecks cs curP failExpr s!"llit_{k}" 0 ind fun endP ind' =>
            let bindVal := if needNext then s!"{ind'}let v_{k} := ({vVar}, ())\n" else ""
            s!"{ind'}let p_{k} := {endP}\n" ++
            bindVal ++
            emitLoopSeq rest (if needNext then s!"v_{k}" else "()") s!"p_{k}" ind' (k + 1)
        | none =>
          match intLeafInfo plan ntTys skipFB nid with
          | some needsSkip =>
            let skipLine := if needsSkip then s!"{ind}let p_{k}_s := skipWs bs len hlen {pVar}\n" else ""
            let curP := if needsSkip then s!"p_{k}_s" else pVar
            let failExpr := s!"Lasp.Runtime.ParseRes.mkErr ({subErrId} : UInt32) {curP}"
            let subX := if needNext then s!"x_{k}" else "_"
            let bindVal := if needNext then s!"{ind}      let v_{k} := ({vVar}, {subX})\n" else ""
            skipLine ++
            s!"{ind}if h_{k} : {curP} < len then\n" ++
            s!"{ind}  let b_{k} := Lasp.Runtime.getByte bs len hlen {curP} h_{k}\n" ++
            s!"{ind}  if (48 : UInt8) <= b_{k} && b_{k} <= (57 : UInt8) then\n" ++
            s!"{ind}    Lasp.Runtime.scanParseUIntInline bs len hlen {curP} ({curP} + 1) b_{k} fun p_{k} {subX} =>\n" ++
            bindVal ++
            emitLoopSeq rest (if needNext then s!"v_{k}" else "()") s!"p_{k}" (ind ++ "      ") (k + 1) ++
            s!"{ind}  else {failExpr}\n" ++
            s!"{ind}else {failExpr}\n"
          | none =>
            let subUnit := ntTys[nid]! == .unit
            if subUnit then
              let bindVal := if needNext then s!"{ind}let v_{k} := ({vVar}, ())\n" else ""
              s!"{ind}let r_{k} := nt_{nid} bs len hlen {pVar}\n" ++
              s!"{ind}if Lasp.Runtime.isUnitErr r_{k} then Lasp.Runtime.ParseRes.mkErr (Lasp.Runtime.unpackUnitErrId r_{k}) (Lasp.Runtime.unpackUnitErrPos r_{k}) else\n" ++
              s!"{ind}let p_{k} := r_{k}.toUSize\n" ++
              bindVal ++
              emitLoopSeq rest (if needNext then s!"v_{k}" else "()") s!"p_{k}" ind (k + 1)
            else
              let subX := if needNext then s!"x_{k}" else "_"
              let bindVal := if needNext then s!"{ind}  let v_{k} := ({vVar}, {subX})\n" else ""
              s!"{ind}match nt_{nid} bs len hlen {pVar} with\n" ++
              s!"{ind}| Lasp.Runtime.ParseRes.err eid epos => Lasp.Runtime.ParseRes.mkErr eid epos\n" ++
              s!"{ind}| Lasp.Runtime.ParseRes.ok p_{k} {subX} =>\n" ++
              bindVal ++
              emitLoopSeq rest (if needNext then s!"v_{k}" else "()") s!"p_{k}" (ind ++ "  ") (k + 1)
      | .callLoop lid =>
        let nextVal := if needNext then s!"v_{k}" else "_"
        s!"{ind}match loop_{lid} bs len hlen {pVar} {vVar} with\n" ++
        s!"{ind}| Lasp.Runtime.ParseRes.err eid epos => Lasp.Runtime.ParseRes.mkErr eid epos\n" ++
        s!"{ind}| Lasp.Runtime.ParseRes.ok p_{k} {nextVal} =>\n" ++
        emitLoopSeq rest (if needNext then nextVal else "()") s!"p_{k}" (ind ++ "  ") (k + 1)
  match kind with
  | some .skip =>
    if hasInlineSkip then s!"{indent}Lasp.Runtime.ParseRes.ok {startVar} acc\n"
    else s!"{indent}loop_{l.loopIdx} bs len hlen {endVar} acc\n"
  | some (.prod i) =>
    match l.prods[i]? with
    | some prod =>
      match preValVar with
      | some v => emitLoopSeq prod.seq v endVar indent 0
      | none =>
        if seqNeedsVal dropElem prod.seq then
          let plExpr := renderPayloadExpr prod.payload prod.usesPayload startVar endVar
          s!"{indent}let tokVal := {plExpr}\n" ++
          emitLoopSeq prod.seq "tokVal" endVar indent 0
        else
          emitLoopSeq prod.seq "()" endVar indent 0
    | none => s!"{indent}Lasp.Runtime.ParseRes.ok {startVar} acc\n"
  | _ => s!"{indent}Lasp.Runtime.ParseRes.ok {startVar} acc\n"

/-- Render the `finish` dispatcher for a Loop (tail-calls `loop_lid` with updated accumulator!). -/
private def renderLoopFinish (plan : CompiledPlan) (ntTys : Array TyDesc) (skipFB : ByteSet)
    (l : PlanLoop) (elemTy : TyDesc) (hasInlineSkip : Bool)
    (kindVar startVar endVar : String) (indent : String) : String :=
  let skipBranch :=
    if hasInlineSkip then ""
    else s!"{indent}| 1 => loop_{l.loopIdx} bs len hlen {endVar} acc\n"
  let prodBranches := Id.run do
    let mut accStr := ""
    let mut i := 0
    for _ in l.prods do
      let code := i + 3
      let body := renderLoopAction plan ntTys skipFB l elemTy hasInlineSkip (some (.prod i)) startVar endVar (indent ++ "  ")
      accStr := accStr ++ s!"{indent}| {code} =>\n{body}"
      i := i + 1
    return accStr
  s!"{indent}match {kindVar} with\n" ++
  skipBranch ++
  prodBranches ++
  s!"{indent}| _ => Lasp.Runtime.ParseRes.ok {startVar} acc\n"

private def acceptKindCode : Option AcceptKind → Nat
  | none => 0
  | some .skip => 1
  | some .reject => 2
  | some (.prod i) => i + 3

/-- Render a chain of `if <cond> then <body_i> else ...` for outgoing DFA transitions. -/
private def renderEdges (edges : List (ByteSet × Nat)) (bVar : String)
    (renderDst : Nat → String) (fallback : String) (indent : String) : GenM String := do
  match edges with
  | [] => return s!"{indent}{fallback}\n"
  | (bs, dst) :: rest =>
    let cond ← renderByteSetCond bs bVar
    let restSrc ← renderEdges rest bVar renderDst fallback indent
    return s!"{indent}if {cond} then {renderDst dst}\n{indent}else\n{restSrc}"

/-- Render a chain of `if <cond> then <body_i> else ...` for outgoing DFA transitions (monadic body). -/
private def renderEdgesM (edges : List (ByteSet × Nat)) (bVar : String)
    (renderDst : Nat → String → GenM String) (fallback : String → GenM String)
    (indent : String) : GenM String := do
  match edges with
  | [] => fallback indent
  | (bs, dst) :: rest =>
    let cond ← renderByteSetCond bs bVar
    let dstBody ← renderDst dst (indent ++ "  ")
    let restSrc ← renderEdgesM rest bVar renderDst fallback indent
    return s!"{indent}if {cond} then\n{dstBody}{indent}else\n{restSrc}"

/-- Emit a standalone shared accumulator-free skip DFA (`skipWs`) for Option B
    `skipRules` (and optional `trailingRejectRules`) as its own independent top-level command
    (outside the grammar's `mutual` blocks). -/
private def renderSkipDFACmd (skipRules trailingRejRules : List PriorityRegex) : GenM String := do
  let activeSkips := skipRules.filter (·.regex != .bot)
  if activeSkips.isEmpty then
    return "@[inline] def skipWs (_bs : ByteArray) (_len : USize) (_hlen : _len = _bs.usize) (pos : USize) : USize := pos\n"
  let dfa := buildDFA [] activeSkips trailingRejRules
  let noRejects := trailingRejRules.isEmpty
  -- Fast path 1: single-class `s+` (2 states: state 0 transitions to state 1 on `s`, state 1 self-loops on `s`)
  if noRejects && dfa.states.size == 2 then
    let st0 := dfa.states[0]!
    let st1 := dfa.states[1]!
    if st0.edges.length == 1 && st0.selfLoop.isNone && st1.edges.isEmpty then
      let (s0, dst0) := st0.edges.head!
      if dst0 == 1 && st1.accept? == some .skip && st1.selfLoop == some s0 then
        let adv ← renderSelfLoopAdvance s0 "pos"
        return s!"@[inline] def skipWs (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (pos : USize) : USize :=\n  {adv}\n"
  -- Fast path 2: `ws+ | commentByte · [^\r\n]*` (3 states: PPM, TOML, Prometheus)
  if noRejects && dfa.states.size == 3 then
    let st0 := dfa.states[0]!
    if st0.edges.length == 2 && st0.selfLoop.isNone then
      let checkPair (eWs eCom : ByteSet × Nat) : Option (UInt8 × UInt64 × UInt8) :=
        let stWs := dfa.states[eWs.2]!
        let stCom := dfa.states[eCom.2]!
        if stWs.edges.isEmpty && stCom.edges.isEmpty &&
           stWs.accept? == some .skip && stCom.accept? == some .skip &&
           stWs.selfLoop == some eWs.1 then
          match ByteSet.synthesizePred eWs.1, eCom.1.toList, stCom.selfLoop with
          | .bitmask64 base mask, [cByte], some comLoop =>
            if comLoop.compl.toList == [10, 13] then some (base, mask, cByte)
            else none
          | _, _, _ => none
        else none
      let e0 := st0.edges[0]!
      let e1 := st0.edges[1]!
      match checkPair e0 e1 |>.orElse (fun _ => checkPair e1 e0) with
      | some (base, mask, cByte) =>
        return s!"@[inline] def skipWs (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (pos : USize) : USize :=\n" ++
               s!"  Lasp.Runtime.scanWsAndLineCommentFast bs len hlen pos ({base.toNat} : UInt8) ({base.toNat} : UInt64) ({mask} : UInt64) ({cByte.toNat} : UInt8)\n"
      | none => pure ()
  -- General multi-state backtracking-safe skip DFA (tracks `bestKind`: 0 = none, 1 = skip, 2 = reject)
  let mut bodyAll := ""
  for st in dfa.states do
    let fnName := s!"skip_s{st.id}"
    let mut body := ""
    let posAfterSelf ← match st.selfLoop with
      | some s =>
        let adv ← renderSelfLoopAdvance s "pos"
        body := body ++ s!"    let pos := {adv}\n"
        pure "pos"
      | none => pure "pos"
    let (bkExpr, bpExpr) :=
      match st.accept? with
      | some .skip => ("(1 : UInt8)", posAfterSelf)
      | some .reject => ("(2 : UInt8)", posAfterSelf)
      | _ => ("bestKind", "bestPos")
    let finishExpr := s!"(if {bkExpr} == (1 : UInt8) then skip_s0 bs len hlen {bpExpr} (0 : UInt8) {bpExpr} {bpExpr} else startPos)"
    if st.edges.isEmpty then
      body := body ++ s!"    {finishExpr}\n"
    else
      let edgesSrc ← renderEdges st.edges "b"
        (fun dst => s!"skip_s{dst} bs len hlen startPos {bkExpr} {bpExpr} ({posAfterSelf} + 1)")
        finishExpr
        "      "
      body := body ++
        s!"    if h : {posAfterSelf} < len then\n" ++
        s!"      let b := Lasp.Runtime.getByte bs len hlen {posAfterSelf} h\n" ++
        edgesSrc ++
        s!"    else\n      {finishExpr}\n"
    let usesBest := match st.accept? with | some .skip | some .reject => false | _ => true
    let bkParam := if usesBest then "bestKind" else "_bestKind"
    let bpParam := if usesBest then "bestPos" else "_bestPos"
    bodyAll := bodyAll ++
      s!"  private partial def {fnName} (bs : ByteArray) (len : USize) (hlen : len = bs.usize) " ++
      s!"(startPos : USize) ({bkParam} : UInt8) ({bpParam} : USize) (pos : USize) : USize :=\n{body}"
  bodyAll := bodyAll ++
    s!"  partial def skipWs (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (pos : USize) : USize :=\n" ++
    s!"    skip_s0 bs len hlen pos (0 : UInt8) pos pos\n"
  return s!"mutual\n{bodyAll}end\n"

/-- Iterative Tarjan's Strongly Connected Components algorithm over `0 .. n-1` restricted
    to `active[u] = true`. Returns SCCs in reverse topological order (callees before callers). -/
private def tarjanSCC (n : Nat) (active : Array Bool) (adj : Array (Array Nat)) :
    Array (Array Nat) := Id.run do
  let mut idx : Array Int := Array.replicate n (-1)
  let mut low : Array Int := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut curIdx : Int := 0
  let mut sccs : Array (Array Nat) := #[]
  for start in [0 : n] do
    if !active[start]! || idx[start]! != -1 then continue
    idx := idx.set! start curIdx
    low := low.set! start curIdx
    curIdx := curIdx + 1
    stack := stack.push start
    onStack := onStack.set! start true
    let mut frames : Array (Nat × Nat) := #[(start, 0)]
    while !frames.isEmpty do
      let (v, ei) := frames.back!
      let nbrs := adj[v]!
      if ei < nbrs.size then
        frames := frames.set! (frames.size - 1) (v, ei + 1)
        let w := nbrs[ei]!
        if idx[w]! == -1 then
          idx := idx.set! w curIdx
          low := low.set! w curIdx
          curIdx := curIdx + 1
          stack := stack.push w
          onStack := onStack.set! w true
          frames := frames.push (w, 0)
        else if onStack[w]! then
          let lv := low[v]!
          let iw := idx[w]!
          if iw < lv then low := low.set! v iw
      else
        frames := frames.pop
        if !frames.isEmpty then
          let p := frames.back!.1
          let lp := low[p]!
          let lv := low[v]!
          if lv < lp then low := low.set! p lv
        if low[v]! == idx[v]! then
          let mut comp : Array Nat := #[]
          let mut donePop := false
          while !donePop && !stack.isEmpty do
            let x := stack.back!
            stack := stack.pop
            onStack := onStack.set! x false
            comp := comp.push x
            if x == v then donePop := true
          sccs := sccs.push comp
  return sccs

/-- Pack `(tag : UInt64, endPos : USize)` into one unboxed `UInt64` (`(tag <<< 48) ||| endPos`). -/
private def packScanRes (tagExpr posExpr : String) : String :=
  s!"(({tagExpr} <<< 48) ||| ({posExpr}).toUInt64)"

/-- Emit a standalone hoisted direct-code DFA scanner function `dfaName` returning
    packed unboxed `UInt64` `(tag <<< 48) ||| endPos` (zero heap allocations, zero
    references to NTs/loops). -/
private def renderHoistedDirectDFA (dfaName : String) (dfa : CompiledDFA) : GenM String := do
  let st0 := dfa.states[0]!
  let inDeg : Array Nat := Id.run do
    let mut deg := Array.replicate dfa.states.size 0
    if 0 < deg.size then deg := deg.set! 0 1
    for st in dfa.states do
      for (_, dst) in st.edges do
        if dst < deg.size then
          deg := deg.set! dst (deg[dst]! + 1)
    return deg

  let rec followChain (cur : Nat) (maxLen : Nat) (acc : List (UInt8 × Nat)) : List (UInt8 × Nat) × Nat :=
    match maxLen with
    | 0 => (acc.reverse, cur)
    | n + 1 =>
      let stC := dfa.states[cur]!
      if cur > 0 && stC.accept?.isNone && stC.selfLoop.isNone && inDeg[cur]! == 1 then
        match stC.edges with
        | [(s, nxt)] =>
          if nxt != cur then
            match s.toList with
            | [c] => followChain nxt n ((c, cur) :: acc)
            | _ => (acc.reverse, cur)
          else (acc.reverse, cur)
        | _ => (acc.reverse, cur)
      else (acc.reverse, cur)

  let collapsedStates : Array Bool := Id.run do
    let mut reachable := Array.replicate dfa.states.size false
    if 0 < reachable.size then reachable := reachable.set! 0 true
    let mut queue : Array Nat := #[0]
    let mut head := 0
    while head < queue.size do
      let sid := queue[head]!
      head := head + 1
      let st := dfa.states[sid]!
      for (_, dst) in st.edges do
        let (_, finalDst) := followChain dst 8 []
        if finalDst < reachable.size && !reachable[finalDst]! then
          reachable := reachable.set! finalDst true
          queue := queue.push finalDst
    return reachable.map (!·)

  let activeStates : Array Bool := Id.run do
    let mut act := Array.replicate dfa.states.size false
    for st in dfa.states do
      if st.id == 0 || (!st.edges.isEmpty && !collapsedStates[st.id]!) then
        act := act.set! st.id true
    return act

  -- Build call graph over emitted DFA state functions (`0` = entry `dfaName`)
  let stateAdj : Array (Array Nat) := Id.run do
    let mut g : Array (Array Nat) := Array.replicate dfa.states.size #[]
    for st in dfa.states do
      if !activeStates[st.id]! then continue
      for (_, dst) in st.edges do
        let (_, finalDst) := followChain dst 8 []
        if activeStates[finalDst]! && !(g[st.id]!.contains finalDst) then
          g := g.set! st.id (g[st.id]!.push finalDst)
    return g

  -- Check if any emitted state can reach itself (self-edge or multi-node cycle)
  let stateSCCs := tarjanSCC dfa.states.size activeStates stateAdj
  let isCyclic := stateSCCs.any fun comp =>
    comp.size > 1 || (comp.size == 1 && (stateAdj[comp[0]!]!.contains comp[0]!))

  let hasHelpers := dfa.states.any fun st =>
    st.id > 0 && activeStates[st.id]!
  let useMutual := hasHelpers && isCyclic
  let ind0 := if useMutual then "  " else ""
  let ind1 := ind0 ++ "  "
  let ind2 := ind1 ++ "  "

  let renderTransitionFinal (dst : Nat) (nextPosExpr : String) (bkExpr bpExpr : String) (ind : String) : GenM String := do
    let stD := dfa.states[dst]!
    if dst > 0 && stD.edges.isEmpty then
      let (endExpr, prefixLine) ← match stD.selfLoop with
        | some s =>
          let adv ← renderSelfLoopAdvance s nextPosExpr
          pure ("endP", s!"{ind}let endP := {adv}\n")
        | none => pure (nextPosExpr, "")
      if !dfa.needsLongestMatch then
        let code := acceptKindCode stD.accept?
        let ep := if stD.accept?.isSome then endExpr else "tokStart"
        return s!"{prefixLine}{ind}{packScanRes s!"({code} : UInt64)" ep}\n"
      else
        let (bkD, bpD) :=
          match stD.accept? with
          | some k => (s!"({acceptKindCode (some k)} : UInt64)", endExpr)
          | none => (bkExpr, bpExpr)
        return s!"{prefixLine}{ind}{packScanRes bkD bpD}\n"
    else
      if !dfa.needsLongestMatch then
        return s!"{ind}{dfaName}_s{dst} bs len hlen tokStart {nextPosExpr}\n"
      else
        return s!"{ind}{dfaName}_s{dst} bs len hlen tokStart {bkExpr} {bpExpr} {nextPosExpr}\n"

  let renderTransition (dst : Nat) (nextPosExpr : String) (bkExpr bpExpr : String) (ind : String) : GenM String := do
    let (chainSteps, finalDst) := followChain dst 8 []
    if chainSteps.isEmpty then
      renderTransitionFinal dst nextPosExpr bkExpr bpExpr ind
    else
      let failCall :=
        if !dfa.needsLongestMatch then
          packScanRes "(0 : UInt64)" "tokStart"
        else
          packScanRes bkExpr bpExpr
      let cs := chainSteps.map (·.1)
      let tailBody ← renderTransitionFinal finalDst "cp_end" bkExpr bpExpr (ind ++ String.ofList (List.replicate (cs.length * 4) ' '))
      let rec emitChecks (bytes : List UInt8) (curP : String) (k : Nat) (curInd : String) : String :=
        match bytes with
        | [] => s!"{curInd}let cp_end := {curP}\n" ++ tailBody
        | c :: rest =>
          s!"{curInd}if hc_{k} : {curP} < len then\n" ++
          s!"{curInd}  if Lasp.Runtime.getByte bs len hlen {curP} hc_{k} == ({c.toNat} : UInt8) then\n" ++
          emitChecks rest s!"({curP} + 1)" (k + 1) (curInd ++ "    ") ++
          s!"{curInd}  else {failCall}\n" ++
          s!"{curInd}else {failCall}\n"
      return emitChecks cs nextPosExpr 0 ind

  let renderHelperState (st : DFAState) (defHdr : String) : GenM String := do
    let fnName := s!"{dfaName}_s{st.id}"
    let mut body := ""
    let posAfterSelf ← match st.selfLoop with
      | some s =>
        let adv ← renderSelfLoopAdvance s "pos"
        body := body ++ s!"{ind1}let pos := {adv}\n"
        pure "pos"
      | none => pure "pos"
    if !dfa.needsLongestMatch then
      let failRet := packScanRes "(0 : UInt64)" "tokStart"
      let edgesSrc ← renderEdgesM st.edges "b"
        (fun dst ind => renderTransition dst s!"({posAfterSelf} + 1)" "(0 : UInt64)" "tokStart" ind)
        (fun ind => return s!"{ind}{failRet}\n")
        ind2
      body := body ++
        s!"{ind1}if h : {posAfterSelf} < len then\n" ++
        s!"{ind2}let b := Lasp.Runtime.getByte bs len hlen {posAfterSelf} h\n" ++
        edgesSrc ++
        s!"{ind1}else\n{ind2}{failRet}\n"
      return s!"{ind0}{defHdr} {fnName} (bs : ByteArray) (len : USize) (hlen : len = bs.usize) " ++
             s!"(tokStart : USize) (pos : USize) : UInt64 :=\n{body}"
    else
      let (bkExpr, bpExpr) :=
        match st.accept? with
        | some k => (s!"({acceptKindCode (some k)} : UInt64)", posAfterSelf)
        | none => ("bestKind", "bestPos")
      let finRet := packScanRes bkExpr bpExpr
      let edgesSrc ← renderEdgesM st.edges "b"
        (fun dst ind => renderTransition dst s!"({posAfterSelf} + 1)" bkExpr bpExpr ind)
        (fun ind => return s!"{ind}{finRet}\n")
        ind2
      body := body ++
        s!"{ind1}if h : {posAfterSelf} < len then\n" ++
        s!"{ind2}let b := Lasp.Runtime.getByte bs len hlen {posAfterSelf} h\n" ++
        edgesSrc ++
        s!"{ind1}else\n{ind2}{finRet}\n"
      let bkParam := if st.accept?.isSome then "_bestKind" else "bestKind"
      let bpParam := if st.accept?.isSome then "_bestPos" else "bestPos"
      return s!"{ind0}{defHdr} {fnName} (bs : ByteArray) (len : USize) (hlen : len = bs.usize) " ++
             s!"(tokStart : USize) ({bkParam} : UInt64) ({bpParam} : USize) (pos : USize) : UInt64 :=\n{body}"

  let renderEntry (defHdr : String) : GenM String := do
    let mut entryBody := ""
    let posAfterSelf ← match st0.selfLoop with
      | some s =>
        let adv ← renderSelfLoopAdvance s "tokStart"
        entryBody := entryBody ++ s!"{ind1}let pos := {adv}\n"
        pure "pos"
      | none => pure "tokStart"
    if !dfa.needsLongestMatch then
      match st0.accept? with
      | some k =>
        let code := acceptKindCode (some k)
        entryBody := entryBody ++ s!"{ind1}{packScanRes s!"({code} : UInt64)" posAfterSelf}\n"
      | none =>
        let failRet := packScanRes "(0 : UInt64)" "tokStart"
        if st0.edges.isEmpty then
          entryBody := entryBody ++ s!"{ind1}{failRet}\n"
        else
          let edgesSrc ← renderEdgesM st0.edges "b"
            (fun dst ind => renderTransition dst s!"({posAfterSelf} + 1)" "(0 : UInt64)" "tokStart" ind)
            (fun ind => return s!"{ind}{failRet}\n")
            ind2
          entryBody := entryBody ++
            s!"{ind1}if h : {posAfterSelf} < len then\n" ++
            s!"{ind2}let b := Lasp.Runtime.getByte bs len hlen {posAfterSelf} h\n" ++
            edgesSrc ++
            s!"{ind1}else\n{ind2}{failRet}\n"
    else
      let (bkExpr, bpExpr) :=
        match st0.accept? with
        | some k => (s!"({acceptKindCode (some k)} : UInt64)", posAfterSelf)
        | none => ("(0 : UInt64)", "tokStart")
      let finRet := packScanRes bkExpr bpExpr
      if st0.edges.isEmpty then
        entryBody := entryBody ++ s!"{ind1}{finRet}\n"
      else
        let edgesSrc ← renderEdgesM st0.edges "b"
          (fun dst ind => renderTransition dst s!"({posAfterSelf} + 1)" bkExpr bpExpr ind)
          (fun ind => return s!"{ind}{finRet}\n")
          ind2
        entryBody := entryBody ++
          s!"{ind1}if h : {posAfterSelf} < len then\n" ++
          s!"{ind2}let b := Lasp.Runtime.getByte bs len hlen {posAfterSelf} h\n" ++
          edgesSrc ++
          s!"{ind1}else\n{ind2}{finRet}\n"
    return s!"{ind0}{defHdr} {dfaName} (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (tokStart : USize) : UInt64 :=\n{entryBody}"

  if useMutual then
    let mut out := ""
    for st in dfa.states do
      if st.id == 0 || !activeStates[st.id]! then continue
      out := out ++ (← renderHelperState st "private partial def")
    out := out ++ (← renderEntry "private partial def")
    return s!"mutual\n{out}end\n"
  else
    -- Acyclic DFA: emit helper states in reverse topological order (callees before callers)
    -- as plain `def`s (inlining single-use helpers and tiny ≤ 6-state scanners!)
    let mut out := ""
    for comp in stateSCCs do
      for sid in comp do
        if sid == 0 then continue
        let st := dfa.states[sid]!
        let hdr := if inDeg[sid]! == 1 then "@[inline] private def" else "private def"
        out := out ++ (← renderHelperState st hdr) ++ "\n"
    let entryHdr := if dfa.states.size <= 6 then "@[inline] private def" else "private def"
    out := out ++ (← renderEntry entryHdr)
    return out

/-- Hex-encode a `ByteArray` into lowercase ASCII hex digits (2 chars per byte). -/
private def bytesToHex (bs : ByteArray) : String := Id.run do
  let hexChar (n : UInt8) : Char :=
    if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)
  let mut out : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [0 : bs.size] do
    let b := bs[i]!
    out := out.push (hexChar (b >>> 4))
    out := out.push (hexChar (b &&& 0x0F))
  return String.ofList out.toList

/-- Emit a compact byte-table DFA (`TableDFA` for `< 255` states/tags, or `TableDFA16`
    fallback) with column-merged minimal byte equivalence classes.
    Returns `(tableDefCmd, scannerDefCmd)`. -/
private def renderHoistedTableDFA (dfaName : String) (tblName : String) (dfa : CompiledDFA) :
    String × String := Id.run do
  let n := dfa.states.size
  let (rawClasses, repBytes) := dfaByteClasses dfa
  let rawK := rawClasses.size
  -- Build raw transition table `rawTrans[s * rawK + c]` (sentinel `n` = dead)
  let mut rawTrans : Array Nat := Array.replicate (n * rawK) n
  for s in [0 : n] do
    let st := dfa.states[s]!
    let rowBase := s * rawK
    for c in [0 : rawK] do
      let b := repBytes[c]!
      let dst? : Option Nat :=
        match st.selfLoop with
        | some sl => if sl.mem b then some s else none
        | none => none
      match dst? with
      | some d => rawTrans := rawTrans.set! (rowBase + c) d
      | none =>
        for (es, dst) in st.edges do
          if es.mem b then
            rawTrans := rawTrans.set! (rowBase + c) dst
            break
  -- Column-merge byte equivalence classes with identical transition columns across all states
  let mut colToCls : Std.HashMap (Array Nat) Nat := {}
  let mut mergedCols : Array (Array Nat) := #[]
  let mut rawToMerged : Array Nat := Array.replicate rawK 0
  for c in [0 : rawK] do
    let mut col : Array Nat := Array.mkEmpty n
    for s in [0 : n] do
      col := col.push rawTrans[s * rawK + c]!
    match colToCls.get? col with
    | some mc => rawToMerged := rawToMerged.set! c mc
    | none =>
      let mc := mergedCols.size
      colToCls := colToCls.insert col mc
      mergedCols := mergedCols.push col
      rawToMerged := rawToMerged.set! c mc
  let numClasses := mergedCols.size
  -- Build 256-byte `eqClass` table
  let mut eqArr : Array UInt8 := Array.replicate 256 0
  for c in [0 : rawK] do
    let mc := UInt8.ofNat rawToMerged[c]!
    let bs := rawClasses[c]!
    for i in [0 : 256] do
      if bs.mem (UInt8.ofNat i) then
        eqArr := eqArr.set! i mc
  let eqHex := bytesToHex (ByteArray.mk eqArr)
  -- Determine max accept tag
  let mut maxTag := 0
  for st in dfa.states do
    let t := acceptKindCode st.accept?
    if t > maxTag then maxTag := t
  let use16 := n >= 255 || maxTag >= 255
  if !use16 then
    let mut transArr : Array UInt8 := Array.mkEmpty (n * numClasses)
    for s in [0 : n] do
      for c in [0 : numClasses] do
        let d := mergedCols[c]![s]!
        transArr := transArr.push (if d < n then UInt8.ofNat d else 255)
    let mut accArr : Array UInt8 := Array.mkEmpty n
    for s in [0 : n] do
      accArr := accArr.push (UInt8.ofNat (acceptKindCode dfa.states[s]!.accept?))
    let transHex := bytesToHex (ByteArray.mk transArr)
    let accHex := bytesToHex (ByteArray.mk accArr)
    let tblCmd :=
      s!"private def {tblName} : Lasp.Runtime.TableDFA :=\n" ++
      s!"  Lasp.Runtime.mkTableDFA ({n} : USize) ({numClasses} : USize) \"{eqHex}\" \"{transHex}\" \"{accHex}\"\n"
    let fnCmd :=
      s!"@[inline] private def {dfaName} (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (tokStart : USize) : UInt64 :=\n" ++
      s!"  Lasp.Runtime.runTableDFA {tblName} bs len hlen tokStart\n"
    return (tblCmd, fnCmd)
  else
    let mut transArr : Array UInt8 := Array.mkEmpty (2 * n * numClasses)
    for s in [0 : n] do
      for c in [0 : numClasses] do
        let d := mergedCols[c]![s]!
        let v := if d < n then d else 65535
        transArr := transArr.push (UInt8.ofNat (v &&& 0xFF))
        transArr := transArr.push (UInt8.ofNat ((v >>> 8) &&& 0xFF))
    let mut accArr : Array UInt8 := Array.mkEmpty (2 * n)
    for s in [0 : n] do
      let v := acceptKindCode dfa.states[s]!.accept?
      accArr := accArr.push (UInt8.ofNat (v &&& 0xFF))
      accArr := accArr.push (UInt8.ofNat ((v >>> 8) &&& 0xFF))
    let transHex := bytesToHex (ByteArray.mk transArr)
    let accHex := bytesToHex (ByteArray.mk accArr)
    let tblCmd :=
      s!"private def {tblName} : Lasp.Runtime.TableDFA16 :=\n" ++
      s!"  Lasp.Runtime.mkTableDFA16 ({n} : USize) ({numClasses} : USize) \"{eqHex}\" \"{transHex}\" \"{accHex}\"\n"
    let fnCmd :=
      s!"@[inline] private def {dfaName} (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (tokStart : USize) : UInt64 :=\n" ++
      s!"  Lasp.Runtime.runTableDFA16 {tblName} bs len hlen tokStart\n"
    return (tblCmd, fnCmd)

/-- Count how many Lean state functions `renderHoistedDirectDFA` would actually emit
    (excluding inlined leaf states and collapsed single-use literal chains). -/
private def directEmittedStateCount (dfa : CompiledDFA) : Nat := Id.run do
  let n := dfa.states.size
  if n == 0 then return 0
  let mut inDeg := Array.replicate n 0
  inDeg := inDeg.set! 0 1
  for st in dfa.states do
    for (_, dst) in st.edges do
      if dst < n then
        inDeg := inDeg.set! dst (inDeg[dst]! + 1)
  let rec follow (cur : Nat) (maxLen : Nat) : Nat :=
    match maxLen with
    | 0 => cur
    | k + 1 =>
      let stC := dfa.states[cur]!
      if cur > 0 && stC.accept?.isNone && stC.selfLoop.isNone && inDeg[cur]! == 1 then
        match stC.edges with
        | [(s, nxt)] =>
          if nxt != cur then
            match s.toList with
            | [_] => follow nxt k
            | _ => cur
          else cur
        | _ => cur
      else cur
  let mut reachable := Array.replicate n false
  reachable := reachable.set! 0 true
  let mut queue : Array Nat := #[0]
  let mut head := 0
  while head < queue.size do
    let sid := queue[head]!
    head := head + 1
    let st := dfa.states[sid]!
    for (_, dst) in st.edges do
      let finalDst := follow dst 8
      if finalDst < n && !reachable[finalDst]! then
        reachable := reachable.set! finalDst true
        queue := queue.push finalDst
  let mut count := 0
  for st in dfa.states do
    if st.id == 0 || (!st.edges.isEmpty && reachable[st.id]!) then
      count := count + 1
  return count

/-- Intern a minimized `CompiledDFA` into the deduplicated hoisted scanner table, returning its name.
    Uses direct Lean code when the effective emitted state count is `≤ opts.maxDirectStates`,
    and compact byte-table DFA (`Lasp.Runtime.runTableDFA`) when larger. -/
private def internHoistedDFA (opts : CompileOptions) (dfa : CompiledDFA) : GenM String := do
  let st ← get
  match st.dfaCache.get? dfa with
  | some name => return name
  | none =>
    let idx := st.dfaCmds.size
    let name := s!"dfa_{idx}"
    -- Reserve the slot first so nested calls (if any) see consistent numbering
    set ({ st with dfaCache := st.dfaCache.insert dfa name, dfaCmds := st.dfaCmds.push "" } : GenState)
    if directEmittedStateCount dfa <= opts.maxDirectStates then
      let cmd ← renderHoistedDirectDFA name dfa
      let st' ← get
      set ({ st' with dfaCmds := st'.dfaCmds.set! idx cmd } : GenState)
    else
      let tblName := s!"dfaTbl_{idx}"
      let (tblCmd, fnCmd) := renderHoistedTableDFA name tblName dfa
      let st' ← get
      set ({ st' with
        dfaTblCmds := st'.dfaTblCmds.push tblCmd
        dfaCmds := st'.dfaCmds.set! idx fnCmd } : GenState)
    return name

/-- Emit a single NT or Loop definition.
    - 1-hop DFAs stay inlined directly inside `prefixName` (preserving zero-overhead
      `scanParseUIntInline` and zero `kind` dispatch on dyck/sexp/ppm/delimiters).
    - Multi-hop DFAs call a deduplicated hoisted scanner `dfa_<id>` returning packed `UInt64`,
      keeping the grammar's NT/Loop SCC blocks tiny and fast to elaborate. -/
private def renderUnitDef
    (opts : CompileOptions)
    (prefixName : String)
    (extraParams : String)
    (retTyStr : String)
    (prods : List PlanProd)
    (dfa : CompiledDFA)
    (finishFn : String → String → String → String → String)
    (actionFn : Option AcceptKind → String → String → String → Option String → String)
    (useSharedSkip : Bool)
    (baseIndent : String) : GenM String := do
  let st0 := dfa.states[0]!
  let isOneHop := st0.selfLoop.isNone && st0.accept?.isNone &&
    dfa.states.all (fun st => st.id == 0 || st.edges.isEmpty)
  let ind1 := baseIndent ++ "  "
  let ind2 := ind1 ++ "  "
  let posInit :=
    if useSharedSkip then s!"{ind1}let pos := skipWs bs len hlen pos\n" else ""
  if isOneHop then
    let mut body := posInit
    body := body ++ s!"{ind1}let tokStart := pos\n"
    if st0.edges.isEmpty then
      body := body ++ actionFn none "tokStart" "tokStart" ind1 none
    else
      let renderLeaf (edgeSet : ByteSet) (dst : Nat) (ind : String) : GenM String := do
        let stD := dfa.states[dst]!
        match stD.selfLoop with
        | some s =>
          let isFusedInt : Bool :=
            edgeSet == digitByteSet && s == digitByteSet &&
            match stD.accept? with
            | some (.prod i) =>
              match prods[i]? with
              | some p => p.payload == .int && p.usesPayload
              | none => false
            | _ => false
          if isFusedInt then
            let actBody := actionFn stD.accept? "tokStart" "endPos" (ind ++ "  ") (some "tokVal")
            return s!"{ind}Lasp.Runtime.scanParseUIntInline bs len hlen tokStart (pos + 1) b fun endPos tokVal =>\n{actBody}"
          else
            let adv ← renderSelfLoopAdvance s "(pos + 1)"
            let actBody := actionFn stD.accept? "tokStart" "endPos" ind none
            return s!"{ind}let endPos := {adv}\n{actBody}"
        | none =>
          let actBody := actionFn stD.accept? "tokStart" "(pos + 1)" ind none
          return actBody
      let rec renderOneHopEdges (edges : List (ByteSet × Nat)) (ind : String) : GenM String := do
        match edges with
        | [] => return actionFn none "tokStart" "tokStart" ind none
        | (bs, dst) :: rest =>
          let cond ← renderByteSetCond bs "b"
          let dstBody ← renderLeaf bs dst (ind ++ "  ")
          let restSrc ← renderOneHopEdges rest ind
          return s!"{ind}if {cond} then\n{dstBody}{ind}else\n{restSrc}"
      let edgesSrc ← renderOneHopEdges st0.edges ind2
      let eofFallback := actionFn none "tokStart" "tokStart" ind2 none
      body := body ++
        s!"{ind1}if h : pos < len then\n" ++
        s!"{ind2}let b := Lasp.Runtime.getByte bs len hlen pos h\n" ++
        edgesSrc ++
        s!"{ind1}else\n{eofFallback}"
    return s!"{baseIndent}partial def {prefixName} (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (pos : USize){extraParams} : {retTyStr} :=\n{body}"
  else
    let dfaName ← internHoistedDFA opts dfa
    let finBody := finishFn "kind" "tokStart" "endPos" ind1
    let body :=
      posInit ++
      s!"{ind1}let tokStart := pos\n" ++
      s!"{ind1}let scanRes := {dfaName} bs len hlen tokStart\n" ++
      s!"{ind1}let kind : UInt32 := (scanRes >>> 48).toUInt32\n" ++
      s!"{ind1}let endPos : USize := (scanRes &&& (0x0000FFFFFFFFFFFF : UInt64)).toUSize\n" ++
      finBody
    return s!"{baseIndent}partial def {prefixName} (bs : ByteArray) (len : USize) (hlen : len = bs.usize) (pos : USize){extraParams} : {retTyStr} :=\n{body}"

/-- Serialize an `ErrorItem` into Lean source for the static precompiled `errorTable`. -/
private def renderErrorItem : ErrorItem → String
  | .token s => s!"Lasp.ErrorItem.token {reprStr s}"
  | .label s => s!"Lasp.ErrorItem.label {reprStr s}"
  | .eof     => "Lasp.ErrorItem.eof"

/-- Serialize `plan.errorTable` as a static Lean `Array (List Lasp.ErrorItem)` constant. -/
private def renderErrorTableCmd (tbl : Array (List ErrorItem)) : String :=
  let elems := tbl.toList.map fun items =>
    "[" ++ String.intercalate ", " (items.map renderErrorItem) ++ "]"
  s!"private def errorTable : Array (List Lasp.ErrorItem) := #[" ++
  String.intercalate ", " elems ++ "]\n"

/-- Generate the list of individual Lean 4 top-level commands for
    `compile_parser <fnName> (<lex>, <gram>)`, with hoisted deduplicated DFAs,
    Tarjan SCC-split NT/Loop definitions, and zero-recompilation static `errorTable`. -/
def generateParserCommands (fnName : String) (_lexTermSrc _gramTermSrc : String)
    (startTySrc : String) (plan : CompiledPlan) (prefixMode : Bool := false)
    (opts : CompileOptions := {}) : Array String × Nat :=
  let (ntTys, loopAccTys, loopElemTys) := inferPlanTypes plan startTySrc
  let nsName := s!"LaspGen_{fnName}"
  let skipFB := firstBytes plan.rawSkipRegex
  let numNTs := plan.nts.size
  let numLoops := plan.loops.size
  let totalNodes := numNTs + numLoops
  -- Compute reachable NTs and Loops from `plan.startNT` to avoid emitting dead states
  let (reachNTs, reachLoops) : Array Bool × Array Bool := Id.run do
    let mut rN := Array.replicate numNTs false
    let mut rL := Array.replicate numLoops false
    let mut qN : Array Nat := #[plan.startNT]
    let mut qL : Array Nat := #[]
    if plan.startNT < rN.size then
      rN := rN.set! plan.startNT true
    let mut headN := 0
    let mut headL := 0
    while headN < qN.size || headL < qL.size do
      while headN < qN.size do
        let nid := qN[headN]!
        headN := headN + 1
        let nt := plan.nts[nid]!
        for prod in nt.prods do
          for step in prod.seq do
            match step with
            | .consNT sub =>
              if sub < rN.size && !rN[sub]! then
                rN := rN.set! sub true
                qN := qN.push sub
            | .callLoop lid =>
              if lid < rL.size && !rL[lid]! then
                rL := rL.set! lid true
                qL := qL.push lid
            | .map _ => pure ()
      while headL < qL.size do
        let lid := qL[headL]!
        headL := headL + 1
        let l := plan.loops[lid]!
        for prod in l.prods do
          for step in prod.seq do
            match step with
            | .consNT sub =>
              if sub < rN.size && !rN[sub]! then
                rN := rN.set! sub true
                qN := qN.push sub
            | .callLoop lid2 =>
              if lid2 < rL.size && !rL[lid2]! then
                rL := rL.set! lid2 true
                qL := qL.push lid2
            | .map _ => pure ()
    return (rN, rL)
  -- Determine which NTs/Loops are emitted as standalone functions (excluding inlined leaf NTs)
  let active : Array Bool := Id.run do
    let mut act := Array.replicate totalNodes false
    for nt in plan.nts do
      if reachNTs[nt.ntIdx]! then
        let isInlined :=
          nt.ntIdx != plan.startNT &&
          ((literalLeafInfo plan ntTys skipFB nt.ntIdx).isSome ||
           (intLeafInfo plan ntTys skipFB nt.ntIdx).isSome)
        if !isInlined then
          act := act.set! nt.ntIdx true
    for l in plan.loops do
      if reachLoops[l.loopIdx]! then
        act := act.set! (numNTs + l.loopIdx) true
    return act
  -- Build call graph over emitted nodes and compute Tarjan SCCs (callees before callers)
  let adj : Array (Array Nat) := Id.run do
    let mut g : Array (Array Nat) := Array.replicate totalNodes #[]
    let addEdge (u v : Nat) (gr : Array (Array Nat)) : Array (Array Nat) :=
      if active[v]! && !(gr[u]!.contains v) then gr.set! u (gr[u]!.push v) else gr
    for nt in plan.nts do
      if active[nt.ntIdx]! then
        for prod in nt.prods do
          for step in prod.seq do
            match step with
            | .consNT sub => g := addEdge nt.ntIdx sub g
            | .callLoop lid => g := addEdge nt.ntIdx (numNTs + lid) g
            | .map _ => pure ()
    for l in plan.loops do
      let u := numNTs + l.loopIdx
      if active[u]! then
        for prod in l.prods do
          for step in prod.seq do
            match step with
            | .consNT sub => g := addEdge u sub g
            | .callLoop lid => g := addEdge u (numNTs + lid) g
            | .map _ => pure ()
    return g
  let sccs := tarjanSCC totalNodes active adj
  let genAction : GenM (String × Array String × Nat) := do
    let mut totalStates := 0
    -- 1. Standalone skipWs command (with Option B raw skipRules & trailingRejectRules)
    let skipCmd ← renderSkipDFACmd plan.skipRules plan.trailingRejectRules
    -- 2. Emit SCCs in reverse topological order (callees before callers)
    let mut sccCmds : Array String := Array.mkEmpty sccs.size
    for comp in sccs do
      let isMutual := comp.size > 1
      let baseIndent := if isMutual then "  " else ""
      let mut blockSrc := ""
      for node in comp do
        if node < numNTs then
          let nt := plan.nts[node]!
          let prodRules := nt.prods.map fun p => PriorityRegex.mk p.priority p.rawRegex
          let rejUnion := unionPriorityRegexes nt.rejectRules
          let nonSkipAll := prodRules.foldl (fun acc pr => Regex.mkAlt acc pr.regex) rejUnion
          let canFactorSkip :=
            !nt.skipRules.isEmpty &&
            nt.skipRules == plan.skipRules &&
            plan.trailingRejectRules.isEmpty &&
            plan.rawSkipRegex != .bot &&
            !hasSkipPrefixConflict plan.rawSkipRegex nonSkipAll
          let dfaSkips := if canFactorSkip then [] else nt.skipRules
          let dfa := buildDFA prodRules dfaSkips nt.rejectRules
          totalStates := totalStates + dfa.states.size
          let retUnit := ntTys[nt.ntIdx]! == .unit
          let retTyStr :=
            if retUnit then "UInt64"
            else s!"Lasp.Runtime.ParseRes ({ntTys[nt.ntIdx]!.render})"
          let ntSrc ← renderUnitDef opts s!"nt_{nt.ntIdx}" "" retTyStr nt.prods dfa
            (renderNTFinish plan ntTys skipFB nt retUnit canFactorSkip)
            (fun k s e ind pre => renderNTAction plan ntTys skipFB nt retUnit canFactorSkip k s e ind pre)
            canFactorSkip baseIndent
          blockSrc := blockSrc ++ ntSrc
        else
          let lid := node - numNTs
          let l := plan.loops[lid]!
          let prodRules := l.prods.map fun p => PriorityRegex.mk p.priority p.rawRegex
          let rejUnion := unionPriorityRegexes l.rejectRules
          let nonSkipAll := prodRules.foldl (fun acc pr => Regex.mkAlt acc pr.regex) rejUnion
          let canFactorSkip :=
            !l.skipRules.isEmpty &&
            l.skipRules == plan.skipRules &&
            plan.trailingRejectRules.isEmpty &&
            plan.rawSkipRegex != .bot &&
            !hasSkipPrefixConflict plan.rawSkipRegex nonSkipAll
          let dfaSkips := if canFactorSkip then [] else l.skipRules
          let dfa := buildDFA prodRules dfaSkips l.rejectRules
          totalStates := totalStates + dfa.states.size
          let accTyStr := loopAccTys[l.loopIdx]!.render
          let retTyStr := s!"Lasp.Runtime.ParseRes ({accTyStr})"
          let elemTy := loopElemTys[l.loopIdx]!
          let loopSrc ← renderUnitDef opts s!"loop_{l.loopIdx}" s!" (acc : {accTyStr})" retTyStr l.prods dfa
            (renderLoopFinish plan ntTys skipFB l elemTy canFactorSkip)
            (fun k s e ind pre => renderLoopAction plan ntTys skipFB l elemTy canFactorSkip k s e ind pre)
            canFactorSkip baseIndent
          blockSrc := blockSrc ++ loopSrc
      if isMutual then
        sccCmds := sccCmds.push s!"mutual\n{blockSrc}end\n"
      else
        sccCmds := sccCmds.push blockSrc
    return (skipCmd, sccCmds, totalStates)
  let ((skipCmd, sccCmds, totalStates), genSt) := genAction.run {}
  let startUnit := ntTys[plan.startNT]! == .unit
  let errTblCmd := renderErrorTableCmd plan.errorTable
  let coldDecl :=
    "@[noinline] def coldError (bs : ByteArray) (errId : UInt32) (errPos : USize) : Lasp.ParseError :=\n" ++
    "  Lasp.Runtime.mkParseError bs errorTable errId errPos\n"
  let entryDecl :=
    if prefixMode then
      let runPrefix :=
        if startUnit then
          s!"  let res := {nsName}.nt_{plan.startNT} bs len rfl startPos\n" ++
          s!"  if Lasp.Runtime.isUnitErr res then\n" ++
          s!"    Except.error ({nsName}.coldError bs (Lasp.Runtime.unpackUnitErrId res) (Lasp.Runtime.unpackUnitErrPos res))\n" ++
          s!"  else Except.ok ((), res.toUSize)\n"
        else
          s!"  match {nsName}.nt_{plan.startNT} bs len rfl startPos with\n" ++
          s!"  | Lasp.Runtime.ParseRes.ok endPos val => Except.ok (val, endPos)\n" ++
          s!"  | Lasp.Runtime.ParseRes.err eid epos => Except.error ({nsName}.coldError bs eid epos)\n"
      s!"def {fnName} (bs : ByteArray) (startPos : USize := 0) : Except Lasp.ParseError (({startTySrc}) × USize) :=\n" ++
      s!"  let len := bs.usize\n" ++
      runPrefix
    else
      let runStart :=
        if startUnit then
          s!"  let res := {nsName}.nt_{plan.startNT} bs len rfl 0\n" ++
          s!"  if Lasp.Runtime.isUnitErr res then\n" ++
          s!"    Except.error ({nsName}.coldError bs (Lasp.Runtime.unpackUnitErrId res) (Lasp.Runtime.unpackUnitErrPos res))\n" ++
          s!"  else\n" ++
          s!"    let finalPos := {nsName}.skipWs bs len rfl res.toUSize\n" ++
          s!"    if finalPos == len then Except.ok ()\n" ++
          s!"    else Except.error (Lasp.ParseError.make bs finalPos.toNat [Lasp.ErrorItem.eof])\n"
        else
          s!"  match {nsName}.nt_{plan.startNT} bs len rfl 0 with\n" ++
          s!"  | Lasp.Runtime.ParseRes.ok endPos val =>\n" ++
          s!"    let finalPos := {nsName}.skipWs bs len rfl endPos\n" ++
          s!"    if finalPos == len then Except.ok val\n" ++
          s!"    else Except.error (Lasp.ParseError.make bs finalPos.toNat [Lasp.ErrorItem.eof])\n" ++
          s!"  | Lasp.Runtime.ParseRes.err eid epos =>\n" ++
          s!"    Except.error ({nsName}.coldError bs eid epos)\n"
      s!"def {fnName} (bs : ByteArray) : Except Lasp.ParseError ({startTySrc}) :=\n" ++
      s!"  let len := bs.usize\n" ++
      runStart
  -- Assemble independent top-level commands in dependency order
  let cmds : Array String := Id.run do
    let mut cmds : Array String := #[s!"namespace {nsName}\n"]
    for (name, bset) in genSt.luts do
      cmds := cmds.push s!"private def {name} : \{ b : ByteArray // b.size = 256 } := Lasp.Runtime.mkLut256 ({bset.w0} : UInt64) ({bset.w1} : UInt64) ({bset.w2} : UInt64) ({bset.w3} : UInt64)\n"
    for (name, bset) in genSt.nibbleLuts do
      cmds := cmds.push s!"private def {name} : \{ b : ByteArray // b.size = 16 } := Lasp.Runtime.mkAsciiNibbleLut ({bset.w0} : UInt64) ({bset.w1} : UInt64)\n"
    cmds := cmds.push skipCmd
    for tblCmd in genSt.dfaTblCmds do
      cmds := cmds.push tblCmd
    for dfaCmd in genSt.dfaCmds do
      cmds := cmds.push dfaCmd
    for sccCmd in sccCmds do
      cmds := cmds.push sccCmd
    cmds := cmds.push errTblCmd
    cmds := cmds.push coldDecl
    cmds := cmds.push s!"end {nsName}\n"
    cmds := cmds.push entryDecl
    return cmds
  (cmds, totalStates)

/-- Generate the complete Lean 4 command source for `compile_parser <fnName> (<lex>, <gram>)`. -/
def generateParserSource (fnName : String) (lexTermSrc gramTermSrc : String)
    (startTySrc : String) (plan : CompiledPlan) (prefixMode : Bool := false)
    (opts : CompileOptions := {}) : String × Nat :=
  let (cmds, totalStates) := generateParserCommands fnName lexTermSrc gramTermSrc startTySrc plan prefixMode opts
  (String.intercalate "\n" cmds.toList, totalStates)

-- ---------------------------------------------------------------------------
-- 6. Lean 4 Metaprogramming Command Elaborator (`compile_parser`)
-- ---------------------------------------------------------------------------

section CommandElab
open Lean Elab Command Term Meta PrettyPrinter

initialize registerTraceClass `lasp.codegen

register_option lasp.codegen.maxDirectStates : Nat := {
  defValue := 16
  descr := "Maximum DFA state count emitted as direct Lean code before switching to compact byte-table DFA"
}

private def ppFull (e : Expr) : MetaM String := do
  withOptions (fun opts =>
    opts
      |>.setBool `pp.fullNames true
      |>.setBool `pp.explicit false
      |>.setBool `pp.universes false
      |>.setBool `pp.notation true) do
    let fmt ← PrettyPrinter.ppExpr e
    return fmt.pretty

private def elabCompileParser (prefixMode : Bool) (name : Ident) (lexTerm gramTerm : Term) :
    CommandElabM Unit := do
  let (plan, startTySrc) ← liftTermElabM do
    let planCall ← elabTerm (← `(Lasp.Codegen.buildPlan $lexTerm $gramTerm)) none
    synthesizeSyntheticMVarsNoPostponing
    let planCall ← instantiateMVars planCall
    -- buildPlan args: Tok, DecidableEq, TokenName, Payload, α, lex, g
    let args := planCall.getAppArgs
    let αExpr := args[4]!
    let startTySrc ← ppFull αExpr
    let expectedTy ← mkAppM ``Except #[mkConst ``String, mkConst ``CompiledPlan]
    let evalRes ← unsafe evalExpr (Except String CompiledPlan) expectedTy planCall
    match evalRes with
    | .error errMsg =>
      throwError "lasp compile_parser failed for `{name.getId}`:\n{errMsg}"
    | .ok plan =>
      return (plan, startTySrc)
  let fnName := name.getId.toString
  let maxDirect := lasp.codegen.maxDirectStates.get (← getOptions)
  let compileOpts : CompileOptions := { maxDirectStates := maxDirect }
  let (cmds, dfaStates) := generateParserCommands fnName "" "" startTySrc plan prefixMode compileOpts
  trace[lasp.codegen] "Generated `{fnName}`: {plan.dgnfStats.ntCount} NTs, {plan.dgnfStats.loopCount} loops, {dfaStates} DFA states, {cmds.size} commands\n{String.intercalate "\n" cmds.toList}"
  for cmdSrc in cmds do
    let inputCtx := Parser.mkInputContext cmdSrc s!"<lasp:{fnName}>"
    let mut ps : Parser.ModuleParserState := {}
    let mut msgs : MessageLog := {}
    repeat
      let env ← getEnv
      let pmctx : Parser.ParserModuleContext := { env, options := ← getOptions }
      let (cmd, ps', msgs') := Parser.parseCommand inputCtx pmctx ps msgs
      if msgs'.hasErrors then
        let mut errText := ""
        for m in msgs'.toList do
          errText := errText ++ (← m.toString) ++ "\n"
        throwError "lasp compile_parser: internal codegen syntax error:\n{errText}\n--- command source ---\n{cmdSrc}"
      if Parser.isTerminalCommand cmd then
        break
      if ps'.pos ≤ ps.pos then
        throwError "lasp compile_parser: internal parser failed to advance at byte {ps.pos.byteIdx}"
      elabCommand cmd
      ps := ps'
      msgs := msgs'

/--
Staged parser compilation command:
```lean
compile_parser parseArith (arithLexer, arithGrammar)
```
Statically verifies lexer non-nullability and grammar unambiguity at compile time,
normalizes to DGNF, fuses lexer and parser, and generates a specialized native
Lean 4 parser `parseArith : ByteArray → Except Lasp.ParseError α`.
-/
elab "compile_parser " name:ident " (" lexTerm:term ", " gramTerm:term ")" : command =>
  elabCompileParser false name lexTerm gramTerm

/--
Staged prefix parser compilation command:
```lean
compile_prefix_parser parseHttpHead (httpLexer, httpHeadGrammar)
```
Generates `parseHttpHead (bs : ByteArray) (startPos : USize := 0) : Except Lasp.ParseError (α × USize)`,
parsing a prefix starting at `startPos` and returning the parsed value along with the
new cursor offset without requiring `eof` (ideal for HTTP heads, NDJSON streams, etc.).
-/
elab "compile_prefix_parser " name:ident " (" lexTerm:term ", " gramTerm:term ")" : command =>
  elabCompileParser true name lexTerm gramTerm

end CommandElab

end Lasp.Codegen
