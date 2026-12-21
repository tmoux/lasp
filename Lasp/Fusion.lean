import Lasp.Action
import Lasp.Ctx
import Lasp.DGNF
import Lasp.Error
import Lasp.Lexer
import Lasp.Regex
import Lasp.Token

/-!
# Lasp.Fusion

Lexer–parser fusion (`flap` §4, Fig. 6):
- Inlines canonicalized token regexes directly into each DGNF nonterminal and loop,
  erasing token constructors completely from the resulting `FusedGrammar`.
- Preserves static non-nullability proofs (`hNonNull : regex.nullable = false`) on
  every fused production and skip rule.
- Performs static prefix-conflict analysis (`hasPrefixConflict`) so prefix-free
  lexers drop non-accepted token regexes completely.
- Includes a zero-`unsafeCoerce` unstaged fused interpreter (`interpFused`) over
  `ByteArray` for differential verification and formal proofs.
-/

namespace Lasp

/-- How a fused production extracts a token payload `α` from the matched slice `S`. -/
inductive FusedPayload (arr : Type → Type → Type) (S : Type) : Type → Type 1 where
  | unit  : FusedPayload arr S Unit
  | const : arr Unit α → FusedPayload arr S α
  | slice : FusedPayload arr S S
  | withFn : arr S α → FusedPayload arr S α
  | withSpan : arr Runtime.ByteSpan α → FusedPayload arr S α
  | int   : FusedPayload arr S Int

namespace FusedPayload

def needsSlice : FusedPayload arr S α → Bool
  | .unit => false
  | .const _ => false
  | .slice => true
  | .withFn _ => true
  | .withSpan _ => true
  | .int => true

end FusedPayload

/-- A token-free fused production `n → r seq`, carrying static non-nullability proofs
    on both its disjointified `regex` and Option B priority-tagged `rawRegex`. -/
structure FusedProd (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (S : Type) (r : Type) : Type 1 where
  regex       : Regex
  hNonNull    : regex.nullable = false
  valType     : Type
  payload     : FusedPayload arr S valType
  seq         : NTSeq ntSig loopSig arr valType r
  priority    : Nat := 0
  rawRegex    : Regex
  hRawNonNull : rawRegex.nullable = false

/-- A fused nonterminal (`flap` Fig. 6):
    - `prods`: accepted token regexes (each carrying Option B `(priority, rawRegex)` + disjoint `regex`)
    - `skip` / `skipRules`: skip regex (`Regex.bot` if none) and Option B priority-tagged raw skip rules
    - `reject` / `rejectRules`: conflicting non-accepted token regexes (monolithic legacy & Option B raw list)
    - `eps`: nullable fallback action -/
structure FusedNT (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (S : Type) (r : Type) : Type 1 where
  errorId      : Nat
  prods        : List (FusedProd ntSig loopSig arr S r)
  skip         : Regex
  hSkipNonNull : skip.nullable = false
  reject       : Regex
  eps          : Option (arr Unit r)
  skipRules    : List PriorityRegex := []
  rejectRules  : List PriorityRegex := []

/-- A fused O(1)-stack tail-loop nonterminal. -/
structure FusedLoop (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (S : Type) (acc : Type) : Type 1 where
  errorId      : Nat
  elem         : Type
  step         : arr (acc × elem) acc
  prods        : List (FusedProd ntSig loopSig arr S elem)
  skip         : Regex
  hSkipNonNull : skip.nullable = false
  reject       : Regex
  skipRules    : List PriorityRegex := []
  rejectRules  : List PriorityRegex := []

/-- Complete token-free fused grammar ready for unstaged interpretation or
    Lean 4 staged metaprogramming codegen (zero `unsafeCoerce`). -/
structure FusedGrammar (arr : Type → Type → Type) (S : Type) (α : Type) : Type 1 where
  ntSig               : List Type
  loopSig             : List Type
  start               : Idx ntSig α
  skipRegex           : Regex
  hSkipNonNull        : skipRegex.nullable = false
  nts                 : HList (FusedNT ntSig loopSig arr S) ntSig
  loops               : HList (FusedLoop ntSig loopSig arr S) loopSig
  errorTable          : Array (List ErrorItem)
  skipRules           : List PriorityRegex := []
  rawSkipRegex        : Regex := skipRegex
  trailingRejectRules : List PriorityRegex := []

structure FusedStats where
  ntCount            : Nat
  loopCount          : Nat
  prodCount          : Nat
  prefixConflictNTs  : Nat
  deriving BEq, DecidableEq, Repr

namespace Fusion

-- ---------------------------------------------------------------------------
-- Static Prefix-Conflict Analysis (`flap` §4.2)
-- ---------------------------------------------------------------------------

private def canExtend (r : Regex) : Bool :=
  match r with
  | .bot => false
  | _ =>
    (Regex.charClasses r).any fun cls =>
      match cls.firstByte with
      | some b => r.deriv b != .bot
      | none => false

/--
Returns `true` iff some string matched by `rAcc` is a proper prefix of a string
matched by `rOther` (or, when `allowEqual = true`, also an equal-length match).
-/
private def prefixConflictCore (rAcc rOther : Regex) (allowEqual : Bool) (maxStates : Nat := 1024) : Bool :=
  if rAcc == .bot || rOther == .bot then false
  else bfs maxStates [(rAcc, rOther)] [(rAcc, rOther)]
where
  bfs (budget : Nat) (queue : List (Regex × Regex)) (seen : List (Regex × Regex)) : Bool :=
    match budget, queue with
    | 0, _ => true -- conservative fallback if state budget exhausted
    | _, [] => false
    | b + 1, (rA, rO) :: qs =>
      if rA == .bot || rO == .bot then
        bfs b qs seen
      else if rA.nullable && ((allowEqual && rO.nullable) || canExtend rO) then
        true
      else
        let classes := Regex.charClassesMany [rA, rO]
        let nexts := classes.filterMap fun cls =>
          cls.firstByte.map fun b => (rA.deriv b, rO.deriv b)
        let fresh := nexts.filter fun st =>
          st.1 != .bot && st.2 != .bot && !seen.contains st
        bfs b (qs ++ fresh) (fresh ++ seen)

def hasPrefixConflict (rAcc rOther : Regex) (maxStates : Nat := 1024) : Bool :=
  prefixConflictCore rAcc rOther false maxStates

/-- Returns `true` iff some string matched by `rAcc` is a prefix of (or equals) a string
    matched by `rOther`. Used for higher-priority rule conflict detection under Option B. -/
def hasPrefixOrOverlap (rAcc rOther : Regex) (maxStates : Nat := 1024) : Bool :=
  prefixConflictCore rAcc rOther true maxStates

-- ---------------------------------------------------------------------------
-- Lexer–Parser Fusion (`flap` Fig. 6)
-- ---------------------------------------------------------------------------

def matchCanonRule [DecidableEq Tok]
    (expectedTok : Tok)
    (tailSeq : NTSeq ntSig loopSig arr (Payload expectedTok) r)
    (cr : CanonRule arr S Tok Payload) :
    Option (FusedProd ntSig loopSig arr S r) :=
  match cr.action with
  | .skip => none
  | .emitUnit t' hEq =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr Unit r := (hEq ▸ h ▸ tailSeq)
      some ⟨cr.regex, cr.hNonNull, Unit, .unit, seq', cr.priority, cr.rawRegex, cr.hRawNonNull⟩
    else none
  | .emitConst t' c =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr (Payload t') r := h ▸ tailSeq
      some ⟨cr.regex, cr.hNonNull, Payload t', .const c, seq', cr.priority, cr.rawRegex, cr.hRawNonNull⟩
    else none
  | .emitSlice t' hEq =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr S r := (hEq ▸ h ▸ tailSeq)
      some ⟨cr.regex, cr.hNonNull, S, .slice, seq', cr.priority, cr.rawRegex, cr.hRawNonNull⟩
    else none
  | .emitWith t' f =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr (Payload t') r := h ▸ tailSeq
      some ⟨cr.regex, cr.hNonNull, Payload t', .withFn f, seq', cr.priority, cr.rawRegex, cr.hRawNonNull⟩
    else none
  | .emitWithSpan t' f =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr (Payload t') r := h ▸ tailSeq
      some ⟨cr.regex, cr.hNonNull, Payload t', .withSpan f, seq', cr.priority, cr.rawRegex, cr.hRawNonNull⟩
    else none
  | .emitInt t' hEq =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr Int r := (hEq ▸ h ▸ tailSeq)
      some ⟨cr.regex, cr.hNonNull, Int, .int, seq', cr.priority, cr.rawRegex, cr.hRawNonNull⟩
    else none

def fuseTerms [DecidableEq Tok]
    (canonRules : List (CanonRule arr S Tok Payload))
    (terms : List (TermProd ntSig loopSig arr Tok Payload r)) :
    List (FusedProd ntSig loopSig arr S r) × TokSet Tok :=
  let accToks := terms.foldr (fun tp acc => TokSet.insert tp.tok acc) []
  let prods := terms.flatMap fun tp =>
    canonRules.filterMap (matchCanonRule tp.tok tp.seq)
  (prods, accToks)

def ruleToken : LexAction arr S Tok Payload → Option Tok
  | .skip => none
  | .emitUnit t _ => some t
  | .emitConst t _ => some t
  | .emitSlice t _ => some t
  | .emitWith t _ => some t
  | .emitWithSpan t _ => some t
  | .emitInt t _ => some t

private def ruleBeatsActive (activePrio : Nat) (activeRaw : Regex)
    (otherPrio : Nat) (otherRaw : Regex) : Bool :=
  if otherPrio < activePrio then
    hasPrefixOrOverlap activeRaw otherRaw
  else
    hasPrefixConflict activeRaw otherRaw

private def computeReject [DecidableEq Tok]
    (canonRules : List (CanonRule arr S Tok Payload))
    (skipRules : List PriorityRegex)
    (skipRegex : Regex)
    (prods : List (FusedProd ntSig loopSig arr S r))
    (accToks : TokSet Tok) : Regex × List PriorityRegex :=
  let nonAccRules := canonRules.filter fun cr =>
    match ruleToken cr.action with
    | some t => !accToks.contains t
    | none => false
  let activeSkips : List PriorityRegex :=
    if skipRules.isEmpty && skipRegex != .bot then [⟨0, skipRegex⟩] else skipRules
  let conflicting := nonAccRules.filter fun cr =>
    prods.any (fun p => ruleBeatsActive p.priority p.rawRegex cr.priority cr.rawRegex) ||
    activeSkips.any (fun sr => ruleBeatsActive sr.priority sr.regex cr.priority cr.rawRegex)
  let legacyReject := conflicting.foldl (fun acc cr => Regex.mkAlt acc cr.regex) .bot
  let rawRejects := conflicting.map fun cr => ⟨cr.priority, cr.rawRegex⟩
  (legacyReject, rawRejects)

private def toSkipPriorityRules (lex : CanonicalLexer arr S Tok Payload) : List PriorityRegex :=
  lex.skipRules.map fun sr => ⟨sr.priority, sr.rawRegex⟩

private def computeTrailingRejects (lex : CanonicalLexer arr S Tok Payload) : List PriorityRegex :=
  let skipPRs := toSkipPriorityRules lex
  let activeSkips :=
    if skipPRs.isEmpty && lex.skipRegex != .bot then [⟨0, lex.skipRegex⟩] else skipPRs
  if activeSkips.isEmpty then []
  else
    (lex.tokenRules.filter fun cr =>
      activeSkips.any fun sr => ruleBeatsActive sr.priority sr.regex cr.priority cr.rawRegex).map
      fun cr => ⟨cr.priority, cr.rawRegex⟩

private def expectedItems [TokenName Tok]
    (lbl : Option String) (accToks : TokSet Tok) (hasEps : Bool) : List ErrorItem :=
  match lbl with
  | some s => [.label s]
  | none =>
    let tokItems := accToks.map (fun t => ErrorItem.token (TokenName.tokenName t))
    if hasEps then tokItems ++ [.eof] else tokItems

def fuseNTs [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (nextErrId : Nat) :
    {sig : List Type} →
    HList (ClosedNTDef ntSig loopSig arr Tok Payload) sig →
    HList (FusedNT ntSig loopSig arr S) sig × Array (List ErrorItem) × Nat
  | [], .nil => (.nil, #[], nextErrId)
  | _ :: _, .cons d ds =>
    let (prods, accToks) := fuseTerms lex.tokenRules d.terms
    let skipPRs := toSkipPriorityRules lex
    let (reject, rejectRules) := computeReject lex.tokenRules skipPRs lex.skipRegex prods accToks
    let errItems := expectedItems d.label accToks d.eps.isSome
    let fnt : FusedNT ntSig loopSig arr S _ :=
      { errorId := nextErrId
        prods := prods
        skip := lex.skipRegex
        hSkipNonNull := lex.hSkipNonNull
        reject := reject
        eps := d.eps
        skipRules := skipPRs
        rejectRules := rejectRules }
    let (restF, restErrs, finalId) := fuseNTs lex (nextErrId + 1) ds
    (.cons fnt restF, #[errItems] ++ restErrs, finalId)

def fuseLoops [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (nextErrId : Nat) :
    {sig : List Type} →
    HList (ClosedLoopDef ntSig loopSig arr Tok Payload) sig →
    HList (FusedLoop ntSig loopSig arr S) sig × Array (List ErrorItem) × Nat
  | [], .nil => (.nil, #[], nextErrId)
  | _ :: _, .cons d ds =>
    let (prods, accToks) := fuseTerms lex.tokenRules d.terms
    let skipPRs := toSkipPriorityRules lex
    let (reject, rejectRules) := computeReject lex.tokenRules skipPRs lex.skipRegex prods accToks
    let errItems := expectedItems d.label accToks true
    let floop : FusedLoop ntSig loopSig arr S _ :=
      { errorId := nextErrId
        elem := d.elem
        step := d.step
        prods := prods
        skip := lex.skipRegex
        hSkipNonNull := lex.hSkipNonNull
        reject := reject
        skipRules := skipPRs
        rejectRules := rejectRules }
    let (restF, restErrs, finalId) := fuseLoops lex (nextErrId + 1) ds
    (.cons floop restF, #[errItems] ++ restErrs, finalId)

/-- Fuse a `CanonicalLexer` and a closed `DGNF` grammar into a token-free `FusedGrammar`. -/
def fuse [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (g : DGNF arr Tok Payload α) :
    FusedGrammar arr S α :=
  let (fnts, ntErrs, midId) := fuseNTs lex 0 g.nts
  let (floops, loopErrs, _) := fuseLoops lex midId g.loops
  { ntSig := g.ntSig
    loopSig := g.loopSig
    start := g.start
    skipRegex := lex.skipRegex
    hSkipNonNull := lex.hSkipNonNull
    nts := fnts
    loops := floops
    errorTable := ntErrs ++ loopErrs
    skipRules := toSkipPriorityRules lex
    rawSkipRegex := lex.rawSkipRegex
    trailingRejectRules := computeTrailingRejects lex }

private def countFusedNTs {ntSig loopSig : List Type} :
    {sig : List Type} → HList (FusedNT ntSig loopSig arr S) sig → Nat × Nat
  | [], .nil => (0, 0)
  | _ :: _, .cons d ds =>
    let (pRest, cRest) := countFusedNTs ds
    let pHere := d.prods.length + (if d.skip != .bot then 1 else 0) + (if d.eps.isSome then 1 else 0)
    let cHere := if d.reject != .bot then 1 else 0
    (pHere + pRest, cHere + cRest)

private def countFusedLoops {ntSig loopSig : List Type} :
    {sig : List Type} → HList (FusedLoop ntSig loopSig arr S) sig → Nat × Nat
  | [], .nil => (0, 0)
  | _ :: _, .cons d ds =>
    let (pRest, cRest) := countFusedLoops ds
    let pHere := d.prods.length + (if d.skip != .bot then 1 else 0) + 1
    let cHere := if d.reject != .bot then 1 else 0
    (pHere + pRest, cHere + cRest)

def stats (fg : FusedGrammar arr S α) : FusedStats :=
  let (np, nc) := countFusedNTs fg.nts
  let (lp, lc) := countFusedLoops fg.loops
  { ntCount := fg.ntSig.length
    loopCount := fg.loopSig.length
    prodCount := np + lp
    prefixConflictNTs := nc + lc }

-- ---------------------------------------------------------------------------
-- Unstaged Fused Interpreter (`flap` Fig. 9) on `ByteArray`
-- ---------------------------------------------------------------------------

/-- Result of a single longest-match scan from byte offset `pos`. -/
private inductive ScanWinner where
  | none
  | skip (endPos : Nat)
  | reject (endPos : Nat)
  | prod (prodIdx : Nat) (endPos : Nat)
  deriving BEq, Repr

/-- Option B priority-ordered longest-match scan over raw `(priority, Regex)` rules
    (zero `mkCompl` differentiation; smaller `priority` wins equal-length ties). -/
private def longestMatchPriority (bs : ByteArray) (startPos : Nat)
    (prods : Array (Nat × Regex))
    (skips : Array (Nat × Regex))
    (rejects : Array (Nat × Regex)) : ScanWinner := Id.run do
  let mut curProds := prods
  let mut curSkips := skips
  let mut curRejs := rejects
  let mut best : ScanWinner := .none
  let mut pos := startPos
  while pos < bs.size do
    let alive := curProds.any (·.2 != .bot) || curSkips.any (·.2 != .bot) || curRejs.any (·.2 != .bot)
    if !alive then break
    let b := bs[pos]!
    pos := pos + 1
    curProds := curProds.map fun (p, r) => (p, r.deriv b)
    curSkips := curSkips.map fun (p, r) => (p, r.deriv b)
    curRejs := curRejs.map fun (p, r) => (p, r.deriv b)
    let mut winPrio : Option Nat := none
    let mut winKind : ScanWinner := .none
    for i in [0 : curProds.size] do
      let (prio, r) := curProds[i]!
      if r.nullable then
        match winPrio with
        | none => winPrio := some prio; winKind := .prod i pos
        | some wp => if prio < wp then winPrio := some prio; winKind := .prod i pos
    for i in [0 : curSkips.size] do
      let (prio, r) := curSkips[i]!
      if r.nullable then
        match winPrio with
        | none => winPrio := some prio; winKind := .skip pos
        | some wp => if prio < wp then winPrio := some prio; winKind := .skip pos
    for i in [0 : curRejs.size] do
      let (prio, r) := curRejs[i]!
      if r.nullable then
        match winPrio with
        | none => winPrio := some prio; winKind := .reject pos
        | some wp => if prio < wp then winPrio := some prio; winKind := .reject pos
    if winPrio.isSome then
      best := winKind
  return best

/-- Extract a payload value from `ByteArray` slice `[startPos, endPos)`. -/
private def extractPayload (bs : ByteArray) (startPos endPos : Nat) :
    {v : Type} → FusedPayload SAct ByteArray v → v
  | _, .unit => ()
  | _, .const c => c.fn ()
  | _, .slice => bs.extract startPos endPos
  | _, .withFn f => f.fn (bs.extract startPos endPos)
  | _, .withSpan f => f.fn ⟨bs, startPos.toUSize, endPos.toUSize⟩
  | _, .int => Lexer.parseAsciiInt bs startPos endPos

/-- Unstaged fused prefix interpreter starting at `startPos` (returns `(val, endPos)` without
    requiring `eof`, zero-fuel well-founded recursion). -/
def interpFusedPrefix (fg : FusedGrammar SAct ByteArray α) (bs : ByteArray)
    (startPos : Nat := 0) : Except ParseError (α × Nat) :=
  match parseNT fg.start startPos with
  | .error err => .error err
  | .ok ⟨(val, pos), _⟩ => .ok (val, pos)
where
  mkErr (errId : Nat) (pos : Nat) : ParseError :=
    let items := if h : errId < fg.errorTable.size then fg.errorTable[errId] else []
    ParseError.make bs pos items

  parseNT {r : Type} (nid : Idx fg.ntSig r) (pos : Nat) :
      Except ParseError { res : r × Nat // pos ≤ res.2 } :=
    let d := HList.lookup nid fg.nts
    let prodRules := (d.prods.map fun p => (p.priority, p.rawRegex)).toArray
    let skipRules :=
      if d.skipRules.isEmpty && d.skip != .bot then #[(0, d.skip)]
      else (d.skipRules.map fun sr => (sr.priority, sr.regex)).toArray
    let rejRules :=
      if d.rejectRules.isEmpty && d.reject != .bot then #[(0, d.reject)]
      else (d.rejectRules.map fun rr => (rr.priority, rr.regex)).toArray
    match longestMatchPriority bs pos prodRules skipRules rejRules with
    | .skip nextPos =>
      if h : pos < nextPos ∧ nextPos ≤ bs.size then
        (parseNT nid nextPos).map fun ⟨res, hLe⟩ =>
          ⟨res, Nat.le_trans (Nat.le_of_lt h.1) hLe⟩
      else
        .error (mkErr d.errorId pos)
    | .prod idx nextPos =>
      if h : pos < nextPos ∧ nextPos ≤ bs.size then
        match d.prods[idx]? with
        | some fp =>
          let v := extractPayload bs pos nextPos fp.payload
          (runSeq fp.seq v nextPos).map fun ⟨res, hLe⟩ =>
            ⟨res, Nat.le_trans (Nat.le_of_lt h.1) hLe⟩
        | none => .error (mkErr d.errorId pos)
      else
        .error (mkErr d.errorId pos)
    | .reject _ | .none =>
      match d.eps with
      | some epsFn => .ok ⟨(epsFn.fn (), pos), Nat.le_refl _⟩
      | none => .error (mkErr d.errorId pos)
  termination_by (bs.size - pos, 0, 0)
  decreasing_by
    · simp_wf; exact Prod.Lex.left _ _ (by omega)
    · simp_wf; exact Prod.Lex.left _ _ (by omega)

  parseLoop {acc : Type} (lid : Idx fg.loopSig acc) (cur : acc) (pos : Nat) :
      Except ParseError { res : acc × Nat // pos ≤ res.2 } :=
    let d := HList.lookup lid fg.loops
    let prodRules := (d.prods.map fun p => (p.priority, p.rawRegex)).toArray
    let skipRules :=
      if d.skipRules.isEmpty && d.skip != .bot then #[(0, d.skip)]
      else (d.skipRules.map fun sr => (sr.priority, sr.regex)).toArray
    let rejRules :=
      if d.rejectRules.isEmpty && d.reject != .bot then #[(0, d.reject)]
      else (d.rejectRules.map fun rr => (rr.priority, rr.regex)).toArray
    match longestMatchPriority bs pos prodRules skipRules rejRules with
    | .skip nextPos =>
      if h : pos < nextPos ∧ nextPos ≤ bs.size then
        (parseLoop lid cur nextPos).map fun ⟨res, hLe⟩ =>
          ⟨res, Nat.le_trans (Nat.le_of_lt h.1) hLe⟩
      else
        .ok ⟨(cur, pos), Nat.le_refl _⟩
    | .prod idx nextPos =>
      if h : pos < nextPos ∧ nextPos ≤ bs.size then
        match d.prods[idx]? with
        | some fp =>
          let v := extractPayload bs pos nextPos fp.payload
          match runSeq fp.seq v nextPos with
          | .error e => .error e
          | .ok ⟨(item, pos'), hLe⟩ =>
            (parseLoop lid (d.step.fn (cur, item)) pos').map fun ⟨res, hLe2⟩ =>
              ⟨res, Nat.le_trans (Nat.le_trans (Nat.le_of_lt h.1) hLe) hLe2⟩
        | none => .ok ⟨(cur, pos), Nat.le_refl _⟩
      else
        .ok ⟨(cur, pos), Nat.le_refl _⟩
    | .reject _ | .none =>
      .ok ⟨(cur, pos), Nat.le_refl _⟩
  termination_by (bs.size - pos, 0, 0)
  decreasing_by
    · simp_wf; exact Prod.Lex.left _ _ (by omega)
    · simp_wf; exact Prod.Lex.left _ _ (by omega)
    · simp_wf; dsimp only at hLe; exact Prod.Lex.left _ _ (by omega)

  runSeq {x r : Type} :
      (seq : NTSeq fg.ntSig fg.loopSig SAct x r) → x → (pos : Nat) →
      Except ParseError { res : r × Nat // pos ≤ res.2 }
    | .nil, v, pos => .ok ⟨(v, pos), Nat.le_refl _⟩
    | .cons nid rest, v, pos =>
      match parseNT nid pos with
      | .error e => .error e
      | .ok ⟨(xVal, pos'), hLe⟩ =>
        (runSeq rest (v, xVal) pos').map fun ⟨res, hLe2⟩ =>
          ⟨res, Nat.le_trans hLe hLe2⟩
    | .map fn rest, v, pos =>
      runSeq rest (fn.fn v) pos
    | .loop lid rest, v, pos =>
      match parseLoop lid v pos with
      | .error e => .error e
      | .ok ⟨(v', pos'), hLe⟩ =>
        (runSeq rest v' pos').map fun ⟨res, hLe2⟩ =>
          ⟨res, Nat.le_trans hLe hLe2⟩
  termination_by seq _ pos => (bs.size - pos, 1, seq.length)
  decreasing_by
    · simp_wf; exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    · simp_wf
      dsimp only at hLe
      by_cases hLt : bs.size - pos' < bs.size - pos
      · exact Prod.Lex.left _ _ hLt
      · have hEq : bs.size - pos' = bs.size - pos := by omega
        rw [hEq]
        exact Prod.Lex.right _ (Prod.Lex.right _ (by simp [NTSeq.length]))
    · simp_wf; exact Prod.Lex.right _ (Prod.Lex.right _ (by simp [NTSeq.length]))
    · simp_wf; exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    · simp_wf
      dsimp only at hLe
      by_cases hLt : bs.size - pos' < bs.size - pos
      · exact Prod.Lex.left _ _ hLt
      · have hEq : bs.size - pos' = bs.size - pos := by omega
        rw [hEq]
        exact Prod.Lex.right _ (Prod.Lex.right _ (by simp [NTSeq.length]))

/-- Unstaged fused interpreter over `ByteArray` (zero-fuel well-founded recursion,
    used for cold-path diagnostics and differential testing against compiled parsers). -/
def interpFused (fg : FusedGrammar SAct ByteArray α) (bs : ByteArray) :
    Except ParseError α :=
  match interpFusedPrefix fg bs 0 with
  | .error err => .error err
  | .ok (val, pos) =>
    let endPos := consumeTrailingSkip pos
    if endPos == bs.size then
      .ok val
    else
      .error (ParseError.make bs endPos [.eof])
where
  consumeTrailingSkip (pos : Nat) : Nat :=
    if fg.skipRegex == .bot && fg.skipRules.isEmpty then pos
    else
      let skipRules :=
        if fg.skipRules.isEmpty && fg.skipRegex != .bot then #[(0, fg.skipRegex)]
        else (fg.skipRules.map fun sr => (sr.priority, sr.regex)).toArray
      let rejRules := (fg.trailingRejectRules.map fun rr => (rr.priority, rr.regex)).toArray
      match longestMatchPriority bs pos #[] skipRules rejRules with
      | .skip nextPos =>
        if _h : pos < nextPos ∧ nextPos ≤ bs.size then consumeTrailingSkip nextPos else pos
      | _ => pos
  termination_by bs.size - pos
  decreasing_by omega

end Fusion
end Lasp
