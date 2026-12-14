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
  | int   : FusedPayload arr S Int

namespace FusedPayload

def needsSlice : FusedPayload arr S α → Bool
  | .unit => false
  | .const _ => false
  | .slice => true
  | .withFn _ => true
  | .int => true

end FusedPayload

/-- A token-free fused production `n → r seq`, carrying a static proof that `r`
    is non-nullable (`hNonNull : regex.nullable = false`). -/
structure FusedProd (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (S : Type) (r : Type) : Type 1 where
  regex    : Regex
  hNonNull : regex.nullable = false
  valType  : Type
  payload  : FusedPayload arr S valType
  seq      : NTSeq ntSig loopSig arr valType r

/-- A fused nonterminal (`flap` Fig. 6):
    - `prods`: pairwise-disjoint accepted token regexes (all proved non-nullable)
    - `skip`: skip regex (`Regex.bot` if none, proved non-nullable)
    - `reject`: union of prefix-conflicting non-accepted token regexes (`Regex.bot` when prefix-free)
    - `eps`: nullable fallback action -/
structure FusedNT (ntSig loopSig : List Type) (arr : Type → Type → Type)
    (S : Type) (r : Type) : Type 1 where
  errorId      : Nat
  prods        : List (FusedProd ntSig loopSig arr S r)
  skip         : Regex
  hSkipNonNull : skip.nullable = false
  reject       : Regex
  eps          : Option (arr Unit r)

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

/-- Complete token-free fused grammar ready for unstaged interpretation or
    Lean 4 staged metaprogramming codegen (zero `unsafeCoerce`). -/
structure FusedGrammar (arr : Type → Type → Type) (S : Type) (α : Type) : Type 1 where
  ntSig        : List Type
  loopSig      : List Type
  start        : Idx ntSig α
  skipRegex    : Regex
  hSkipNonNull : skipRegex.nullable = false
  nts          : HList (FusedNT ntSig loopSig arr S) ntSig
  loops        : HList (FusedLoop ntSig loopSig arr S) loopSig
  errorTable   : Array (List ErrorItem)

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
matched by `rOther`. When `false`, `rOther` can be safely omitted from a fused
nonterminal without affecting longest-match semantics.
-/
def hasPrefixConflict (rAcc rOther : Regex) (fuel : Nat := 1024) : Bool :=
  if rAcc == .bot || rOther == .bot then false
  else bfs fuel [(rAcc, rOther)] [(rAcc, rOther)]
where
  bfs (fuel : Nat) (queue : List (Regex × Regex)) (seen : List (Regex × Regex)) : Bool :=
    match fuel, queue with
    | 0, _ => true -- conservative fallback if fuel exhausted
    | _, [] => false
    | f + 1, (rA, rO) :: qs =>
      if rA == .bot || rO == .bot then
        bfs f qs seen
      else if rA.nullable && canExtend rO then
        true
      else
        let classes := Regex.charClassesMany [rA, rO]
        let nexts := classes.filterMap fun cls =>
          cls.firstByte.map fun b => (rA.deriv b, rO.deriv b)
        let fresh := nexts.filter fun st =>
          st.1 != .bot && st.2 != .bot && !seen.contains st
        bfs f (qs ++ fresh) (fresh ++ seen)

-- ---------------------------------------------------------------------------
-- Lexer–Parser Fusion (`flap` Fig. 6)
-- ---------------------------------------------------------------------------

private def matchCanonRule [DecidableEq Tok]
    (expectedTok : Tok)
    (tailSeq : NTSeq ntSig loopSig arr (Payload expectedTok) r)
    (cr : CanonRule arr S Tok Payload) :
    Option (FusedProd ntSig loopSig arr S r) :=
  match cr.action with
  | .skip => none
  | .emitUnit t' hEq =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr Unit r := (hEq ▸ h ▸ tailSeq)
      some ⟨cr.regex, cr.hNonNull, Unit, .unit, seq'⟩
    else none
  | .emitConst t' c =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr (Payload t') r := h ▸ tailSeq
      some ⟨cr.regex, cr.hNonNull, Payload t', .const c, seq'⟩
    else none
  | .emitSlice t' hEq =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr S r := (hEq ▸ h ▸ tailSeq)
      some ⟨cr.regex, cr.hNonNull, S, .slice, seq'⟩
    else none
  | .emitWith t' f =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr (Payload t') r := h ▸ tailSeq
      some ⟨cr.regex, cr.hNonNull, Payload t', .withFn f, seq'⟩
    else none
  | .emitInt t' hEq =>
    if h : expectedTok = t' then
      let seq' : NTSeq ntSig loopSig arr Int r := (hEq ▸ h ▸ tailSeq)
      some ⟨cr.regex, cr.hNonNull, Int, .int, seq'⟩
    else none

private def fuseTerms [DecidableEq Tok]
    (canonRules : List (CanonRule arr S Tok Payload))
    (terms : List (TermProd ntSig loopSig arr Tok Payload r)) :
    List (FusedProd ntSig loopSig arr S r) × TokSet Tok :=
  let accToks := terms.foldr (fun tp acc => TokSet.insert tp.tok acc) []
  let prods := terms.flatMap fun tp =>
    canonRules.filterMap (matchCanonRule tp.tok tp.seq)
  (prods, accToks)

private def ruleToken : LexAction arr S Tok Payload → Option Tok
  | .skip => none
  | .emitUnit t _ => some t
  | .emitConst t _ => some t
  | .emitSlice t _ => some t
  | .emitWith t _ => some t
  | .emitInt t _ => some t

private def computeReject [DecidableEq Tok]
    (canonRules : List (CanonRule arr S Tok Payload))
    (skipRegex : Regex)
    (prods : List (FusedProd ntSig loopSig arr S r))
    (accToks : TokSet Tok) : Regex :=
  let rAcc := prods.foldl (fun acc p => Regex.mkAlt acc p.regex) skipRegex
  let nonAccRules := canonRules.filter fun cr =>
    match ruleToken cr.action with
    | some t => !accToks.contains t
    | none => false
  let conflicting := nonAccRules.filter fun cr => hasPrefixConflict rAcc cr.regex
  conflicting.foldl (fun acc cr => Regex.mkAlt acc cr.regex) .bot

private def expectedItems [TokenName Tok]
    (lbl : Option String) (accToks : TokSet Tok) (hasEps : Bool) : List ErrorItem :=
  match lbl with
  | some s => [.label s]
  | none =>
    let tokItems := accToks.map (fun t => ErrorItem.token (TokenName.tokenName t))
    if hasEps then tokItems ++ [.eof] else tokItems

private def fuseNTs [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (nextErrId : Nat) :
    {sig : List Type} →
    HList (ClosedNTDef ntSig loopSig arr Tok Payload) sig →
    HList (FusedNT ntSig loopSig arr S) sig × Array (List ErrorItem) × Nat
  | [], .nil => (.nil, #[], nextErrId)
  | _ :: _, .cons d ds =>
    let (prods, accToks) := fuseTerms lex.tokenRules d.terms
    let reject := computeReject lex.tokenRules lex.skipRegex prods accToks
    let errItems := expectedItems d.label accToks d.eps.isSome
    let fnt : FusedNT ntSig loopSig arr S _ :=
      { errorId := nextErrId
        prods := prods
        skip := lex.skipRegex
        hSkipNonNull := lex.hSkipNonNull
        reject := reject
        eps := d.eps }
    let (restF, restErrs, finalId) := fuseNTs lex (nextErrId + 1) ds
    (.cons fnt restF, #[errItems] ++ restErrs, finalId)

private def fuseLoops [DecidableEq Tok] [TokenName Tok]
    (lex : CanonicalLexer arr S Tok Payload)
    (nextErrId : Nat) :
    {sig : List Type} →
    HList (ClosedLoopDef ntSig loopSig arr Tok Payload) sig →
    HList (FusedLoop ntSig loopSig arr S) sig × Array (List ErrorItem) × Nat
  | [], .nil => (.nil, #[], nextErrId)
  | _ :: _, .cons d ds =>
    let (prods, accToks) := fuseTerms lex.tokenRules d.terms
    let reject := computeReject lex.tokenRules lex.skipRegex prods accToks
    let errItems := expectedItems d.label accToks true
    let floop : FusedLoop ntSig loopSig arr S _ :=
      { errorId := nextErrId
        elem := d.elem
        step := d.step
        prods := prods
        skip := lex.skipRegex
        hSkipNonNull := lex.hSkipNonNull
        reject := reject }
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
    errorTable := ntErrs ++ loopErrs }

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

/-- Longest-match scan over `(prods, skip, reject)` starting at `startPos`. -/
private def longestMatch (bs : ByteArray) (startPos : Nat)
    (prodRegexes : Array Regex) (skipR rejectR : Regex) : ScanWinner := Id.run do
  let mut curProds := prodRegexes
  let mut curSkip := skipR
  let mut curRej := rejectR
  let mut best : ScanWinner := .none
  let mut pos := startPos
  while pos < bs.size do
    let alive := curSkip != .bot || curRej != .bot || curProds.any (· != .bot)
    if !alive then break
    let b := bs[pos]!
    pos := pos + 1
    curSkip := curSkip.deriv b
    curRej := curRej.deriv b
    curProds := curProds.map (·.deriv b)
    -- Record longest match at `pos` (rules are disjoint; priority: prod > skip > reject)
    let mut matchedProd : Option Nat := none
    for i in [0 : curProds.size] do
      if curProds[i]!.nullable then
        matchedProd := some i
        break
    match matchedProd with
    | some idx => best := .prod idx pos
    | none =>
      if curSkip.nullable then best := .skip pos
      else if curRej.nullable then best := .reject pos
  return best

/-- Extract a payload value from `ByteArray` slice `[startPos, endPos)`. -/
private def extractPayload (bs : ByteArray) (startPos endPos : Nat) :
    {v : Type} → FusedPayload SAct ByteArray v → v
  | _, .unit => ()
  | _, .const c => c.fn ()
  | _, .slice => bs.extract startPos endPos
  | _, .withFn f => f.fn (bs.extract startPos endPos)
  | _, .int => Lexer.parseAsciiInt bs startPos endPos

/-- Unstaged fused interpreter over `ByteArray` (used for differential testing
    against the compiled staged parsers). -/
def interpFused (fg : FusedGrammar SAct ByteArray α) (bs : ByteArray) :
    Except ParseError α :=
  let fuel := bs.size * 64 + 1024
  match parseNT fuel fg.start 0 with
  | .error err => .error err
  | .ok (val, pos) =>
    -- Consume any trailing skip tokens
    let endPos := consumeTrailingSkip fuel pos
    if endPos == bs.size then
      .ok val
    else
      .error (ParseError.make bs endPos [.eof])
where
  mkErr (errId : Nat) (pos : Nat) : ParseError :=
    let items := if h : errId < fg.errorTable.size then fg.errorTable[errId] else []
    ParseError.make bs pos items

  consumeTrailingSkip (fuel : Nat) (pos : Nat) : Nat :=
    if fg.skipRegex == .bot then pos
    else
      match fuel with
      | 0 => pos
      | f + 1 =>
        match longestMatch bs pos #[] fg.skipRegex .bot with
        | .skip nextPos =>
          if nextPos > pos then consumeTrailingSkip f nextPos else pos
        | _ => pos

  parseNT (fuel : Nat) {r : Type} (nid : Idx fg.ntSig r) (pos : Nat) :
      Except ParseError (r × Nat) :=
    match fuel with
    | 0 => .error (ParseError.make bs pos [])
    | f + 1 =>
      let d := HList.lookup nid fg.nts
      let prodRegexes := (d.prods.map (·.regex)).toArray
      match longestMatch bs pos prodRegexes d.skip d.reject with
      | .skip nextPos =>
        if nextPos > pos then parseNT f nid nextPos
        else .error (mkErr d.errorId pos)
      | .prod idx nextPos =>
        match d.prods[idx]? with
        | some fp =>
          let v := extractPayload bs pos nextPos fp.payload
          runSeq f fp.seq v nextPos
        | none => .error (mkErr d.errorId pos)
      | .reject _ | .none =>
        match d.eps with
        | some epsFn => .ok (epsFn.fn (), pos)
        | none => .error (mkErr d.errorId pos)

  parseLoop (fuel : Nat) {acc : Type} (lid : Idx fg.loopSig acc) (cur : acc) (pos : Nat) :
      Except ParseError (acc × Nat) :=
    match fuel with
    | 0 => .error (ParseError.make bs pos [])
    | f + 1 =>
      let d := HList.lookup lid fg.loops
      let prodRegexes := (d.prods.map (·.regex)).toArray
      match longestMatch bs pos prodRegexes d.skip d.reject with
      | .skip nextPos =>
        if nextPos > pos then parseLoop f lid cur nextPos
        else .ok (cur, pos)
      | .prod idx nextPos =>
        match d.prods[idx]? with
        | some fp =>
          let v := extractPayload bs pos nextPos fp.payload
          match runSeq f fp.seq v nextPos with
          | .error e => .error e
          | .ok (item, pos') => parseLoop f lid (d.step.fn (cur, item)) pos'
        | none => .ok (cur, pos)
      | .reject _ | .none =>
        .ok (cur, pos)

  runSeq (fuel : Nat) {x r : Type} :
      NTSeq fg.ntSig fg.loopSig SAct x r → x → Nat → Except ParseError (r × Nat)
    | .nil, v, pos => .ok (v, pos)
    | .cons nid rest, v, pos =>
      match fuel with
      | 0 => .error (ParseError.make bs pos [])
      | f + 1 =>
        match parseNT f nid pos with
        | .error e => .error e
        | .ok (xVal, pos') => runSeq f rest (v, xVal) pos'
    | .map fn rest, v, pos =>
      runSeq fuel rest (fn.fn v) pos
    | .loop lid rest, v, pos =>
      match fuel with
      | 0 => .error (ParseError.make bs pos [])
      | f + 1 =>
        match parseLoop f lid v pos with
        | .error e => .error e
        | .ok (v', pos') => runSeq f rest v' pos'

end Fusion
end Lasp
