import Lean.Data.Json
import Std.Tactic.BVDecide.LRAT.Parser
import Lean.Meta.Tactic.BVDecide.External
import Std.Http.Protocol.H1.Parser
import Std.Http.Data.URI
import Lasp
import LaspBenchLib

/-!
# LaspTest

Comprehensive test suite verifying:
1. Static rejection of ambiguous, left-recursive, nullable-loop, and non-separable grammars.
2. Static rejection of empty and nullable lexers.
3. Exactness & classification of `ByteSet.synthesizePred`.
4. Cold-path structured `ParseError` diagnostics (line, column, expected items, caret snippet).
5. Differential agreement across ALL 10 grammars:
   `lasp-fused` (`compile_parser`) == `lasp-unstaged` (`Fusion.interpFused`) == `Std.Internal.Parsec.ByteArray`!
   (DGNF determinism and guarded ε-productions are formally proved for all grammars by `normalize_validate_nil`.)
-/

open Lasp
open Lasp.Hoas
open Lasp.Lexer
open LaspBench

private def assertTrue (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL: {name}"
  IO.println s!"  [PASS] {name}"

private def assertEq [BEq α] [Repr α] (name : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"FAIL: {name}\n  expected: {repr expected}\n  actual:   {repr actual}"
  IO.println s!"  [PASS] {name}"

-- ---------------------------------------------------------------------------
-- 1. Negative Typechecker & Lexer Rejection Tests
-- ---------------------------------------------------------------------------

private inductive BadTok where
  | a | b
  deriving DecidableEq, Repr

private instance : TokenName BadTok where
  tokenName | .a => "'a'" | .b => "'b'"

private def runNegativeTests : IO Unit := do
  IO.println "=== 1. Static Grammar & Lexer Rejection Tests ==="
  -- (a) Ambiguous alternation: tok a <|> tok a
  let badAlt : EnumGrammar BadTok Unit := enumTok BadTok.a <|> enumTok BadTok.a
  match Typecheck.typecheck (Hoas.toGrammar badAlt) with
  | .error (.notApart _ _ _) => assertTrue "rejects ambiguous alt (a <|> a)" true
  | _ => assertTrue "rejects ambiguous alt (a <|> a)" false

  -- (b) Both branches nullable: eps () <|> eps ()
  let badNullAlt : EnumGrammar BadTok Unit := epsUnit <|> epsUnit
  match Typecheck.typecheck (Hoas.toGrammar badNullAlt) with
  | .error (.notApart _ _ true) => assertTrue "rejects both-nullable alt (eps <|> eps)" true
  | _ => assertTrue "rejects both-nullable alt (eps <|> eps)" false

  -- (c) Left recursion: fix (fun p => p *>> tok a)
  let badLeftRec : EnumGrammar BadTok Unit :=
    fix fun p => (p *>> enumTok BadTok.a) <|> enumTok BadTok.b
  match Typecheck.typecheck (Hoas.toGrammar badLeftRec) with
  | .error (.unguardedFix _) => assertTrue "rejects left-recursive grammar" true
  | .error _ => assertTrue "rejects left-recursive grammar" true
  | .ok _ => assertTrue "rejects left-recursive grammar" false

  -- (d) Unguarded direct cycle: fix (fun p => p)
  let badCycle : EnumGrammar BadTok Unit := fix fun p => p
  match Typecheck.typecheck (Hoas.toGrammar badCycle) with
  | .error (.unguardedFix _) => assertTrue "rejects unguarded fix cycle" true
  | _ => assertTrue "rejects unguarded fix cycle" false

  -- (e) Non-separable sequence: (a?) · a
  let badSeq : EnumGrammar BadTok Unit := option (enumTok BadTok.a) *>> enumTok BadTok.a
  match Typecheck.typecheck (Hoas.toGrammar badSeq) with
  | .error (.notSeparable _ _ _) => assertTrue "rejects non-separable seq ((a?) · a)" true
  | _ => assertTrue "rejects non-separable seq ((a?) · a)" false

  -- (f) Nullable body in manyFoldL
  let badStar : EnumGrammar BadTok Unit := skipMany (option (enumTok BadTok.a))
  match Typecheck.typecheck (Hoas.toGrammar badStar) with
  | .error (.notSeparable _ _ true) => assertTrue "rejects nullable manyFoldL body" true
  | _ => assertTrue "rejects nullable manyFoldL body" false

  -- (f2) Nullable left recursion:
  --      `fix (fun e => ((a?) *>> e) <|> b)` fails `.notApart` (FIRST('a'?) ∪ FIRST(e) collides with 'b'),
  --      and `fix2 (fun p q => ((a?) *>> q, b))` fails `.unguardedFix` (`q` appears unguarded after nullable `a?`).
  let badNullLeftRec : EnumGrammar BadTok Unit :=
    fix fun e => (option (enumTok BadTok.a) *>> e) <|> enumTok BadTok.b
  match Typecheck.typecheck (Hoas.toGrammar badNullLeftRec) with
  | .error (.notApart _ _ _) => assertTrue "rejects nullable left recursion ((a? *>> e) <|> b) (raw)" true
  | _ => assertTrue "rejects nullable left recursion ((a? *>> e) <|> b) (raw)" false
  match Typecheck.typecheck (Rewrite.rewrite (Hoas.toGrammar badNullLeftRec)) with
  | .error (.notApart _ _ _) => assertTrue "rejects nullable left recursion ((a? *>> e) <|> b) (rewritten)" true
  | _ => assertTrue "rejects nullable left recursion ((a? *>> e) <|> b) (rewritten)" false
  let badUnguardedNullSeq : EnumGrammar BadTok Unit :=
    (fix2 fun _p q => (option (enumTok BadTok.a) *>> q, enumTok BadTok.b)).1
  match Typecheck.typecheck (Hoas.toGrammar badUnguardedNullSeq) with
  | .error (.unguardedFix _) => assertTrue "rejects unguarded var after nullable prefix in fix2 (raw)" true
  | _ => assertTrue "rejects unguarded var after nullable prefix in fix2 (raw)" false
  match Typecheck.typecheck (Rewrite.rewrite (Hoas.toGrammar badUnguardedNullSeq)) with
  | .error (.unguardedFix _) => assertTrue "rejects unguarded var after nullable prefix in fix2 (rewritten)" true
  | _ => assertTrue "rejects unguarded var after nullable prefix in fix2 (rewritten)" false

  -- (f3) Duplicate identical token branch remains rejected even after leftFactor
  match Typecheck.typecheck (Rewrite.rewrite (Hoas.toGrammar badAlt)) with
  | .error (.notApart _ _ true) => assertTrue "rejects duplicate branch (a <|> a) even after leftFactor" true
  | _ => assertTrue "rejects duplicate branch (a <|> a) even after leftFactor" false

  -- (g) Empty lexer rejected
  let emptyLex : EnumLexer ByteArray BadTok := []
  match Lexer.canonicalize emptyLex with
  | .error .emptyLexer => assertTrue "rejects empty lexer" true
  | _ => assertTrue "rejects empty lexer" false

  -- (h) Nullable lexer rule rejected
  let nullLex : EnumLexer ByteArray BadTok := [ Regex.mkStar (Regex.char 'a') ==> emitEnum .a ]
  match Lexer.canonicalize nullLex with
  | .error (.nullableRule 0) => assertTrue "rejects nullable lexer rule" true
  | _ => assertTrue "rejects nullable lexer rule" false

-- ---------------------------------------------------------------------------
-- 2. ByteSetPred Optimizer Classification & Exactness Tests
-- ---------------------------------------------------------------------------

private def runByteSetTests : IO Unit := do
  IO.println "=== 2. ByteSetPred Synthesizer Tests ==="
  let letters := (ByteSet.range 65 90).union (ByteSet.range 97 122)
  match ByteSet.synthesizePred letters with
  | .orRange 32 97 122 => assertTrue "[A-Za-z] synthesizes to orRange 32 97 122" true
  | other => throw <| IO.userError s!"Expected orRange for [A-Za-z], got {repr other}"

  let ws := ByteSet.ofString " \t\r\n"
  match ByteSet.synthesizePred ws with
  | .bitmask64 _ _ => assertTrue "[ \\t\\r\\n] synthesizes to single-register bitmask64" true
  | other => throw <| IO.userError s!"Expected bitmask64 for ws, got {repr other}"

  let digits := ByteSet.range 48 57
  match ByteSet.synthesizePred digits with
  | .range 48 57 => assertTrue "[0-9] synthesizes to range 48 57" true
  | other => throw <| IO.userError s!"Expected range for digits, got {repr other}"

  let ident := letters.union digits |>.union (ByteSet.ofString "_-")
  match ByteSet.synthesizePred ident with
  | .lut _ => assertTrue "[A-Za-z0-9_-] synthesizes to 256-byte LUT" true
  | other => throw <| IO.userError s!"Expected lut for ident, got {repr other}"

  -- Verify 16-byte ASCII nibble LUT exactness on ident & letters & ws
  for (label, s) in #[("letters", letters), ("ws", ws), ("digits", digits), ("ident", ident)] do
    let nlut := s.buildAsciiNibbleLut
    let mut ok := true
    for i in [0 : 256] do
      let b := UInt8.ofNat i
      if ByteSet.evalAsciiNibbleLut nlut b != s.mem b then
        ok := false
    assertTrue s!"16-byte ASCII nibble LUT exact on {label}" ok

-- ---------------------------------------------------------------------------
-- 3. Cold-Path Error Reporting Tests
-- ---------------------------------------------------------------------------

private def runErrorTests : IO Unit := do
  IO.println "=== 3. Cold-Path Structured Error Diagnostics ==="
  let badArith := "1 + 2 * ()".toUTF8
  match parseArith badArith with
  | .ok v => throw <| IO.userError s!"Expected error on badArith, got ok {v}"
  | .error err =>
    assertEq "badArith error line" err.line 1
    assertEq "badArith error column" err.column 10
    let pretty := err.pretty badArith
    assertTrue "pretty error contains caret" (pretty.contains '^')

  let badJson := "{\"a\": 1,\n \"b\": }".toUTF8
  match parseJson badJson with
  | .ok v => throw <| IO.userError s!"Expected error on badJson, got ok {v}"
  | .error err =>
    assertEq "badJson error line" err.line 2
    assertEq "badJson error column" err.column 7

-- ---------------------------------------------------------------------------
-- 4. Differential Verification Across All 10 Real-World Grammars
-- ---------------------------------------------------------------------------

private def runUnstaged [DecidableEq Tok] [TokenName Tok]
    (lex : StagedLexer ByteArray Tok Payload)
    (g : Hoas [] SAct Tok Payload α) (bs : ByteArray) : Except String α :=
  match Lexer.canonicalize lex with
  | .error e => .error s!"lex: {e}"
  | .ok cl =>
    match Typecheck.typecheck (Hoas.toGrammar g) with
    | .error e => .error s!"typecheck: {e}"
    | .ok cg =>
      let dgnf := DGNFNorm.normalize cg
      match Fusion.interpFused (Fusion.fuse cl dgnf) bs with
      | .ok v => .ok v
      | .error e => .error (e.pretty bs)

private def checkTriple [BEq α] [Repr α] [DecidableEq Tok] [TokenName Tok]
    (name : String)
    (lex : StagedLexer ByteArray Tok Payload)
    (g : Hoas [] SAct Tok Payload α)
    (compiled : ByteArray → Except ParseError α)
    (parsec : ByteArray → Except String α)
    (smallSample : ByteArray)
    (fullCorpus : ByteArray) : IO Unit := do
  -- 1. Small sample: all 3 agree (lasp-fused == lasp-unstaged == parsec)
  let rFusedS ← match compiled smallSample with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"{name} (small) lasp-fused error:\n{e.pretty smallSample}"
  let rUnstagedS ← match runUnstaged lex g smallSample with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"{name} (small) lasp-unstaged error:\n{e}"
  let rParsecS ← match parsec smallSample with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"{name} (small) parsec error: {e}"
  assertEq s!"{name} small: lasp-fused == lasp-unstaged" rFusedS rUnstagedS
  assertEq s!"{name} small: lasp-fused == parsec" rFusedS rParsecS

  -- 2. Full benchmark corpus: lasp-fused == parsec
  let rFusedF ← match compiled fullCorpus with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"{name} (full) lasp-fused error:\n{e.pretty fullCorpus}"
  let rParsecF ← match parsec fullCorpus with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"{name} (full) parsec error: {e}"
  assertEq s!"{name} full ({fullCorpus.size} B): lasp-fused == parsec ({repr rFusedF})" rFusedF rParsecF

private partial def stdHdrLoop (acc : Array (String × String)) :
    Std.Internal.Parsec.ByteArray.Parser (Array (String × String)) := do
  match ← Std.Http.Protocol.H1.parseSingleHeader {} with
  | none => return acc
  | some h => stdHdrLoop (acc.push h)

-- ---------------------------------------------------------------------------
-- 8. Full Unrestricted LL(1) & Verified Grammar Rewrite Tests
-- ---------------------------------------------------------------------------

inductive ExprTok where
  | num | plus | minus | lp | rp | kwA | kwB | kwC
  deriving DecidableEq, Repr

instance : TokenName ExprTok where
  tokenName
    | .num => "NUM" | .plus => "'+'" | .minus => "'-'"
    | .lp => "'('" | .rp => "')'"
    | .kwA => "'a'" | .kwB => "'b'" | .kwC => "'c'"

def ExprPayload : ExprTok → Type
  | .num => Int
  | _ => Unit

def exprLexer : StagedLexer ByteArray ExprTok ExprPayload :=
  [ Regex.plus (Regex.digit) ==> emitInt .num
  , Regex.char '+' ==> emit .plus
  , Regex.char '-' ==> emit .minus
  , Regex.char '(' ==> emit .lp
  , Regex.char ')' ==> emit .rp
  , Regex.char 'a' ==> emit .kwA
  , Regex.char 'b' ==> emit .kwB
  , Regex.char 'c' ==> emit .kwC
  , Regex.plus (Regex.oneOf " \t\r\n") ==> skip
  ]

-- (1) Full LL(1) nullable-left sequencing: optional sign + chained optionals + many before num
def signedNumGrammar : StagedGrammar ExprTok ExprPayload Int :=
  let optSign : Hoas _ SAct ExprTok ExprPayload Int :=
    (replace (tok ExprTok.minus) (const% (-1 : Int))) <|> eps (const% (1 : Int))
  map (act% fun (p : Int × Int) => p.1 * p.2) (seq optSign (tok ExprTok.num))

def chainedNullGrammar : StagedGrammar ExprTok ExprPayload Int :=
  let optA : Hoas _ SAct ExprTok ExprPayload Int :=
    (replace (tok ExprTok.kwA) (const% (100 : Int))) <|> eps (const% (0 : Int))
  let optB : Hoas _ SAct ExprTok ExprPayload Int :=
    (replace (tok ExprTok.kwB) (const% (10 : Int))) <|> eps (const% (0 : Int))
  let manyC : Hoas _ SAct ExprTok ExprPayload Int :=
    manyFoldL (act% fun (p : Int × Unit) => p.1 + 1) (const% (0 : Int)) (tok ExprTok.kwC)
  map (act% fun (p : ((Int × Int) × Int) × Int) => p.1.1.1 + p.1.1.2 + p.1.2 * 1000 + p.2)
    (seq (seq (seq optA optB) manyC) (tok ExprTok.num))

-- (2) Mutually recursive nullable placeholders on the left of `seq`:
--     Q ::= 'a' Q | ε,  R ::= 'b' Q R | ε  (tests `expandNullSeq` + right-to-left `elimNTsAux`!)
def mutualNullGrammar : StagedGrammar ExprTok ExprPayload Int :=
  (fix2 fun q r =>
    let qBody :=
      map (act% fun (n : Int) => n + 1) (seqR (tok ExprTok.kwA) q)
      <|> eps (const% (0 : Int))
    let rBody :=
      map (act% fun (p : Int × Int) => p.1 + p.2 + 10) (seqR (tok ExprTok.kwB) (seq q r))
      <|> eps (const% (0 : Int))
    (qBody, rBody)).2

-- (3) Direct left-recursion: S ::= S '(' S ')' | ε (exact Dyck pair counter)
def leftRecDyckGrammar : StagedGrammar ExprTok ExprPayload Int :=
  fix fun s =>
    map (act% fun (p : Int × Int) => p.1 + p.2 + 1)
      (seq s (between (tok ExprTok.lp) (tok ExprTok.rp) s))
    <|> eps (const% (0 : Int))

-- (4) Multi-branch direct left-recursion: E ::= E '+' NUM | E '-' NUM | NUM (left-associative!)
def leftRecArithGrammar : StagedGrammar ExprTok ExprPayload Int :=
  fix fun e =>
    map (act% fun (p : Int × Int) => p.1 + p.2) (seq e (seqR (tok ExprTok.plus) (tok ExprTok.num)))
    <|> map (act% fun (p : Int × Int) => p.1 - p.2) (seq e (seqR (tok ExprTok.minus) (tok ExprTok.num)))
    <|> tok ExprTok.num

-- (5) Multi-token left-factoring:
--     ('a' 'b' NUM) | ('a' 'b' '(' NUM ')') | ('a' NUM)
def multiFactorGrammar : StagedGrammar ExprTok ExprPayload Int :=
  map (act% fun (n : Int) => n + 100) (seqR (tok ExprTok.kwA) (seqR (tok ExprTok.kwB) (tok ExprTok.num)))
  <|> map (act% fun (n : Int) => n + 200) (seqR (tok ExprTok.kwA) (seqR (tok ExprTok.kwB) (between (tok ExprTok.lp) (tok ExprTok.rp) (tok ExprTok.num))))
  <|> map (act% fun (n : Int) => n + 300) (seqR (tok ExprTok.kwA) (tok ExprTok.num))

-- (6) Prefix subsumption left-factoring: NUM | NUM '(' NUM ')'
def callOrVarGrammar : StagedGrammar ExprTok ExprPayload Int :=
  tok ExprTok.num
  <|> map (act% fun (p : Int × Int) => p.1 * 100 + p.2)
        (seq (tok ExprTok.num) (between (tok ExprTok.lp) (tok ExprTok.rp) (tok ExprTok.num)))

compile_parser parseSignedNum    (exprLexer, signedNumGrammar)
compile_parser parseChainedNull  (exprLexer, chainedNullGrammar)
compile_parser parseMutualNull   (exprLexer, mutualNullGrammar)
compile_parser parseLeftRecDyck  (exprLexer, leftRecDyckGrammar)
compile_parser parseLeftRecArith (exprLexer, leftRecArithGrammar)
compile_parser parseMultiFactor  (exprLexer, multiFactorGrammar)
compile_parser parseCallOrVar    (exprLexer, callOrVarGrammar)

private def runUnstagedRaw [DecidableEq Tok] [TokenName Tok]
    (lex : StagedLexer ByteArray Tok Payload)
    (g : Grammar SAct Tok Payload [] α) (bs : ByteArray) : Except String α :=
  match Lexer.canonicalize lex with
  | .error e => .error s!"lex: {e}"
  | .ok cl =>
    match Typecheck.typecheck g with
    | .error e => .error s!"typecheck: {e}"
    | .ok cg =>
      let dgnf := DGNFNorm.normalize cg
      match Fusion.interpFused (Fusion.fuse cl dgnf) bs with
      | .ok v => .ok v
      | .error e => .error (e.pretty bs)

private def runLL1AndRewriteTests : IO Unit := do
  IO.println "=== 8. Full Unrestricted LL(1) & Verified Grammar Rewrite Tests ==="
  -- (a) Raw typecheck WITHOUT any rewrite accepts unrestricted nullable-left LL(1)
  assertTrue "raw typecheck accepts nullable-left signedNumGrammar"
    (Typecheck.typecheck (Hoas.toGrammar signedNumGrammar)).isOk
  assertTrue "raw typecheck accepts chainedNullGrammar (opt + opt + many + num)"
    (Typecheck.typecheck (Hoas.toGrammar chainedNullGrammar)).isOk
  assertTrue "raw typecheck accepts mutualNullGrammar (nullable fix2 on left of seq)"
    (Typecheck.typecheck (Hoas.toGrammar mutualNullGrammar)).isOk

  -- (b) Differential checks: compiled == raw-unstaged == expected
  for (s, exp) in #[("42", (42 : Int)), ("-42", (-42 : Int)), ("0", (0 : Int))] do
    let bs := s.toUTF8
    match parseSignedNum bs, runUnstagedRaw exprLexer (Hoas.toGrammar signedNumGrammar) bs with
    | .ok v1, .ok v2 =>
      assertEq s!"signedNum({s}) compiled == expected" v1 exp
      assertEq s!"signedNum({s}) raw-unstaged == expected" v2 exp
    | _, _ => throw <| IO.userError s!"signedNum failed on {s}"

  for (s, exp) in #[("7", (7 : Int)), ("a 7", (107 : Int)), ("b 7", (17 : Int)),
                    ("c c 7", (2007 : Int)), ("a b c c c 5", (3115 : Int))] do
    let bs := s.toUTF8
    match parseChainedNull bs, runUnstagedRaw exprLexer (Hoas.toGrammar chainedNullGrammar) bs with
    | .ok v1, .ok v2 =>
      assertEq s!"chainedNull({s}) compiled == expected" v1 exp
      assertEq s!"chainedNull({s}) raw-unstaged == expected" v2 exp
    | _, _ => throw <| IO.userError s!"chainedNull failed on {s}"

  for (s, exp) in #[("", (0 : Int)), ("b", (10 : Int)), ("b a a", (12 : Int)),
                    ("b a b a a a b", (34 : Int))] do
    let bs := s.toUTF8
    match parseMutualNull bs, runUnstagedRaw exprLexer (Hoas.toGrammar mutualNullGrammar) bs with
    | .ok v1, .ok v2 =>
      assertEq s!"mutualNull({s}) compiled == expected" v1 exp
      assertEq s!"mutualNull({s}) raw-unstaged == expected" v2 exp
    | _, _ => throw <| IO.userError s!"mutualNull failed on {s}"

  -- (c) Direct left recursion: S ::= S '(' S ')' | ε
  assertTrue "raw typecheck rejects unrewritten leftRecDyckGrammar"
    (!(Typecheck.typecheck (Hoas.toGrammar leftRecDyckGrammar)).isOk)
  assertTrue "elimDirectLeftRec makes leftRecDyckGrammar typecheck"
    (Typecheck.typecheck (Rewrite.elimDirectLeftRec (Hoas.toGrammar leftRecDyckGrammar))).isOk
  for (s, exp) in #[("", (0 : Int)), ("()", (1 : Int)), ("()()", (2 : Int)),
                    ("(()())", (3 : Int)), ("(()(()))()", (5 : Int))] do
    let bs := s.toUTF8
    match parseLeftRecDyck bs, runUnstagedRaw exprLexer (Rewrite.rewrite (Hoas.toGrammar leftRecDyckGrammar)) bs with
    | .ok v1, .ok v2 =>
      assertEq s!"leftRecDyck({s}) compiled == expected" v1 exp
      assertEq s!"leftRecDyck({s}) rewritten-unstaged == expected" v2 exp
    | _, _ => throw <| IO.userError s!"leftRecDyck failed on {s}"

  -- (d) Multi-branch direct left recursion: E ::= E '+' NUM | E '-' NUM | NUM (left-associative!)
  assertTrue "raw typecheck rejects unrewritten leftRecArithGrammar"
    (!(Typecheck.typecheck (Hoas.toGrammar leftRecArithGrammar)).isOk)
  for (s, exp) in #[("42", (42 : Int)), ("10 - 3 - 2", (5 : Int)),
                    ("10 - 3 + 2 - 4", (5 : Int)), ("1 + 2 + 3 + 4", (10 : Int))] do
    let bs := s.toUTF8
    match parseLeftRecArith bs, runUnstagedRaw exprLexer (Rewrite.rewrite (Hoas.toGrammar leftRecArithGrammar)) bs with
    | .ok v1, .ok v2 =>
      assertEq s!"leftRecArith({s}) compiled == expected (left-assoc)" v1 exp
      assertEq s!"leftRecArith({s}) rewritten-unstaged == expected" v2 exp
    | _, _ => throw <| IO.userError s!"leftRecArith failed on {s}"

  -- (e) Multi-token left-factoring
  assertTrue "raw typecheck rejects unfactored multiFactorGrammar"
    (!(Typecheck.typecheck (Hoas.toGrammar multiFactorGrammar)).isOk)
  for (s, exp) in #[("a b 5", (105 : Int)), ("a b (5)", (205 : Int)), ("a 5", (305 : Int))] do
    let bs := s.toUTF8
    match parseMultiFactor bs, runUnstagedRaw exprLexer (Rewrite.leftFactor (Hoas.toGrammar multiFactorGrammar)) bs with
    | .ok v1, .ok v2 =>
      assertEq s!"multiFactor({s}) compiled == expected" v1 exp
      assertEq s!"multiFactor({s}) leftFactor-unstaged == expected" v2 exp
    | _, _ => throw <| IO.userError s!"multiFactor failed on {s}"

  -- (f) Prefix subsumption left-factoring: NUM | NUM '(' NUM ')'
  assertTrue "raw typecheck rejects unfactored callOrVarGrammar"
    (!(Typecheck.typecheck (Hoas.toGrammar callOrVarGrammar)).isOk)
  for (s, exp) in #[("5", (5 : Int)), ("5(3)", (503 : Int))] do
    let bs := s.toUTF8
    match parseCallOrVar bs, runUnstagedRaw exprLexer (Rewrite.leftFactor (Hoas.toGrammar callOrVarGrammar)) bs with
    | .ok v1, .ok v2 =>
      assertEq s!"callOrVar({s}) compiled == expected" v1 exp
      assertEq s!"callOrVar({s}) leftFactor-unstaged == expected" v2 exp
    | _, _ => throw <| IO.userError s!"callOrVar failed on {s}"

  -- (g) Standalone unfoldNullableSeq pass preserves semantics
  for (s, exp) in #[("42", (42 : Int)), ("-42", (-42 : Int))] do
    let bs := s.toUTF8
    match runUnstagedRaw exprLexer (Rewrite.unfoldNullableSeq (Hoas.toGrammar signedNumGrammar)) bs with
    | .ok v => assertEq s!"unfoldNullableSeq(signedNum)({s}) == expected" v exp
    | .error e => throw <| IO.userError s!"unfoldNullableSeq failed on {s}: {e}"

-- ---------------------------------------------------------------------------
-- 9. Option B Priority, Backtracking Skip, TableDFA / TableDFA16, coldError & Pratt Tests
-- ---------------------------------------------------------------------------

inductive OptBTok where
  | kwTrue | ident | lt | le | num
  deriving DecidableEq, Repr

instance : TokenName OptBTok where
  tokenName
    | .kwTrue => "'true'" | .ident => "IDENT"
    | .lt => "'<'" | .le => "'<='" | .num => "NUM"

def OptBPayload : OptBTok → Type
  | .ident => String
  | .num => Int
  | _ => Unit

-- Keyword `true` BEFORE `ident`, and `<` BEFORE `<=` (tests both priority & longest-match!)
def optBLexer : StagedLexer ByteArray OptBTok OptBPayload :=
  [ Regex.string "true" ==> emit OptBTok.kwTrue
  , Regex.mkSeq Regex.alpha (Regex.mkStar (Regex.mkAlt Regex.alphaNum (Regex.char '_'))) ==>
      emitWithSpan OptBTok.ident (act% fun (s : Lasp.Runtime.ByteSpan) => s.toStringUnchecked)
  , Regex.char '<' ==> emit OptBTok.lt
  , Regex.string "<=" ==> emit OptBTok.le
  , Regex.plus Regex.digit ==> emitInt OptBTok.num
  , Regex.plus Regex.space ==> skip
  ]

-- Accepts either `true` (code 100) or IDENT (code = length), followed by `<` or `<=` and NUM
def optBFullGrammar : StagedGrammar OptBTok OptBPayload Int :=
  let lhs : Hoas _ SAct OptBTok OptBPayload Int :=
    (replace (tok OptBTok.kwTrue) (const% (100 : Int)))
    <|> map (act% fun (s : String) => Int.ofNat s.length) (tok OptBTok.ident)
  let op : Hoas _ SAct OptBTok OptBPayload Int :=
    (replace (tok OptBTok.lt) (const% (10 : Int)))
    <|> (replace (tok OptBTok.le) (const% (20 : Int)))
  map (act% fun (p : (Int × Int) × Int) => p.1.1 * 1000 + p.1.2 * 10 + p.2)
    (seq (seq lhs op) (tok OptBTok.num))

-- Only accepts IDENT (so higher-priority `true` MUST be rejected, while `true_flag` MUST succeed!)
def optBIdentOnlyGrammar : StagedGrammar OptBTok OptBPayload String :=
  tok OptBTok.ident

-- Only accepts `<` followed by NUM (so longer `<=` MUST be rejected!)
def optBLtOnlyGrammar : StagedGrammar OptBTok OptBPayload Int :=
  seqR (tok OptBTok.lt) (tok OptBTok.num)

compile_parser parseOptBFullDirect      (optBLexer, optBFullGrammar)
compile_parser parseOptBIdentOnlyDirect (optBLexer, optBIdentOnlyGrammar)
compile_parser parseOptBLtOnlyDirect    (optBLexer, optBLtOnlyGrammar)

set_option lasp.codegen.maxDirectStates 0 in
compile_parser parseOptBFullTable       (optBLexer, optBFullGrammar)
set_option lasp.codegen.maxDirectStates 0 in
compile_parser parseOptBIdentOnlyTable  (optBLexer, optBIdentOnlyGrammar)
set_option lasp.codegen.maxDirectStates 0 in
compile_parser parseOptBLtOnlyTable     (optBLexer, optBLtOnlyGrammar)

-- Trailing reject rule test: `skip = "a"` vs token `"ab"`
inductive TrailTok where
  | x | ab
  deriving DecidableEq, Repr

instance : TokenName TrailTok where
  tokenName | .x => "'x'" | .ab => "'ab'"

def trailLexer : EnumLexer ByteArray TrailTok :=
  [ Regex.char 'x' ==> emitEnum TrailTok.x
  , Regex.string "ab" ==> emitEnum TrailTok.ab
  , Regex.char 'a' ==> skip
  ]

def trailGrammar : EnumGrammar TrailTok Unit :=
  enumTok TrailTok.x

compile_parser parseTrailDirect (trailLexer, trailGrammar)

set_option lasp.codegen.maxDirectStates 0 in
compile_parser parseTrailTable (trailLexer, trailGrammar)

-- Skip factoring torture test: `skip = "//"` vs token `"///"` vs token `"/"`
inductive SlashTortureTok where
  | num | slash | tripleSlash
  deriving DecidableEq, Repr

instance : TokenName SlashTortureTok where
  tokenName | .num => "NUM" | .slash => "'/'" | .tripleSlash => "'///'"

def SlashTorturePayload : SlashTortureTok → Type
  | .num => Int
  | _ => Unit

def slashTortureLexer : StagedLexer ByteArray SlashTortureTok SlashTorturePayload :=
  [ Regex.plus Regex.digit ==> emitInt SlashTortureTok.num
  , Regex.string "///" ==> emit SlashTortureTok.tripleSlash
  , Regex.char '/' ==> emit SlashTortureTok.slash
  , Regex.string "//" ==> skip
  , Regex.plus Regex.space ==> skip
  ]

def slashTortureGrammar : StagedGrammar SlashTortureTok SlashTorturePayload Int :=
  let step : Hoas _ SAct SlashTortureTok SlashTorturePayload (Int × Int) :=
    map (act% fun (n : Int) => ((100 : Int), n)) (seqR (tok SlashTortureTok.tripleSlash) (tok SlashTortureTok.num))
    <|> map (act% fun (n : Int) => ((10 : Int), n)) (seqR (tok SlashTortureTok.slash) (tok SlashTortureTok.num))
    <|> map (act% fun (n : Int) => ((1 : Int), n)) (tok SlashTortureTok.num)
  foldL1 (act% fun (p : Int × (Int × Int)) => p.1 * 1000 + p.2.1 * 10 + p.2.2)
    (tok SlashTortureTok.num) step

compile_parser parseSlashTortureDirect (slashTortureLexer, slashTortureGrammar)

set_option lasp.codegen.maxDirectStates 0 in
compile_parser parseSlashTortureTable (slashTortureLexer, slashTortureGrammar)

-- Precedence-climbing (`Hoas.precedenceTable` & `Hoas.exprPrec`) + `/` vs `//` vs `/* */` comments
inductive PrecTok where
  | num | plus | minus | star | slash | caret | bang | lp | rp
  deriving DecidableEq, Repr

instance : TokenName PrecTok where
  tokenName
    | .num => "NUM" | .plus => "'+'" | .minus => "'-'"
    | .star => "'*'" | .slash => "'/'" | .caret => "'^'"
    | .bang => "'!'" | .lp => "'('" | .rp => "')'"

def PrecPayload : PrecTok → Type
  | .num => Int
  | _ => Unit

def blockCommentRx : Regex :=
  Regex.mkSeq (Regex.string "/*")
    (Regex.mkSeq
      (Regex.mkStar (Regex.mkAlt (Regex.noneOf "*") (Regex.mkSeq (Regex.plus (Regex.char '*')) (Regex.noneOf "*/"))))
      (Regex.mkSeq (Regex.plus (Regex.char '*')) (Regex.char '/')))

def precLexer : StagedLexer ByteArray PrecTok PrecPayload :=
  [ Regex.plus Regex.digit ==> emitInt PrecTok.num
  , Regex.char '+' ==> emit PrecTok.plus
  , Regex.char '-' ==> emit PrecTok.minus
  , Regex.char '*' ==> emit PrecTok.star
  , Regex.char '/' ==> emit PrecTok.slash
  , Regex.char '^' ==> emit PrecTok.caret
  , Regex.char '!' ==> emit PrecTok.bang
  , Regex.char '(' ==> emit PrecTok.lp
  , Regex.char ')' ==> emit PrecTok.rp
  , Regex.plus Regex.space ==> skip
  , Regex.mkSeq (Regex.string "//") (Regex.mkStar (Regex.noneOf "\n")) ==> skip
  , blockCommentRx ==> skip
  ]

def intPow (b e : Int) : Int :=
  if e < 0 then 0 else b ^ e.toNat

def precTableGrammar : StagedGrammar PrecTok PrecPayload Int :=
  fix fun expr =>
    let atom :=
      tok PrecTok.num
      <|> between (tok PrecTok.lp) (tok PrecTok.rp) expr
    let preOp :=
      replace (tok PrecTok.minus) (const% (fun (x : Int) => -x))
    let postOp :=
      replace (tok PrecTok.bang) (const% (fun (x : Int) => x + 1000))
    let addOps : List (Hoas _ SAct PrecTok PrecPayload (Int → Int → Int)) :=
      [ replace (tok PrecTok.plus)  (const% (fun (a b : Int) => a + b))
      , replace (tok PrecTok.minus) (const% (fun (a b : Int) => a - b)) ]
    let mulOps : List (Hoas _ SAct PrecTok PrecPayload (Int → Int → Int)) :=
      [ replace (tok PrecTok.star)  (const% (fun (a b : Int) => a * b))
      , replace (tok PrecTok.slash) (const% (fun (a b : Int) => a / b)) ]
    let powOps : List (Hoas _ SAct PrecTok PrecPayload (Int → Int → Int)) :=
      [ replace (tok PrecTok.caret) (const% intPow) ]
    precedenceTable atom
      [ { assoc := .left,  ops := addOps }
      , { assoc := .left,  ops := mulOps }
      , { assoc := .right, ops := powOps } ]
      (prefixOp := some preOp)
      (postfixOp := some postOp)

def exprPrecSimpleGrammar : StagedGrammar PrecTok PrecPayload Int :=
  let op : Hoas _ SAct PrecTok PrecPayload (Hoas.InfixOp Int) :=
    replace (tok PrecTok.plus)  (const% (Hoas.InfixOp.mk 0 Hoas.Assoc.left (fun (a b : Int) => a + b)))
    <|> replace (tok PrecTok.star) (const% (Hoas.InfixOp.mk 1 Hoas.Assoc.left (fun (a b : Int) => a * b)))
    <|> replace (tok PrecTok.caret) (const% (Hoas.InfixOp.mk 2 Hoas.Assoc.right intPow))
  exprPrec (tok PrecTok.num) op

compile_parser parsePrecTableDirect (precLexer, precTableGrammar)
compile_parser parseExprPrecDirect  (precLexer, exprPrecSimpleGrammar)

set_option lasp.codegen.maxDirectStates 0 in
compile_parser parsePrecTableTable  (precLexer, precTableGrammar)

private def toHex2 (v : Nat) : String :=
  let hc (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList [hc ((v >>> 4) &&& 0xF), hc (v &&& 0xF)]

private def toHex16LE (v : Nat) : String :=
  toHex2 (v &&& 0xFF) ++ toHex2 ((v >>> 8) &&& 0xFF)

private def runPhase2OptTests : IO Unit := do
  IO.println "=== 9. Option B Priority, Backtracking Skip, TableDFA/16, coldError & Pratt Tests ==="
  -- (a) Option B priority & longest-match (direct == table == unstaged)
  for (s, exp) in #[("true < 5", (100105 : Int)), ("true <= 5", (100205 : Int)),
                    ("true_flag < 3", (9103 : Int)), ("true_flag <= 7", (9207 : Int)),
                    ("x <= 1", (1201 : Int))] do
    let bs := s.toUTF8
    match parseOptBFullDirect bs, parseOptBFullTable bs, runUnstaged optBLexer optBFullGrammar bs with
    | .ok v1, .ok v2, .ok v3 =>
      assertEq s!"optBFull({s}) direct == expected" v1 exp
      assertEq s!"optBFull({s}) table == expected" v2 exp
      assertEq s!"optBFull({s}) unstaged == expected" v3 exp
    | _, _, _ => throw <| IO.userError s!"optBFull failed on '{s}'"

  -- Higher-priority reject (`true` beats `ident` at equal length), while `true_flag` succeeds
  assertTrue "optBIdentOnly direct rejects 'true'" (!(parseOptBIdentOnlyDirect "true".toUTF8).isOk)
  assertTrue "optBIdentOnly table rejects 'true'" (!(parseOptBIdentOnlyTable "true".toUTF8).isOk)
  assertTrue "optBIdentOnly unstaged rejects 'true'" (!(runUnstaged optBLexer optBIdentOnlyGrammar "true".toUTF8).isOk)
  match parseOptBIdentOnlyDirect "true_flag".toUTF8, parseOptBIdentOnlyTable "true_flag".toUTF8 with
  | .ok v1, .ok v2 =>
    assertEq "optBIdentOnly direct accepts 'true_flag'" v1 "true_flag"
    assertEq "optBIdentOnly table accepts 'true_flag'" v2 "true_flag"
  | _, _ => throw <| IO.userError "optBIdentOnly failed on 'true_flag'"

  -- Longer reject (`<=` beats `<`)
  assertTrue "optBLtOnly direct rejects '<= 1'" (!(parseOptBLtOnlyDirect "<= 1".toUTF8).isOk)
  assertTrue "optBLtOnly table rejects '<= 1'" (!(parseOptBLtOnlyTable "<= 1".toUTF8).isOk)
  match parseOptBLtOnlyDirect "< 42".toUTF8, parseOptBLtOnlyTable "< 42".toUTF8 with
  | .ok v1, .ok v2 =>
    assertEq "optBLtOnly direct accepts '< 42'" v1 (42 : Int)
    assertEq "optBLtOnly table accepts '< 42'" v2 (42 : Int)
  | _, _ => throw <| IO.userError "optBLtOnly failed on '< 42'"

  -- (b) Trailing reject rules (`skip = "a"` vs token `"ab"`)
  assertTrue "trail direct accepts 'xaa'" (parseTrailDirect "xaa".toUTF8).isOk
  assertTrue "trail table accepts 'xaa'" (parseTrailTable "xaa".toUTF8).isOk
  match parseTrailDirect "xab".toUTF8, parseTrailTable "xab".toUTF8, runUnstaged trailLexer trailGrammar "xab".toUTF8 with
  | .error e1, .error e2, .error _ =>
    assertEq "trail direct rejects 'xab' at offset 1" e1.offset 1
    assertEq "trail table rejects 'xab' at offset 1" e2.offset 1
  | _, _, _ => throw <| IO.userError "trail should reject 'xab' at offset 1"

  -- (c) Backtracking-safe skip torture test (`skip = "//"` vs token `"///"` vs `"/"`)
  let slashInput := "1 // 2 /// 3 / 4".toUTF8
  match parseSlashTortureDirect slashInput, parseSlashTortureTable slashInput,
        runUnstaged slashTortureLexer slashTortureGrammar slashInput with
  | .ok v1, .ok v2, .ok v3 =>
    assertEq "slashTorture direct == unstaged" v1 v3
    assertEq "slashTorture table == unstaged" v2 v3
  | _, _, _ => throw <| IO.userError "slashTorture failed on '1 // 2 /// 3 / 4'"

  -- (d) `Hoas.precedenceTable` & `Hoas.exprPrec` + `/` vs `//` vs `/* */` comments
  for (s, exp) in #[
    ("1 + 2 * 3", (7 : Int)),
    ("2 ^ 3 ^ 2", (512 : Int)),
    ("100 / 5 / 2", (10 : Int)),
    ("/* lead */ 100 / 5 // div\n + /* a * / b */ 2 * 3", (26 : Int)),
    ("-3 + 4!", (1001 : Int)),
    ("(1 + 2) * (3 + 4)", (21 : Int)),
    ("--5", (5 : Int))
  ] do
    let bs := s.toUTF8
    match parsePrecTableDirect bs, parsePrecTableTable bs,
          runUnstaged precLexer precTableGrammar bs with
    | .ok v1, .ok v2, .ok v3 =>
      assertEq s!"precTable({s}) direct == expected" v1 exp
      assertEq s!"precTable({s}) table == expected" v2 exp
      assertEq s!"precTable({s}) unstaged == expected" v3 exp
    | _, _, _ => throw <| IO.userError s!"precTable failed on '{s}'"

  for (s, exp) in #[("1 + 2 * 3 ^ 2", (19 : Int)), ("2 ^ 3 ^ 2 + 1", (513 : Int))] do
    let bs := s.toUTF8
    match parseExprPrecDirect bs, runUnstaged precLexer exprPrecSimpleGrammar bs with
    | .ok v1, .ok v2 =>
      assertEq s!"exprPrec({s}) direct == expected" v1 exp
      assertEq s!"exprPrec({s}) unstaged == expected" v2 exp
    | _, _ => throw <| IO.userError s!"exprPrec failed on '{s}'"

  -- Unterminated block comment `/*` backtracks cleanly and produces structured error
  assertTrue "precTable direct rejects unterminated '10 / /*'" (!(parsePrecTableDirect "10 / /*".toUTF8).isOk)
  assertTrue "precTable table rejects unterminated '10 / /*'" (!(parsePrecTableTable "10 / /*".toUTF8).isOk)

  -- (e) Zero-recompilation `coldError` multi-line line/col/expected parity (direct == table)
  let badPrec := "1 + 2\n  * /* c */ + 3".toUTF8
  match parsePrecTableDirect badPrec, parsePrecTableTable badPrec with
  | .error e1, .error e2 =>
    assertEq "coldError precTable line" e1.line 2
    assertEq "coldError precTable col" e1.column 13
    assertEq "coldError precTable direct == table" e1 e2
    assertTrue "coldError precTable expected non-empty" (!e1.expected.isEmpty)
  | _, _ => throw <| IO.userError "Expected error on badPrec"

  -- (f) `TableDFA16` unit test: 260 states (> 255) & tag 300 (> 255), longest-match + reject
  -- Chain: 'a' x 258 -> accept tag 300 at state 258; then 'b' -> reject tag 2 at state 259.
  let numStates16 := 260
  let numClasses16 := 3 -- 0 = other, 1 = 'a' (97), 2 = 'b' (98)
  let eqHex16 := Id.run do
    let mut s := ""
    for i in [0 : 256] do
      let cls := if i == 97 then 1 else if i == 98 then 2 else 0
      s := s ++ toHex2 cls
    return s
  let transHex16 := Id.run do
    let mut s := ""
    for st in [0 : numStates16] do
      let d0 := 65535
      let d1 := if st < 258 then st + 1 else 65535
      let d2 := if st == 258 then 259 else 65535
      s := s ++ toHex16LE d0 ++ toHex16LE d1 ++ toHex16LE d2
    return s
  let accHex16 := Id.run do
    let mut s := ""
    for st in [0 : numStates16] do
      let tag := if st == 258 then 300 else if st == 259 then 2 else 0
      s := s ++ toHex16LE tag
    return s
  let tbl16 := Lasp.Runtime.mkTableDFA16 numStates16.toUSize numClasses16.toUSize eqHex16 transHex16 accHex16
  let a258 := (String.ofList (List.replicate 258 'a')).toUTF8
  let a258b := (String.ofList (List.replicate 258 'a' ++ ['b'])).toUTF8
  let r16Acc := Lasp.Runtime.runTableDFA16 tbl16 a258 a258.usize rfl 0
  assertEq "TableDFA16 accept tag (>255)" (r16Acc >>> 48).toNat 300
  assertEq "TableDFA16 accept endPos (>255)" (r16Acc &&& 0x0000FFFFFFFFFFFF).toNat 258
  let r16Rej := Lasp.Runtime.runTableDFA16 tbl16 a258b a258b.usize rfl 0
  assertEq "TableDFA16 longer reject beats shorter accept" (r16Rej >>> 48).toNat 2
  assertEq "TableDFA16 reject endPos" (r16Rej &&& 0x0000FFFFFFFFFFFF).toNat 259

def main : IO Unit := do
  runNegativeTests
  runByteSetTests
  runErrorTests
  IO.println "=== 4. Differential Verification Across All 10 Benchmark Grammars ==="
  let corpora ← loadCorpora
  checkTriple "dyck"  dyckLexer  dyckGrammar  parseDyck  ParsecBaseline.runDyck  "(()(()))()".toUTF8 corpora.dyck
  checkTriple "sexp"  sexpLexer  sexpGrammar  parseSexp  ParsecBaseline.runSexp  "(a (b c) (d (e f)))".toUTF8 corpora.sexp
  checkTriple "json"  jsonLexer  jsonGrammar  parseJson  ParsecBaseline.runJson  "{\"a\":[1,true,{\"b\":\"hi\\n\"}]} {\"c\":null}".toUTF8 corpora.json
  checkTriple "ppm"   ppmLexer   ppmGrammar   parsePpm   ParsecBaseline.runPpm   "P3\n# comment\n2 1 255\n10 20 30 40 50 60\n".toUTF8 corpora.ppm
  checkTriple "csv"   csvLexer   csvGrammar   parseCsv   ParsecBaseline.runCsv   (genCsv 5 4) corpora.csv
  checkTriple "arith" arithLexer arithGrammar parseArith ParsecBaseline.runArith "let x = 2 + 3 * 4 in if x = 14 then x + 1 else 0".toUTF8 corpora.arith
  checkTriple "pgn"   pgnLexer   pgnGrammar   parsePgn   ParsecBaseline.runPgn   "[Event \"Test\"]\n1. e4 e5 2. Nf3 Nc6 1-0\n".toUTF8 corpora.pgn
  checkTriple "http"  httpLexer  httpGrammar  parseHttp  ParsecBaseline.runHttp  (genHttp 3) corpora.http
  checkTriple "toml"  tomlLexer  tomlGrammar  parseToml  ParsecBaseline.runToml  (genToml 3) corpora.toml
  checkTriple "prom"  promLexer  promGrammar  parseProm  ParsecBaseline.runProm  (genProm 2) corpora.prom
  IO.println "=== 5. Drop-In Lean.Json.parse PoC Verification ==="
  let jsonCases : List (String × String) := [
    ("null", "null"),
    ("true", "true"),
    ("false", "false"),
    ("empty string", "\"\""),
    ("plain ascii string", "\"hello, world!\""),
    ("escapes", "\"a\\nb\\tc\\rd\\\"e\\\\f\\/g\\bh\\fi\""),
    ("bmp unicode escapes", "\"\\u0041\\u03B1\\u4E2D\""),
    ("utf8 multibyte", "\"caf\\u00e9 café αβγ 日本語\""),
    ("utf16 surrogate pair", "\"\\uD83D\\uDE00\""),
    ("lone surrogates", "\"\\uD800|\\uDC00|\\uD800\\u0041\""),
    ("ints and negatives", "[0, -0, 1, -42, 987654321012345678]"),
    ("huge bignums", "[123456789012345678901234567890, -999999999999999999999999.123456789]"),
    ("floats and exponents", "[0.0, -0.0, 3.14159, 1.23e-4, 1.23E+4, 1e10, -2.5e-2]"),
    ("empty containers", "{\"a\": [], \"b\": {}, \"c\": [[], {}]}"),
    ("nested object + dup keys", "{\"x\": 1, \"y\": [true, false, null, {\"k\": \"v\"}], \"x\": 2}")
  ]
  for (label, input) in jsonCases do
    let rStd := Lean.Json.parse input
    let rLasp := LaspBenchLib.StdJsonPoc.parse input
    match rStd, rLasp with
    | .ok j1, .ok j2 =>
      assertTrue s!"StdJsonPoc == Lean.Json.parse ({label})" (j1 == j2)
    | _, _ =>
      throw <| IO.userError s!"StdJsonPoc mismatch on {label}: std={rStd.isOk}, lasp={rLasp.isOk}"
  let badJsonCases : List (String × String) := [
    ("trailing comma", "[1,]"),
    ("leading zero", "01"),
    ("unescaped newline in string", "\"a\nb\""),
    ("invalid escape", "\"\\x\""),
    ("truncated object", "{\"a\": 1"),
    ("trailing garbage", "123 456")
  ]
  for (label, input) in badJsonCases do
    assertTrue s!"StdJsonPoc rejects {label}" (!(LaspBenchLib.StdJsonPoc.parse input).isOk)
    assertTrue s!"Lean.Json.parse rejects {label}" (!(Lean.Json.parse input).isOk)
  -- Prefix parser test on NDJSON stream (all 80 objects of corpora.json!)
  let rec streamAll (bs : ByteArray) (pos : USize) (acc : Array Lean.Json) (limit : Nat) :
      IO (Array Lean.Json) := do
    match limit with
    | 0 => throw <| IO.userError "prefix JSON stream exceeded limit"
    | n + 1 =>
      let mut p := pos
      while p.toNat < bs.size &&
          (bs[p.toNat]! == 32 || bs[p.toNat]! == 9 || bs[p.toNat]! == 10 || bs[p.toNat]! == 13) do
        p := p + 1
      if p.toNat >= bs.size then return acc
      match LaspBenchLib.StdJsonPoc.parseJsonPrefix bs p with
      | .ok (j, p') => streamAll bs p' (acc.push j) n
      | .error e => throw <| IO.userError s!"parseJsonPrefix failed:\n{e.pretty bs}"
  let streamed ← streamAll corpora.json 0 #[] 200
  assertEq s!"parseJsonPrefix streams all objects from corpora.json ({corpora.json.size} B)" streamed.size 80
  -- Compare every single streamed JSON object AST against Lean.Json.parse!
  let wrappedJsonStr :=
    "[" ++ String.intercalate "," (streamed.toList.map Lean.Json.compress) ++ "]"
  match Lean.Json.parse wrappedJsonStr, LaspBenchLib.StdJsonPoc.parse wrappedJsonStr with
  | .ok jStd, .ok jLasp =>
    assertTrue s!"StdJsonPoc == Lean.Json.parse on full {wrappedJsonStr.utf8ByteSize} B JSON corpus" (jStd == jLasp)
  | e1, e2 =>
    throw <| IO.userError s!"Full JSON corpus mismatch: std={e1.isOk}, lasp={e2.isOk}"
  IO.println "=== 6. Drop-In LRAT & SAT Model (bv_decide) Verification ==="
  let lratSample := (
    "c synthetic LRAT proof with RUP, RAT, DEL, empty clause\n" ++
    "10 1 -2 3 0 1 2 3 0\n" ++
    "11 d 1 2 0\n" ++
    "12 -4 5 0 3 10 -6 7 8 -9 10 0\n" ++
    "13 7 0 0\n" ++
    "14 0 10 12 13 0\n"
  ).toUTF8
  match Std.Tactic.BVDecide.LRAT.Parser.Text.parseActions.run lratSample,
        LaspBenchLib.StdLratPoc.parseLratActions lratSample with
  | .ok aStd, .ok aLasp =>
    assertEq "StdLratPoc == LRAT.Parser.Text.parseActions (crafted)" aLasp aStd
  | e1, e2 =>
    throw <| IO.userError s!"LRAT mismatch: std={e1.isOk}, lasp={e2.isOk}"
  let modelSample := (
    "s SATISFIABLE\n" ++
    "v 1 -2 3 4 -5 6\n" ++
    "v -7 8 -9 10 0\n"
  ).toUTF8
  match LaspBenchLib.StdLratPoc.StdModelBaseline.parse.run modelSample,
        LaspBenchLib.StdLratPoc.parseSatModel modelSample with
  | .ok mStd, .ok mLasp =>
    assertEq "StdLratPoc == External.ModelParser.parse (crafted)" mLasp mStd
  | e1, e2 =>
    throw <| IO.userError s!"SAT Model mismatch: std={e1.isOk}, lasp={e2.isOk}"
  IO.println "=== 7. Drop-In Std.Http (H1 + URI) Verification ==="
  let allMethods : List String := [
    "GET", "HEAD", "DELETE", "TRACE", "ACL", "QUERY", "SEARCH", "BASELINE-CONTROL",
    "BIND", "CONNECT", "CHECKIN", "CHECKOUT", "COPY", "LABEL", "LINK", "LOCK",
    "MERGE", "MKACTIVITY", "MKCALENDAR", "MKCOL", "MKREDIRECTREF", "MKWORKSPACE",
    "MOVE", "OPTIONS", "ORDERPATCH", "POST", "PUT", "PATCH", "PRI", "PROPFIND",
    "PROPPATCH", "REBIND", "REPORT", "UNBIND", "UNCHECKOUT", "UNLINK", "UNLOCK",
    "UPDATEREDIRECTREF", "UPDATE", "VERSION-CONTROL"
  ]
  let mut methodsOk := true
  for mStr in allMethods do
    let reqLineBs := s!"{mStr} / HTTP/1.1\r\n".toUTF8
    match (Std.Http.Protocol.H1.parseRequestLine {}).run reqLineBs,
          LaspBenchLib.StdHttpPoc.parseRequestLine reqLineBs 0,
          LaspBenchLib.StdHttpPoc.parseMethodPrefix mStr.toUTF8 0 with
    | .ok hStd, .ok (hLasp, posLasp), .ok (mPref, mEnd) =>
      if hStd.method != hLasp.method || hStd.method != mPref ||
          posLasp.toNat != reqLineBs.size || mEnd.toNat != mStr.utf8ByteSize then
        methodsOk := false
    | _, _, _ => methodsOk := false
  assertTrue "StdHttpPoc == Std.Http.Protocol.H1 (all 40 IANA methods)" methodsOk
  let targetCases : List String := [
    "/",
    "/api/v1/users",
    "/a/b/c/",
    "/search?q=lean4&page=2&flag",
    "/v2/items/42?filter=a%20b&sort=desc&empty="
  ]
  for tgt in targetCases do
    let rStd := Std.Http.RequestTarget.parse? tgt
    let rLasp := LaspBenchLib.StdHttpPoc.parseOriginTarget tgt
    assertTrue s!"StdHttpPoc == RequestTarget.parse? ({tgt})"
      (rStd.map reprStr == rLasp.map reprStr && rStd.isSome)
  let httpReqWithBody := (
    "POST /api/v2/orders?limit=25&active=true HTTP/1.1\r\n" ++
    "Host: api.example.com\r\n" ++
    "User-Agent: lasp-test/1.0\r\n" ++
    "Content-Type: application/json\r\n" ++
    "X-Empty:\r\n" ++
    "X-Trimmed:   hello world  \t\r\n" ++
    "\r\n" ++
    "{\"body\":true}"
  ).toUTF8
  let stdH1Head : Std.Internal.Parsec.ByteArray.Parser
      (Std.Http.Request.Head × Array (String × String) × Nat) := do
    let head ← Std.Http.Protocol.H1.parseRequestLine {}
    let hdrs ← stdHdrLoop #[]
    let pos ← fun it => .success it it.idx
    return (head, hdrs, pos)
  match stdH1Head.run httpReqWithBody, LaspBenchLib.StdHttpPoc.parseHttpHead httpReqWithBody 0 with
  | .ok (hStd, hdrsStd, posStd), .ok (hLasp, hdrsLasp, posLasp) =>
    assertTrue "StdHttpPoc == H1.parseRequestLine (method/version/uri)"
      (hStd.method == hLasp.method && hStd.version == hLasp.version && reprStr hStd.uri == reprStr hLasp.uri)
    assertEq "StdHttpPoc == H1.parseSingleHeader loop (headers)" hdrsLasp hdrsStd
    assertEq "StdHttpPoc == H1 body start offset (prefix preservation)" posLasp.toNat posStd
  | e1, e2 =>
    throw <| IO.userError s!"HTTP head mismatch: std={e1.isOk}, lasp={e2.isOk}"
  runLL1AndRewriteTests
  runPhase2OptTests
  IO.println "\nALL LASP TESTS PASSED!"
