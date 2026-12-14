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
  IO.println "\nALL LASP TESTS PASSED!"
