import Lean.Data.Json
import Std.Tactic.BVDecide.LRAT.Parser
import Lean.Meta.Tactic.BVDecide.External
import Std.Http.Protocol.H1.Parser
import Std.Http.Data.URI
import Lasp
import LaspBenchLib

/-!
# LaspBench Main

High-precision local benchmark harness for `lasp` comparing:
- `lasp-fused` (staged metaprogramming compiled parsers)
- `Std.Internal.Parsec.ByteArray` (Lean 4 standard library parser combinators)

Supports:
- `--verify`: verify 100% agreement on all 11 full corpora
- `--stats`: print DGNF / Fusion / DFA compile-time stats for all 11 grammars
- default: run warm + multi-sample median latency & throughput benchmarks
-/

open Lasp
open LaspBench

private def sortArray (a : Array Nat) : Array Nat :=
  a.qsort (· < ·)

private def formatFixed1 (x : Float) : String :=
  let scaled := (x * 10.0 + 0.5).toUInt64.toNat
  let whole := scaled / 10
  let frac := scaled % 10
  s!"{whole}.{frac}"

private def formatFixed2 (x : Float) : String :=
  let scaled := (x * 100.0 + 0.5).toUInt64.toNat
  let whole := scaled / 100
  let frac := scaled % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{fracStr}"

private def padRight (s : String) (w : Nat) : String :=
  if s.length >= w then s
  else s ++ String.ofList (List.replicate (w - s.length) ' ')

private def padLeft (s : String) (w : Nat) : String :=
  if s.length >= w then s
  else String.ofList (List.replicate (w - s.length) ' ') ++ s

/-- Opaque `IO` barrier preventing LCNF/C loop-invariant code motion of pure parsers. -/
@[noinline] private def hideInput (bs : ByteArray) : IO ByteArray :=
  pure bs

@[noinline] private def hideString (s : String) : IO String :=
  pure s

/-- Opaque sink preventing dead-code elimination of benchmarked parser results. -/
@[noinline] private def consumeResult (ref : IO.Ref UInt64) (ok : Bool) : IO Unit := do
  let v ← ref.get
  ref.set (v + if ok then 1 else 0)

/-- Benchmark `f input` using adaptive batching to amortize clock overhead,
    returning `(medianUs, minUs, mbPerSec)`. -/
private def benchFn (f : ByteArray → Bool) (input : ByteArray)
    (sink : IO.Ref UInt64) (warmupIters : Nat := 5) (samples : Nat := 15) :
    IO (Float × Float × Float) := do
  -- Warmup & measure single iteration cost to choose batch size (~20ms per sample)
  let t0 ← IO.monoNanosNow
  for _ in [0 : warmupIters] do
    let bs ← hideInput input
    consumeResult sink (f bs)
  let t1 ← IO.monoNanosNow
  let avgNs := max 1 ((t1 - t0) / max 1 warmupIters)
  let targetSampleNs : Nat := 20_000_000 -- 20 ms per sample
  let batch := max 1 (min 500 (targetSampleNs / avgNs))
  let mut timesNs : Array Nat := Array.mkEmpty samples
  for _ in [0 : samples] do
    let s0 ← IO.monoNanosNow
    for _ in [0 : batch] do
      let bs ← hideInput input
      consumeResult sink (f bs)
    let s1 ← IO.monoNanosNow
    timesNs := timesNs.push ((s1 - s0) / batch)
  let sorted := sortArray timesNs
  let medNs := sorted[sorted.size / 2]!
  let minNs := sorted[0]!
  let medUs := medNs.toFloat / 1000.0
  let minUs := minNs.toFloat / 1000.0
  -- Throughput in MB/s (10^6 bytes/sec = bytes / us)
  let mbps := if medUs > 0.0 then input.size.toFloat / medUs else 0.0
  return (medUs, minUs, mbps)

private def printStats : IO Unit := do
  IO.println "Grammar   | NTs | Loops | DGNF Prods | Fused Prods | PrefixConflicts"
  IO.println "----------+-----+-------+------------+-------------+----------------"
  let showOne {Tok : Type} [DecidableEq Tok] [TokenName Tok] {Payload : Tok → Type} {α : Type}
      (name : String) (lex : StagedLexer ByteArray Tok Payload) (g : Hoas [] SAct Tok Payload α) : IO Unit := do
    match Codegen.buildPlan lex g with
    | .error e => IO.println s!"{name}: ERROR {e}"
    | .ok p =>
      IO.println s!"{padRight name 9} | {padLeft (toString p.dgnfStats.ntCount) 3} | {padLeft (toString p.dgnfStats.loopCount) 5} | {padLeft (toString p.dgnfStats.prodCount) 10} | {padLeft (toString p.fusedStats.prodCount) 11} | {padLeft (toString p.fusedStats.prefixConflictNTs) 15}"
  showOne "dyck"  dyckLexer  dyckGrammar
  showOne "sexp"  sexpLexer  sexpGrammar
  showOne "json"  jsonLexer  jsonGrammar
  showOne "ppm"   ppmLexer   ppmGrammar
  showOne "csv"   csvLexer   csvGrammar
  showOne "arith" arithLexer arithGrammar
  showOne "pgn"   pgnLexer   pgnGrammar
  showOne "http"    httpLexer    httpGrammar
  showOne "toml"    tomlLexer    tomlGrammar
  showOne "prom"    promLexer    promGrammar
  showOne "biscuit" biscuitLexer biscuitGrammar

private def runOneBench {α : Type} [BEq α] [Repr α]
    (sink : IO.Ref UInt64)
    (name : String) (input : ByteArray)
    (fused : ByteArray → Except ParseError α)
    (parsec : ByteArray → Except String α) : IO Float := do
  -- Verify before benchmarking
  let v1 ← match fused input with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"{name} lasp-fused failed:\n{e.pretty input}"
  let v2 ← match parsec input with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"{name} parsec failed: {e}"
  if v1 != v2 then
    throw <| IO.userError s!"{name} mismatch: fused={repr v1} vs parsec={repr v2}"
  let (fMed, _, fMbps) ← benchFn (fun bs => (fused bs).isOk) input sink
  let (pMed, _, pMbps) ← benchFn (fun bs => (parsec bs).isOk) input sink
  let ratio := if fMed > 0.0 then pMed / fMed else 0.0
  let sizeKB := input.size / 1024
  IO.println s!"{padRight name 7} | {padLeft s!"{sizeKB} KB" 6} | {padLeft s!"{formatFixed1 fMed} us" 10} ({padLeft s!"{formatFixed1 fMbps} MB/s" 11}) | {padLeft s!"{formatFixed1 pMed} us" 11} ({padLeft s!"{formatFixed1 pMbps} MB/s" 10}) | {padLeft s!"{formatFixed2 ratio}x" 7}"
  return ratio

private def runHandwritten : IO Unit := do
  let c ← loadCorpora
  let sink ← IO.mkRef (0 : UInt64)
  IO.println "Benchmark |  Size  |         lasp-fused         |     Handwritten Lean 4     |  Ratio"
  IO.println "----------+--------+----------------------------+----------------------------+--------"
  let one {α : Type} [BEq α] [Repr α] (name : String) (input : ByteArray)
      (fused : ByteArray → Except ParseError α) (hw : ByteArray → Except String α) : IO Float := do
    let v1 ← match fused input with
      | .ok v => pure v
      | .error e => throw <| IO.userError s!"{name} fused err: {e.pretty input}"
    let v2 ← match hw input with
      | .ok v => pure v
      | .error e => throw <| IO.userError s!"{name} hw err: {e}"
    if v1 != v2 then
      throw <| IO.userError s!"{name} mismatch: fused={repr v1} vs hw={repr v2}"
    let (fMed, _, fMbps) ← benchFn (fun bs => (fused bs).isOk) input sink
    let (hMed, _, hMbps) ← benchFn (fun bs => (hw bs).isOk) input sink
    let ratio := if fMed > 0.0 then hMed / fMed else 0.0
    let sizeKB := input.size / 1024
    IO.println s!"{padRight name 9} | {padLeft s!"{sizeKB} KB" 6} | {padLeft s!"{formatFixed1 fMed} us" 10} ({padLeft s!"{formatFixed1 fMbps} MB/s" 11}) | {padLeft s!"{formatFixed1 hMed} us" 10} ({padLeft s!"{formatFixed1 hMbps} MB/s" 11}) | {padLeft s!"{formatFixed2 ratio}x" 7}"
    return ratio
  let r1 ← one "http" c.http parseHttp HandwrittenBaseline.runHttp
  let r2 ← one "json" c.json parseJson HandwrittenBaseline.runJson
  let r3 ← one "ppm"  c.ppm  parsePpm  HandwrittenBaseline.runPpm
  let r4 ← one "dyck" c.dyck parseDyck HandwrittenBaseline.runDyck
  let gm := Float.pow (r1 * r2 * r3 * r4) 0.25
  let check ← sink.get
  IO.println "----------+--------+----------------------------+----------------------------+--------"
  IO.println s!"Geomean (lasp-fused vs Handwritten Lean 4): {formatFixed2 gm}x (runs={check})"

private def runUnstaged : IO Unit := do
  let sink ← IO.mkRef (0 : UInt64)
  let smallHttp := genHttp 10
  let smallCsv  := genCsv 25 8
  let smallToml := genToml 10
  let smallProm := genProm 15
  IO.println "Benchmark |  Size  |         lasp-fused         |       lasp-unstaged        | Speedup"
  IO.println "----------+--------+----------------------------+----------------------------+--------"
  let one {Tok : Type} [DecidableEq Tok] [TokenName Tok] {Payload : Tok → Type} {α : Type}
      (name : String) (input : ByteArray)
      (lex : StagedLexer ByteArray Tok Payload) (g : Hoas [] SAct Tok Payload α)
      (fused : ByteArray → Except ParseError α) : IO Float := do
    let unstaged : ByteArray → Bool :=
      match Lexer.canonicalize lex with
      | .error _ => fun _ => false
      | .ok cl =>
        match Typecheck.typecheck (Hoas.toGrammar g) with
        | .error _ => fun _ => false
        | .ok cg =>
          let dgnf := DGNFNorm.normalize cg
          let fg := Fusion.fuse cl dgnf
          fun bs => (Fusion.interpFused fg bs).isOk
    if !unstaged input then
      throw <| IO.userError s!"{name} unstaged failed!"
    let (fMed, _, fMbps) ← benchFn (fun bs => (fused bs).isOk) input sink 5 11
    let (uMed, _, uMbps) ← benchFn unstaged input sink 2 7
    let ratio := if fMed > 0.0 then uMed / fMed else 0.0
    IO.println s!"{padRight name 9} | {padLeft s!"{input.size} B" 6} | {padLeft s!"{formatFixed1 fMed} us" 10} ({padLeft s!"{formatFixed1 fMbps} MB/s" 11}) | {padLeft s!"{formatFixed1 uMed} us" 10} ({padLeft s!"{formatFixed1 uMbps} MB/s" 11}) | {padLeft s!"{formatFixed1 ratio}x" 7}"
    return ratio
  let r1 ← one "http" smallHttp httpLexer httpGrammar parseHttp
  let r2 ← one "csv"  smallCsv  csvLexer  csvGrammar  parseCsv
  let r3 ← one "toml" smallToml tomlLexer tomlGrammar parseToml
  let r4 ← one "prom" smallProm promLexer promGrammar parseProm
  let gm := Float.pow (r1 * r2 * r3 * r4) 0.25
  let check ← sink.get
  IO.println "----------+--------+----------------------------+----------------------------+--------"
  IO.println s!"Geomean staging speedup (lasp-fused vs lasp-unstaged): {formatFixed1 gm}x (runs={check})"

private def benchStringFn (f : String → Bool) (input : String)
    (sink : IO.Ref UInt64) (warmupIters : Nat := 5) (samples : Nat := 15) :
    IO (Float × Float × Float) := do
  let nBytes := input.utf8ByteSize
  let t0 ← IO.monoNanosNow
  for _ in [0 : warmupIters] do
    let s ← hideString input
    consumeResult sink (f s)
  let t1 ← IO.monoNanosNow
  let avgNs := max 1 ((t1 - t0) / max 1 warmupIters)
  let targetSampleNs : Nat := 20_000_000
  let batch := max 1 (targetSampleNs / avgNs)
  let mut times : Array Nat := Array.mkEmpty samples
  for _ in [0 : samples] do
    let s0 ← IO.monoNanosNow
    for _ in [0 : batch] do
      let s ← hideString input
      consumeResult sink (f s)
    let s1 ← IO.monoNanosNow
    times := times.push ((s1 - s0) / batch)
  let sorted := sortArray times
  let medNs := sorted[samples / 2]!
  let minNs := sorted[0]!
  let medUs := medNs.toFloat / 1000.0
  let minUs := minNs.toFloat / 1000.0
  let mbPerSec := if medUs > 0.0 then nBytes.toFloat / medUs else 0.0
  return (medUs, minUs, mbPerSec)

private def genEscapeRichJson (n : Nat) : String := Id.run do
  let mut s := "["
  for i in [0 : n] do
    if i > 0 then s := s ++ ","
    s := s ++ s!"\{\"id\":{i},\"name\":\"user_{i}_café\",\"msg\":\"line1\\nline2\\t\\\"quoted\\\"\\u0041\",\"score\":{i}.{(i * 37) % 1000},\"active\":{if i % 2 == 0 then "true" else "false"},\"tags\":[\"alpha\",\"beta\",\"gamma\"],\"meta\":null}"
  return s ++ "]"

private def genNumericJson (n : Nat) : String := Id.run do
  let mut s := "["
  for i in [0 : n] do
    if i > 0 then s := s ++ ","
    let neg := if i % 3 == 0 then "-" else ""
    s := s ++ s!"[{neg}{i * 17 + 3},{neg}{i}.{(i * 13) % 997},{i % 100}.5e-{(i % 5) + 1},{if i % 2 == 0 then "true" else "false"}]"
  return s ++ "]"

private def runJsonStdlib : IO Unit := do
  let c ← loadCorpora
  let sink ← IO.mkRef (0 : UInt64)
  -- Stream the 80 real JSON objects from corpora.json and wrap into one valid JSON document
  let mut objs : Array Lean.Json := #[]
  let mut p : USize := 0
  while p.toNat < c.json.size do
    while p.toNat < c.json.size &&
        (c.json[p.toNat]! == 32 || c.json[p.toNat]! == 9 ||
         c.json[p.toNat]! == 10 || c.json[p.toNat]! == 13) do
      p := p + 1
    if p.toNat >= c.json.size then break
    match LaspBenchLib.StdJsonPoc.parseJsonPrefix c.json p with
    | .ok (j, p') => objs := objs.push j; p := p'
    | .error e => throw <| IO.userError s!"parseJsonPrefix error:\n{e.pretty c.json}"
  let realDoc := "[" ++ String.intercalate "," (objs.toList.map Lean.Json.compress) ++ "]"
  let escDoc := genEscapeRichJson 800
  let numDoc := genNumericJson 3000
  let docs : List (String × String) := [
    ("real-80obj", realDoc),
    ("esc-utf8",   escDoc),
    ("num-arrays", numDoc)
  ]
  IO.println "Corpus     |  Size  |  lasp-json (String)        |  lasp-json (ByteArray)     |  Lean.Json.parse (Std)     | Str/Std | BA/Std"
  IO.println "-----------+--------+----------------------------+----------------------------+----------------------------+---------+-------"
  let mut prodStr := 1.0
  let mut prodBA := 1.0
  for (name, str) in docs do
    let bs := str.toUTF8
    match Lean.Json.parse str, LaspBenchLib.StdJsonPoc.parse str with
    | .ok j1, .ok j2 =>
      if !(j1 == j2) then throw <| IO.userError s!"AST mismatch on {name}!"
    | _, _ => throw <| IO.userError s!"Parse failed on {name}!"
    let (sMed, _, sMbps) ← benchStringFn (fun s => (LaspBenchLib.StdJsonPoc.parse s).isOk) str sink
    let (bMed, _, bMbps) ← benchFn (fun b => (LaspBenchLib.StdJsonPoc.parseBytes b).isOk) bs sink
    let (stdMed, _, stdMbps) ← benchStringFn (fun s => (Lean.Json.parse s).isOk) str sink
    let rStr := if sMed > 0.0 then stdMed / sMed else 0.0
    let rBA := if bMed > 0.0 then stdMed / bMed else 0.0
    prodStr := prodStr * rStr
    prodBA := prodBA * rBA
    let kb := str.utf8ByteSize / 1024
    IO.println s!"{padRight name 10} | {padLeft s!"{kb} KB" 6} | {padLeft s!"{formatFixed1 sMed} us" 10} ({padLeft s!"{formatFixed1 sMbps} MB/s" 11}) | {padLeft s!"{formatFixed1 bMed} us" 10} ({padLeft s!"{formatFixed1 bMbps} MB/s" 11}) | {padLeft s!"{formatFixed1 stdMed} us" 10} ({padLeft s!"{formatFixed1 stdMbps} MB/s" 11}) | {padLeft s!"{formatFixed2 rStr}x" 7} | {padLeft s!"{formatFixed2 rBA}x" 6}"
  let gmStr := Float.pow prodStr (1.0 / 3.0)
  let gmBA := Float.pow prodBA (1.0 / 3.0)
  let check ← sink.get
  IO.println "-----------+--------+----------------------------+----------------------------+----------------------------+---------+-------"
  IO.println s!"Geomean speedup vs Lean.Json.parse: String drop-in = {formatFixed2 gmStr}x, ByteArray = {formatFixed2 gmBA}x (runs={check})"

private def genLratProof (nActions : Nat) : ByteArray := Id.run do
  let mut s := "c generated LRAT proof benchmark\n"
  for i in [1 : nActions + 1] do
    if i % 20 == 0 then
      s := s ++ s!"c comment checkpoint {i}\n"
    if i % 5 == 0 then
      s := s ++ s!"{i} d {i - 4} {i - 3} {i - 2} 0\n"
    else if i % 7 == 0 then
      s := s ++ s!"{i} {i % 97 + 1} -{(i * 3) % 97 + 1} {(i * 7) % 97 + 1} 0 {max 1 (i - 1)} {max 1 (i - 2)} -{max 1 (i - 3)} {max 1 (i - 4)} {max 1 (i - 5)} 0\n"
    else
      s := s ++ s!"{i} {i % 131 + 1} -{(i * 5) % 131 + 1} {(i * 11) % 131 + 1} -{(i * 13) % 131 + 1} 0 {max 1 (i - 1)} {max 1 (i - 2)} {max 1 (i - 3)} {max 1 (i - 4)} 0\n"
  s := s ++ s!"{nActions + 1} 0 {nActions} {max 1 (nActions - 1)} 0\n"
  return s.toUTF8

private def genSatModel (nLines litsPerLine : Nat) : ByteArray := Id.run do
  let mut s := "s SATISFIABLE\n"
  let mut v := 1
  for line in [0 : nLines] do
    s := s ++ "v"
    for _ in [0 : litsPerLine] do
      if v % 2 == 0 then s := s ++ s!" -{v}" else s := s ++ s!" {v}"
      v := v + 1
    if line + 1 == nLines then
      s := s ++ " 0\n"
    else
      s := s ++ "\n"
  return s.toUTF8

private def genHttpRequestHeads (n : Nat) : Array ByteArray := Id.run do
  let methods := #[
    "GET", "POST", "PUT", "DELETE", "PATCH", "OPTIONS", "HEAD",
    "PROPFIND", "PROPPATCH", "UPDATE", "VERSION-CONTROL"
  ]
  let mut arr : Array ByteArray := Array.mkEmpty n
  for i in [0 : n] do
    let m := methods[i % methods.size]!
    let req :=
      s!"{m} /api/v2/users/{i}/orders?limit=25&page={i % 10}&sort=desc HTTP/1.1\r\n" ++
      s!"Host: api-{i % 16}.example.com\r\n" ++
      "User-Agent: Mozilla/5.0 (X11; Linux x86_64) lasp-bench/1.0\r\n" ++
      "Accept: application/json, text/plain, */*\r\n" ++
      "Accept-Encoding: gzip, deflate, br\r\n" ++
      "Connection: keep-alive\r\n" ++
      s!"X-Request-Id: req-000{i}-abcdef\r\n" ++
      "Content-Type: application/json\r\n" ++
      "Content-Length: 42\r\n" ++
      "\r\n" ++
      "{\"payload\":\"untouched-body-bytes\"}"
    arr := arr.push req.toUTF8
  return arr

private def genOriginTargets (n : Nat) : Array ByteArray := Id.run do
  let mut arr : Array ByteArray := Array.mkEmpty n
  for i in [0 : n] do
    let tgt := s!"/api/v2/orgs/org-{i % 50}/projects/proj-{i}/items?limit=50&offset={i * 10}&filter=active&tag=v{i % 7}"
    arr := arr.push tgt.toUTF8
  return arr

private def benchBatch {α : Type} (f : α → Bool) (items : Array α) (totalBytes : Nat)
    (sink : IO.Ref UInt64) (warmupIters : Nat := 3) (samples : Nat := 15) :
    IO (Float × Float × Float) := do
  let runAll : IO Bool := do
    let mut ok := true
    for x in items do
      if !f x then ok := false
    return ok
  let t0 ← IO.monoNanosNow
  for _ in [0 : warmupIters] do
    consumeResult sink (← runAll)
  let t1 ← IO.monoNanosNow
  let avgNs := max 1 ((t1 - t0) / max 1 warmupIters)
  let batch := max 1 (20_000_000 / avgNs)
  let mut times : Array Nat := Array.mkEmpty samples
  for _ in [0 : samples] do
    let s0 ← IO.monoNanosNow
    for _ in [0 : batch] do
      consumeResult sink (← runAll)
    let s1 ← IO.monoNanosNow
    times := times.push ((s1 - s0) / batch)
  let sorted := sortArray times
  let medNs := sorted[samples / 2]!
  let minNs := sorted[0]!
  let medUs := medNs.toFloat / 1000.0
  let minUs := minNs.toFloat / 1000.0
  let mbPerSec := if medUs > 0.0 then totalBytes.toFloat / medUs else 0.0
  return (medUs, minUs, mbPerSec)

private partial def stdHdrLoop (acc : Array (String × String)) :
    Std.Internal.Parsec.ByteArray.Parser (Array (String × String)) := do
  match ← Std.Http.Protocol.H1.parseSingleHeader {} with
  | none => return acc
  | some h => stdHdrLoop (acc.push h)

private def runStdlibAll : IO Unit := do
  let sink ← IO.mkRef (0 : UInt64)
  -- 1. LRAT Text (5,000 actions ~ 210 KB)
  let lratBs := genLratProof 5000
  match Std.Tactic.BVDecide.LRAT.Parser.Text.parseActions.run lratBs,
        LaspBenchLib.StdLratPoc.parseLratActions lratBs with
  | .ok a1, .ok a2 => if a1 != a2 then throw <| IO.userError "LRAT benchmark AST mismatch!"
  | _, _ => throw <| IO.userError "LRAT benchmark parse failure!"
  -- 2. SAT Witness Model (1,500 lines x 20 lits = 30,000 literals ~ 180 KB)
  let modelBs := genSatModel 1500 20
  match LaspBenchLib.StdLratPoc.StdModelBaseline.parse.run modelBs,
        LaspBenchLib.StdLratPoc.parseSatModel modelBs with
  | .ok m1, .ok m2 => if m1 != m2 then throw <| IO.userError "SAT Model benchmark AST mismatch!"
  | _, _ => throw <| IO.userError "SAT Model benchmark parse failure!"
  -- 3. HTTP/1.1 Request Heads (500 requests ~ 180 KB)
  let httpReqs := genHttpRequestHeads 500
  let httpBytes := httpReqs.foldl (fun acc b => acc + b.size) 0
  let stdH1Head : Std.Internal.Parsec.ByteArray.Parser (Std.Http.Request.Head × Array (String × String)) := do
    let head ← Std.Http.Protocol.H1.parseRequestLine {}
    let hdrs ← stdHdrLoop #[]
    return (head, hdrs)
  for req in httpReqs do
    match stdH1Head.run req, LaspBenchLib.StdHttpPoc.parseHttpHead req 0 with
    | .ok (h1, hs1), .ok (h2, hs2, _) =>
      if h1.method != h2.method || h1.version != h2.version || reprStr h1.uri != reprStr h2.uri || hs1 != hs2 then
        throw <| IO.userError "HTTP head benchmark mismatch!"
    | _, _ => throw <| IO.userError "HTTP head benchmark parse failure!"
  -- 4. HTTP/1.1 Request-Line across all 40 IANA methods (40 x 100 = 4,000 request-lines)
  let methodLines : Array ByteArray := #[
    "GET", "HEAD", "DELETE", "TRACE", "ACL", "QUERY", "SEARCH", "BASELINE-CONTROL",
    "BIND", "CONNECT", "CHECKIN", "CHECKOUT", "COPY", "LABEL", "LINK", "LOCK",
    "MERGE", "MKACTIVITY", "MKCALENDAR", "MKCOL", "MKREDIRECTREF", "MKWORKSPACE",
    "MOVE", "OPTIONS", "ORDERPATCH", "POST", "PUT", "PATCH", "PRI", "PROPFIND",
    "PROPPATCH", "REBIND", "REPORT", "UNBIND", "UNCHECKOUT", "UNLINK", "UNLOCK",
    "UPDATEREDIRECTREF", "UPDATE", "VERSION-CONTROL"
  ].map fun m => s!"{m} /api/v1/res HTTP/1.1\r\n".toUTF8
  let mut reqLineBatch : Array ByteArray := Array.mkEmpty 4000
  for _ in [0 : 100] do
    reqLineBatch := reqLineBatch ++ methodLines
  let reqLineBytes := reqLineBatch.foldl (fun acc b => acc + b.size) 0
  -- 5. RFC 3986 Origin-Form Request Targets (2,000 targets ~ 160 KB)
  let targets := genOriginTargets 2000
  let targetBytes := targets.foldl (fun acc b => acc + b.size) 0
  for tgt in targets do
    let r1 := (Std.Http.URI.Parser.parseRequestTarget <* Std.Internal.Parsec.eof).run tgt |>.toOption
    let r2 := LaspBenchLib.StdHttpPoc.parseOriginTargetBytes tgt
    if r1.map reprStr != r2.map reprStr || r1.isNone then
      throw <| IO.userError "Origin target benchmark mismatch!"
  -- 6. Lean.Json.parse (real-80obj corpus)
  let c ← loadCorpora
  let mut objs : Array Lean.Json := #[]
  let mut p : USize := 0
  while p.toNat < c.json.size do
    while p.toNat < c.json.size &&
        (c.json[p.toNat]! == 32 || c.json[p.toNat]! == 9 ||
         c.json[p.toNat]! == 10 || c.json[p.toNat]! == 13) do
      p := p + 1
    if p.toNat >= c.json.size then break
    match LaspBenchLib.StdJsonPoc.parseJsonPrefix c.json p with
    | .ok (j, p') => objs := objs.push j; p := p'
    | .error e => throw <| IO.userError s!"parseJsonPrefix error:\n{e.pretty c.json}"
  let realJsonStr := "[" ++ String.intercalate "," (objs.toList.map Lean.Json.compress) ++ "]"

  IO.println "Stdlib Drop-In Benchmark  |  Size  |         lasp-dropin        |        Lean 4 Stdlib       | Speedup"
  IO.println "--------------------------+--------+----------------------------+----------------------------+--------"
  let printRow (name : String) (sz : Nat) (lMed lMbps sMed sMbps : Float) : IO Float := do
    let ratio := if lMed > 0.0 then sMed / lMed else 0.0
    let kb := sz / 1024
    IO.println s!"{padRight name 25} | {padLeft s!"{kb} KB" 6} | {padLeft s!"{formatFixed1 lMed} us" 10} ({padLeft s!"{formatFixed1 lMbps} MB/s" 11}) | {padLeft s!"{formatFixed1 sMed} us" 10} ({padLeft s!"{formatFixed1 sMbps} MB/s" 11}) | {padLeft s!"{formatFixed2 ratio}x" 7}"
    return ratio

  let (l1, _, lm1) ← benchFn (fun b => (LaspBenchLib.StdLratPoc.parseLratActions b).isOk) lratBs sink
  let (s1, _, sm1) ← benchFn (fun b => (Std.Tactic.BVDecide.LRAT.Parser.Text.parseActions.run b).isOk) lratBs sink
  let r1 ← printRow "LRAT.Parser.Text" lratBs.size l1 lm1 s1 sm1

  let (l2, _, lm2) ← benchFn (fun b => (LaspBenchLib.StdLratPoc.parseSatModel b).isOk) modelBs sink
  let (s2, _, sm2) ← benchFn (fun b => (LaspBenchLib.StdLratPoc.StdModelBaseline.parse.run b).isOk) modelBs sink
  let r2 ← printRow "BVDecide.ModelParser" modelBs.size l2 lm2 s2 sm2

  let (l3, _, lm3) ← benchBatch (fun b => (LaspBenchLib.StdHttpPoc.parseHttpHead b 0).isOk) httpReqs httpBytes sink
  let (s3, _, sm3) ← benchBatch (fun b => (stdH1Head.run b).isOk) httpReqs httpBytes sink
  let r3 ← printRow "Std.Http.H1 (Head+Hdrs)" httpBytes l3 lm3 s3 sm3

  let (l4, _, lm4) ← benchBatch (fun b => (LaspBenchLib.StdHttpPoc.parseRequestLine b 0).isOk) reqLineBatch reqLineBytes sink
  let (s4, _, sm4) ← benchBatch (fun b => ((Std.Http.Protocol.H1.parseRequestLine {}).run b).isOk) reqLineBatch reqLineBytes sink
  let r4 ← printRow "Std.Http.H1.ReqLine(40m)" reqLineBytes l4 lm4 s4 sm4

  let (l5, _, lm5) ← benchBatch (fun b => (LaspBenchLib.StdHttpPoc.parseOriginTargetBytes b).isSome) targets targetBytes sink
  let (s5, _, sm5) ← benchBatch (fun b => ((Std.Http.URI.Parser.parseRequestTarget <* Std.Internal.Parsec.eof).run b).isOk) targets targetBytes sink
  let r5 ← printRow "Std.Http.RequestTarget" targetBytes l5 lm5 s5 sm5

  let (l6, _, lm6) ← benchStringFn (fun s => (LaspBenchLib.StdJsonPoc.parse s).isOk) realJsonStr sink
  let (s6, _, sm6) ← benchStringFn (fun s => (Lean.Json.parse s).isOk) realJsonStr sink
  let r6 ← printRow "Lean.Json.parse (String)" realJsonStr.utf8ByteSize l6 lm6 s6 sm6

  let gm := Float.pow (r1 * r2 * r3 * r4 * r5 * r6) (1.0 / 6.0)
  let check ← sink.get
  IO.println "--------------------------+--------+----------------------------+----------------------------+--------"
  IO.println s!"Geomean speedup across all 6 Lean 4 stdlib drop-ins: {formatFixed2 gm}x (runs={check})"

def main (args : List String) : IO Unit := do
  match args with
  | ["--stats"] => printStats
  | ["--handwritten"] => runHandwritten
  | ["--unstaged"] => runUnstaged
  | ["--json-stdlib"] => runJsonStdlib
  | ["--stdlib"] => runStdlibAll
  | _ =>
    let c ← loadCorpora
    let sink ← IO.mkRef (0 : UInt64)
    IO.println "Benchmark |  Size  |         lasp-fused         |       Std.Parsec.BA        | Speedup"
    IO.println "----------+--------+----------------------------+----------------------------+--------"
    let r1 ← runOneBench sink "http"  c.http  parseHttp  ParsecBaseline.runHttp
    let r2 ← runOneBench sink "prom"  c.prom  parseProm  ParsecBaseline.runProm
    let r3 ← runOneBench sink "json"  c.json  parseJson  ParsecBaseline.runJson
    let r4 ← runOneBench sink "csv"   c.csv   parseCsv   ParsecBaseline.runCsv
    let r5 ← runOneBench sink "toml"  c.toml  parseToml  ParsecBaseline.runToml
    let r6 ← runOneBench sink "pgn"   c.pgn   parsePgn   ParsecBaseline.runPgn
    let r7 ← runOneBench sink "ppm"   c.ppm   parsePpm   ParsecBaseline.runPpm
    let r8 ← runOneBench sink "sexp"  c.sexp  parseSexp  ParsecBaseline.runSexp
    let r9 ← runOneBench sink "dyck"  c.dyck  parseDyck  ParsecBaseline.runDyck
    let r10 ← runOneBench sink "arith" c.arith parseArith ParsecBaseline.runArith
    let r11 ← runOneBench sink "biscuit" c.biscuit parseBiscuit ParsecBaseline.runBiscuit
    let prod := r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 * r9 * r10 * r11
    let geomean := Float.pow prod (1.0 / 11.0)
    let check ← sink.get
    IO.println "----------+--------+----------------------------+----------------------------+--------"
    IO.println s!"Geometric mean speedup (lasp-fused vs Std.Internal.Parsec.ByteArray): {formatFixed2 geomean}x (runs={check})"
