import Lasp
import LaspBenchLib

/-!
# LaspBench Main

High-precision local benchmark harness for `lasp` comparing:
- `lasp-fused` (staged metaprogramming compiled parsers)
- `Std.Internal.Parsec.ByteArray` (Lean 4 standard library parser combinators)

Supports:
- `--verify`: verify 100% agreement on all 10 full corpora
- `--stats`: print DGNF / Fusion / DFA compile-time stats for all 10 grammars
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
  showOne "http"  httpLexer  httpGrammar
  showOne "toml"  tomlLexer  tomlGrammar
  showOne "prom"  promLexer  promGrammar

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
          match DGNFNorm.normalize cg with
          | .error _ => fun _ => false
          | .ok dgnf =>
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

def main (args : List String) : IO Unit := do
  match args with
  | ["--stats"] => printStats
  | ["--handwritten"] => runHandwritten
  | ["--unstaged"] => runUnstaged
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
    let prod := r1 * r2 * r3 * r4 * r5 * r6 * r7 * r8 * r9 * r10
    let geomean := Float.pow prod 0.1
    let check ← sink.get
    IO.println "----------+--------+----------------------------+----------------------------+--------"
    IO.println s!"Geometric mean speedup (lasp-fused vs Std.Internal.Parsec.ByteArray): {formatFixed2 geomean}x (runs={check})"
