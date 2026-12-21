import LaspBenchLib.Grammars

/-!
# LaspBenchLib.DataGen

Deterministic corpus generators matching `hasp`'s `CsvGen` and `RealWorldGen`
byte-for-byte, plus corpus file loaders for the 6 `flap` benchmark datasets.
-/

namespace LaspBench

/-- Deterministically generate an RFC 4180 CSV document with `nRows` rows and `nCols` columns. -/
def genCsv (nRows nCols : Nat) : ByteArray := Id.run do
  let mut parts : Array String := #[]
  for r in [0 : nRows] do
    let mut row := ""
    for c in [0 : nCols] do
      if c > 0 then row := row ++ ","
      let cell :=
        match (r + c) % 4 with
        | 0 => toString (r * 31 + c * 17 + 100)
        | 1 => s!"alpha_beta_{r % 97}"
        | 2 => s!"\"hello, \"\"world\"\" {c}\""
        | _ => "\"quoted \"\"esc\"\" val\""
      row := row ++ cell
    row := row ++ "\r\n"
    parts := parts.push row
  return (String.join parts.toList).toUTF8

/-- Deterministically generate `nReqs` pipelined HTTP/1.1 requests. -/
def genHttp (nReqs : Nat) : ByteArray := Id.run do
  let methods := #["GET", "POST", "PUT", "DELETE", "PATCH", "HEAD", "OPTIONS"]
  let paths := #[
    "/api/v1/users?limit=50&offset=",
    "/v2/orders/checkout?session=abc123&id=",
    "/static/assets/bundle.min.js?v=",
    "/healthz?check=",
    "/graphql?op=GetProfile&req="
  ]
  let mut parts : Array String := #[]
  for i in [0 : nReqs] do
    let m := methods[i % methods.size]!
    let p := paths[i % paths.size]!
    let ver := if i % 10 == 0 then "HTTP/1.0" else "HTTP/1.1"
    let auth :=
      if i % 2 == 0 then
        "Authorization: Bearer eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.payload\r\nContent-Type: application/json; charset=utf-8\r\n"
      else ""
    let req :=
      s!"{m} {p}{i} {ver}\r\n" ++
      s!"Host: api-edge-{i % 16}.example.com:8443\r\n" ++
      "User-Agent: Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/131.0.0.0\r\n" ++
      "Accept: application/json, text/plain;q=0.9, */*;q=0.8\r\n" ++
      "Accept-Encoding: gzip, deflate, br, zstd\r\n" ++
      "Connection: keep-alive\r\n" ++
      s!"X-Request-Id: req-{i * 7919 + 42}-trace-us-west-2\r\n" ++
      auth ++
      "Cache-Control: no-cache, no-store, must-revalidate\r\n\r\n"
    parts := parts.push req
  return (String.join parts.toList).toUTF8

/-- Deterministically generate a realistic TOML configuration file with `nSections` sections. -/
def genToml (nSections : Nat) : ByteArray := Id.run do
  let mut parts : Array String := #[]
  for i in [0 : nSections] do
    let retries := if i % 3 == 0 then "-1" else toString (i % 7)
    let enabled := if i % 2 == 0 then "true" else "false"
    let trueFlag := if i % 3 == 0 then "false" else "true"
    let sec :=
      s!"# Auto-generated service configuration block {i}\n" ++
      s!"[service.node_{i}.runtime]\n" ++
      s!"name = \"worker-cluster-{i}\\nprod\"\n" ++
      s!"port = {8000 + (i % 1000)}\n" ++
      s!"retries = {retries}\n" ++
      s!"enabled = {enabled}\n" ++
      s!"true_flag = {trueFlag}\n" ++
      s!"endpoints = [\"https://s1.internal\", \"https://s2.internal\", [10, 20, {i % 97}]]\n" ++
      "weights = [1, 2, 4, 8, 16]\n\n"
    parts := parts.push sec
  return (String.join parts.toList).toUTF8

/-- Deterministically generate a Prometheus exposition payload with `nMetrics` metric families. -/
def genProm (nMetrics : Nat) : ByteArray := Id.run do
  let methods := #["GET", "POST", "PUT", "DELETE", "PATCH"]
  let statuses := #["200", "201", "204", "404", "500"]
  let mut parts : Array String := #[]
  for i in [0 : nMetrics] do
    let mut fam :=
      s!"# HELP http_server_requests_total_{i} Total number of handled HTTP requests.\n" ++
      s!"# TYPE http_server_requests_total_{i} counter\n"
    for j in [0 : 5] do
      let m := methods[j]!
      let st := statuses[j]!
      fam := fam ++
        s!"http_server_requests_total_{i}\{method=\"{m}\",status=\"{st}\",handler=\"/api/v1/resource/{(i + j) % 32}\",region=\"us-west-2\"} {i * 100 + j * 17}.5 {1700000000 + i * 10 + j}\n"
    fam := fam ++ s!"process_cpu_seconds_total {i * 3 + 1}.25\n"
    parts := parts.push fam
  return (String.join parts.toList).toUTF8

/-- Deterministically generate a realistic Eclipse Biscuit v3.3 Datalog policy corpus
    with `nBlocks` policy sections (line/block comments, `/` division, RFC 3339 dates,
    `hex:` bytes, collections, 8-level expressions, facts, rules, checks, policies). -/
def genBiscuit (nBlocks : Nat) : ByteArray := Id.run do
  let mut parts : Array String := Array.mkEmpty (nBlocks + 1)
  parts := parts.push "trusting authority, ed25519/0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef;\n"
  for i in [0 : nBlocks] do
    let block :=
      s!"// Biscuit policy section {i}\n" ++
      s!"/* multi-line * comment for block {i} / ratio check */\n" ++
      s!"user(\"alice_{i}\", {i * 17 + 3}, 2025-06-15T12:30:00Z, hex:deadbeef0102, true, null);\n" ++
      s!"resource(\"file_{i}\", \"/api/v1/org_{i % 10}/doc_{i}.txt\", [1, 2, {i % 97}], \{10, 20, 30}, \{\"env\": \"prod\", \"tier\": {i % 5}});\n" ++
      s!"right($u, $res, \"read\") <- user($u, $id, $ts, $raw, $ok, $n), resource($res, $path, $arr, $set, $cfg), $id > 0 && $id / 2 + 1 <= 100000 || !($ok == false), $path.starts_with(\"/api/v1/\"), ($id * 3 - 1) / 2 >= 0, $ts < 2030-01-01T00:00:00Z trusting authority, previous;\n" ++
      s!"check if user($u, $id, $ts, $raw, $ok, $n), $id !== -1, ($id & 255 | 1 ^ 3) >= 0 or resource($res, $path, $arr, $set, $cfg), $path.length() > 4;\n" ++
      s!"check all right($u, $res, \"read\"), $u === \"alice_{i}\";\n" ++
      s!"reject if user($u, $id, $ts, $raw, $ok, $n), $id === 999999;\n" ++
      s!"allow if right($u, $res, \"read\"), $res.starts_with(\"file_\");\n" ++
      s!"deny if user($u, $id, $ts, $raw, $ok, $n), $id < 0;\n"
    parts := parts.push block
  return (String.join parts.toList).toUTF8

/-- Strip trailing non-parenthesis bytes from `dyck.30000` (matching `hasp`). -/
def stripDyck (bs : ByteArray) : ByteArray := Id.run do
  let mut endIdx := 0
  while endIdx < bs.size do
    let b := bs[endIdx]!
    if b == 40 || b == 41 then endIdx := endIdx + 1 else break
  return bs.extract 0 endIdx

structure BenchCorpora where
  dyck    : ByteArray
  sexp    : ByteArray
  json    : ByteArray
  ppm     : ByteArray
  csv     : ByteArray
  arith   : ByteArray
  pgn     : ByteArray
  http    : ByteArray
  toml    : ByteArray
  prom    : ByteArray
  biscuit : ByteArray

def loadCorpora (dataDir : System.FilePath := "bench/data") : IO BenchCorpora := do
  let dyckRaw ← IO.FS.readBinFile (dataDir / "dyck.30000")
  let sexp    ← IO.FS.readBinFile (dataDir / "sexp.262144")
  let json    ← IO.FS.readBinFile (dataDir / "collect_80.json")
  let ppm     ← IO.FS.readBinFile (dataDir / "popl2019_twitter_avatar_160x160.ppm")
  let arith   ← IO.FS.readBinFile (dataDir / "intexp.262144")
  let pgn     ← IO.FS.readBinFile (dataDir / "1610-1899_250k.pgn")
  return {
    dyck    := stripDyck dyckRaw
    sexp    := sexp
    json    := json
    ppm     := ppm
    csv     := genCsv 4000 10
    arith   := arith
    pgn     := pgn
    http    := genHttp 1000
    toml    := genToml 1000
    prom    := genProm 500
    biscuit := genBiscuit 200
  }

end LaspBench
