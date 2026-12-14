import Lasp.Runtime

/-!
# LaspBenchLib.HandwrittenBaseline

Idiomatic, fast hand-written imperative Lean 4 parsers (zero-copy `USize` +
proof-carrying `ByteArray.uget` + tight loops) for 4 representative benchmarks
(`http`, `ppm`, `json`, `dyck`) to compare `lasp`'s compiled declarative grammars
against hand-tuned Lean 4 code.
-/

namespace LaspBench.HandwrittenBaseline

open Lasp.Runtime

/-- Hand-written imperative Dyck parser (balanced parens pair count). -/
def runDyck (bs : ByteArray) : Except String Int := Id.run do
  let len := bs.usize
  let mut pos : USize := 0
  let mut depth : Int := 0
  let mut pairs : Int := 0
  while h : pos < len do
    let b := getByte bs len rfl pos h
    if b == 40 then
      depth := depth + 1
      pairs := pairs + 1
    else if b == 41 then
      if depth <= 0 then return .error "unmatched ')'"
      depth := depth - 1
    else
      return .error "unexpected byte"
    pos := pos + 1
  if depth != 0 then return .error "unclosed '('"
  return .ok pairs

/-- Hand-written imperative PPM P3 validator. -/
def runPpm (bs : ByteArray) : Except String Bool := Id.run do
  let len := bs.usize
  let skipWs (p0 : USize) : USize := Id.run do
    let mut p := p0
    while h : p < len do
      let b := getByte bs len rfl p h
      if b == 32 || b == 9 || b == 10 || b == 13 then
        p := p + 1
      else if b == 35 then
        p := p + 1
        while hc : p < len do
          let bc := getByte bs len rfl p hc
          if bc == 10 || bc == 13 then break
          p := p + 1
      else break
    return p
  let readInt (p0 : USize) : Option (USize × Int) := Id.run do
    let mut p := skipWs p0
    if h : p < len then
      let b0 := getByte bs len rfl p h
      if b0 < 48 || b0 > 57 then return none
      let mut acc : UInt64 := (b0 - 48).toUInt64
      p := p + 1
      while hd : p < len do
        let bd := getByte bs len rfl p hd
        if bd < 48 || bd > 57 then break
        acc := acc * 10 + (bd - 48).toUInt64
        p := p + 1
      return some (p, Int.ofNat acc.toNat)
    else return none
  let mut pos := skipWs 0
  -- Expect "P3"
  if h0 : pos < len then
    if getByte bs len rfl pos h0 != 80 then return .error "expected P"
    pos := pos + 1
  else return .error "truncated header"
  if h1 : pos < len then
    if getByte bs len rfl pos h1 != 51 then return .error "expected 3"
    pos := pos + 1
  else return .error "truncated header"
  let some (p1, w) := readInt pos | return .error "expected width"
  let some (p2, hVal) := readInt p1 | return .error "expected height"
  let some (p3, maxv) := readInt p2 | return .error "expected maxval"
  pos := p3
  let mut cnt : Int := 0
  let mut maxSeen : Int := 0
  while true do
    let pNext := skipWs pos
    if pNext >= len then
      pos := pNext
      break
    let some (pr, r) := readInt pNext | return .error "expected R"
    let some (pg, g) := readInt pr | return .error "expected G"
    let some (pb, b) := readInt pg | return .error "expected B"
    cnt := cnt + 1
    let m1 := if r > g then r else g
    let m2 := if m1 > b then m1 else b
    if m2 > maxSeen then maxSeen := m2
    pos := pb
  return .ok (cnt == w * hVal && maxSeen <= maxv)

/-- Hand-written imperative HTTP/1.1 request stream parser (counts headers). -/
def runHttp (bs : ByteArray) : Except String Int := Id.run do
  let len := bs.usize
  let mut pos : USize := 0
  let mut totalHeaders : Int := 0
  while pos < len do
    -- Method: [A-Z]+
    let mStart := pos
    while h : pos < len do
      let b := getByte bs len rfl pos h
      if b >= 65 && b <= 90 then pos := pos + 1 else break
    if pos == mStart then return .error "expected method"
    -- Space
    if h : pos < len then
      if getByte bs len rfl pos h != 32 then return .error "expected SP"
      pos := pos + 1
    else return .error "eof"
    -- Target: [^ \r\n]+
    let tStart := pos
    while h : pos < len do
      let b := getByte bs len rfl pos h
      if b != 32 && b != 13 && b != 10 then pos := pos + 1 else break
    if pos == tStart then return .error "expected target"
    -- Space + "HTTP/1." + [01] + "\r\n"
    if pos + 10 > len then return .error "short version"
    pos := pos + 1 -- ' '
    -- check HTTP/1.
    let mut okVer := true
    let ver : Array UInt8 := #[72, 84, 84, 80, 47, 49, 46]
    for i in [0 : 7] do
      let pi := pos + i.toUSize
      if h : pi < len then
        if getByte bs len rfl pi h != ver[i]! then okVer := false
      else okVer := false
    if !okVer then return .error "bad version"
    pos := pos + 7
    if h : pos < len then
      let bv := getByte bs len rfl pos h
      if bv != 48 && bv != 49 then return .error "bad minor"
      pos := pos + 1
    else return .error "eof"
    if h : pos < len then
      if getByte bs len rfl pos h != 13 then return .error "expected CR"
      pos := pos + 1
    else return .error "eof"
    if h : pos < len then
      if getByte bs len rfl pos h != 10 then return .error "expected LF"
      pos := pos + 1
    else return .error "eof"
    -- Headers until blank line "\r\n"
    while h : pos < len do
      let b := getByte bs len rfl pos h
      if b == 13 then
        pos := pos + 1
        if h2 : pos < len then
          if getByte bs len rfl pos h2 != 10 then return .error "expected LF"
          pos := pos + 1
          break
        else return .error "eof"
      -- Header name: [A-Za-z0-9_-]+
      let nStart := pos
      while hn : pos < len do
        let bn := getByte bs len rfl pos hn
        if (bn >= 65 && bn <= 90) || (bn >= 97 && bn <= 122) ||
           (bn >= 48 && bn <= 57) || bn == 45 || bn == 95 then
          pos := pos + 1
        else break
      if pos == nStart then return .error "expected header name"
      -- ':'
      if hc : pos < len then
        if getByte bs len rfl pos hc != 58 then return .error "expected :"
        pos := pos + 1
      else return .error "eof"
      -- [ \t]*
      while hw : pos < len do
        let bw := getByte bs len rfl pos hw
        if bw == 32 || bw == 9 then pos := pos + 1 else break
      -- Header value: [^\r\n]*
      while hv : pos < len do
        let bv := getByte bs len rfl pos hv
        if bv == 13 || bv == 10 then break
        pos := pos + 1
      -- "\r\n"
      if h1 : pos < len then
        if getByte bs len rfl pos h1 != 13 then return .error "expected CR"
        pos := pos + 1
      else return .error "eof"
      if h2 : pos < len then
        if getByte bs len rfl pos h2 != 10 then return .error "expected LF"
        pos := pos + 1
      else return .error "eof"
      totalHeaders := totalHeaders + 1
  return .ok totalHeaders

/-- Hand-written imperative JSON stream parser (counts JSON objects). -/
partial def runJson (bs : ByteArray) : Except String Int :=
  let len := bs.usize
  let skipWs (p0 : USize) : USize := Id.run do
    let mut p := p0
    while h : p < len do
      let b := getByte bs len rfl p h
      if b == 32 || b == 9 || b == 10 || b == 13 then p := p + 1 else break
    return p
  let skipStr (p0 : USize) : Option USize := Id.run do
    let mut p := p0 + 1
    while h : p < len do
      let b := getByte bs len rfl p h
      if b == 34 then return some (p + 1)
      else if b == 92 then
        p := p + 1
        if h2 : p < len then
          let e := getByte bs len rfl p h2
          if e == 117 then p := p + 5 else p := p + 1
        else return none
      else p := p + 1
    return none
  let skipNum (p0 : USize) : Option USize := Id.run do
    let mut p := p0
    if h : p < len then
      if getByte bs len rfl p h == 45 then p := p + 1
    if h : p < len then
      let b := getByte bs len rfl p h
      if b == 48 then p := p + 1
      else if b >= 49 && b <= 57 then
        p := p + 1
        while hd : p < len do
          let bd := getByte bs len rfl p hd
          if bd >= 48 && bd <= 57 then p := p + 1 else break
      else return none
    else return none
    if h : p < len then
      if getByte bs len rfl p h == 46 then
        p := p + 1
        while hd : p < len do
          let bd := getByte bs len rfl p hd
          if bd >= 48 && bd <= 57 then p := p + 1 else break
    if h : p < len then
      let b := getByte bs len rfl p h
      if b == 101 || b == 69 then
        p := p + 1
        if hs : p < len then
          let bsgn := getByte bs len rfl p hs
          if bsgn == 43 || bsgn == 45 then p := p + 1
        while hd : p < len do
          let bd := getByte bs len rfl p hd
          if bd >= 48 && bd <= 57 then p := p + 1 else break
    return some p
  let rec parseVal (p0 : USize) : Option (USize × Int) :=
    let p := skipWs p0
    if h : p < len then
      let b := getByte bs len rfl p h
      if b == 123 then -- '{'
        let p1 := skipWs (p + 1)
        if h1 : p1 < len then
          if getByte bs len rfl p1 h1 == 125 then some (p1 + 1, 1)
          else
            Id.run do
              let mut cur := p1
              let mut cnt : Int := 1
              while true do
                cur := skipWs cur
                if hk : cur < len then
                  if getByte bs len rfl cur hk != 34 then return none
                else return none
                let some pAfterKey := skipStr cur | return none
                let pCol := skipWs pAfterKey
                if hc : pCol < len then
                  if getByte bs len rfl pCol hc != 58 then return none
                else return none
                let some (pVal, vCnt) := parseVal (pCol + 1) | return none
                cnt := cnt + vCnt
                let pSep := skipWs pVal
                if hs : pSep < len then
                  let bs' := getByte bs len rfl pSep hs
                  if bs' == 44 then cur := pSep + 1
                  else if bs' == 125 then return some (pSep + 1, cnt)
                  else return none
                else return none
              return none
        else none
      else if b == 91 then -- '['
        let p1 := skipWs (p + 1)
        if h1 : p1 < len then
          if getByte bs len rfl p1 h1 == 93 then some (p1 + 1, 0)
          else
            Id.run do
              let mut cur := p1
              let mut cnt : Int := 0
              while true do
                let some (pVal, vCnt) := parseVal cur | return none
                cnt := cnt + vCnt
                let pSep := skipWs pVal
                if hs : pSep < len then
                  let bs' := getByte bs len rfl pSep hs
                  if bs' == 44 then cur := pSep + 1
                  else if bs' == 93 then return some (pSep + 1, cnt)
                  else return none
                else return none
              return none
        else none
      else if b == 34 then (skipStr p).map (·, 0)
      else if b == 116 then some (p + 4, 0) -- true
      else if b == 102 then some (p + 5, 0) -- false
      else if b == 110 then some (p + 4, 0) -- null
      else (skipNum p).map (·, 0)
    else none
  Id.run do
    let mut pos := skipWs 0
    let mut total : Int := 0
    while pos < len do
      let some (pNext, cnt) := parseVal pos | return .error "json error"
      total := total + cnt
      pos := skipWs pNext
    return .ok total

end LaspBench.HandwrittenBaseline
