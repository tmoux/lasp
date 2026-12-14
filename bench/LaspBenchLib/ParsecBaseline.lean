import Std.Internal.Parsec.ByteArray
import LaspBenchLib.Grammars

/-!
# LaspBenchLib.ParsecBaseline

All 10 benchmark grammars implemented using Lean 4's standard library parser
combinator library `Std.Internal.Parsec.ByteArray` for apples-to-apples
throughput comparison against `lasp-fused`.
-/

namespace LaspBench.ParsecBaseline

open Std.Internal.Parsec
open Std.Internal.Parsec.ByteArray

private def isWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

private def isDigit (b : UInt8) : Bool :=
  48 <= b && b <= 57

private def isAlpha (b : UInt8) : Bool :=
  (65 <= b && b <= 90) || (97 <= b && b <= 122)

private def isLower (b : UInt8) : Bool :=
  97 <= b && b <= 122

private def isAlphaNum (b : UInt8) : Bool :=
  isAlpha b || isDigit b

private def isHex (b : UInt8) : Bool :=
  isDigit b || (65 <= b && b <= 70) || (97 <= b && b <= 102)

private partial def skipWhileP (p : UInt8 → Bool) : Parser Unit := do
  match ← peek? with
  | some b =>
    if p b then
      skip
      skipWhileP p
    else pure ()
  | none => pure ()

private partial def skipWs : Parser Unit :=
  skipWhileP isWs

private partial def skipWsAndHash : Parser Unit := do
  skipWs
  match ← peek? with
  | some 35 => -- '#'
    skip
    skipWhileP (fun b => b != 10 && b != 13)
    skipWsAndHash
  | _ => pure ()

private partial def parseUIntLoop (acc : Int) : Parser Int := do
  match ← peek? with
  | some b =>
    if isDigit b then
      skip
      parseUIntLoop (acc * 10 + Int.ofNat (b.toNat - 48))
    else pure acc
  | none => pure acc

private def parseUInt : Parser Int := do
  let b ← satisfy isDigit
  parseUIntLoop (Int.ofNat (b.toNat - 48))

private def expectByte (c : UInt8) : Parser Unit := do
  let _ ← pbyte c
  pure ()

private def expectStr (s : String) : Parser Unit := do
  let _ ← pstring s
  pure ()

-- 1. Dyck
partial def dyckP : Parser Int := do
  match ← peek? with
  | some 40 => -- '('
    skip
    let a ← dyckP
    expectByte 41
    let b ← dyckP
    pure (a + b + 1)
  | _ => pure 0

def runDyck (bs : ByteArray) : Except String Int :=
  (dyckP <* eof).run bs

-- 2. Sexp
mutual
partial def sexpLoop (acc : Int) : Parser Int := do
  skipWs
  match ← peek? with
  | some 41 => pure acc
  | _ =>
    let v ← sexpP
    sexpLoop (acc + v)

partial def sexpP : Parser Int := do
  skipWs
  match ← peek? with
  | some 40 =>
    skip
    let n ← sexpLoop 0
    skipWs
    expectByte 41
    pure n
  | some b =>
    if isAlpha b then
      skip
      skipWhileP isAlphaNum
      pure 1
    else fail "expected '(' or atom"
  | none => fail "unexpected eof"
end

def runSexp (bs : ByteArray) : Except String Int :=
  (sexpP <* skipWs <* eof).run bs

-- 3. JSON
private partial def skipJsonStrBody : Parser Unit := do
  let b ← any
  if b == 34 then pure ()
  else if b == 92 then
    let e ← any
    if e == 117 then -- 'u'
      let _ ← satisfy isHex; let _ ← satisfy isHex; let _ ← satisfy isHex; let _ ← satisfy isHex
      skipJsonStrBody
    else
      skipJsonStrBody
  else skipJsonStrBody

private def skipJsonStr : Parser Unit := do
  expectByte 34
  skipJsonStrBody

private def skipJsonNum : Parser Unit := do
  if (← peek?) == some 45 then skip
  let b ← any
  if b == 48 then pure ()
  else if 49 <= b && b <= 57 then skipWhileP isDigit
  else fail "invalid json number"
  if (← peek?) == some 46 then
    skip
    let _ ← satisfy isDigit
    skipWhileP isDigit
  match ← peek? with
  | some 101 | some 69 =>
    skip
    match ← peek? with
    | some 43 | some 45 => skip
    | _ => pure ()
    let _ ← satisfy isDigit
    skipWhileP isDigit
  | _ => pure ()

mutual
partial def jsonObjLoop (acc : Int) : Parser Int := do
  skipWs
  match ← peek? with
  | some 44 => -- ','
    skip
    skipWs
    skipJsonStr
    skipWs
    expectByte 58
    let v ← jsonValP
    jsonObjLoop (acc + v)
  | _ => pure acc

partial def jsonArrLoop (acc : Int) : Parser Int := do
  skipWs
  match ← peek? with
  | some 44 =>
    skip
    let v ← jsonValP
    jsonArrLoop (acc + v)
  | _ => pure acc

partial def jsonValP : Parser Int := do
  skipWs
  match ← peek? with
  | some 123 => -- '{'
    skip
    skipWs
    match ← peek? with
    | some 125 => skip; pure 1
    | _ =>
      skipJsonStr
      skipWs
      expectByte 58
      let v ← jsonValP
      let rest ← jsonObjLoop v
      skipWs
      expectByte 125
      pure (rest + 1)
  | some 91 => -- '['
    skip
    skipWs
    match ← peek? with
    | some 93 => skip; pure 0
    | _ =>
      let v ← jsonValP
      let rest ← jsonArrLoop v
      skipWs
      expectByte 93
      pure rest
  | some 34 => skipJsonStr; pure 0
  | some 116 => expectStr "true"; pure 0
  | some 102 => expectStr "false"; pure 0
  | some 110 => expectStr "null"; pure 0
  | some _ => skipJsonNum; pure 0
  | none => fail "unexpected eof"
end

private partial def jsonManyLoop (acc : Int) : Parser Int := do
  skipWs
  match ← peek? with
  | none => pure acc
  | some _ =>
    let v ← jsonValP
    jsonManyLoop (acc + v)

def runJson (bs : ByteArray) : Except String Int :=
  (jsonManyLoop 0 <* eof).run bs

-- 4. PPM
private partial def ppmLoop (cnt maxSeen : Int) : Parser (Int × Int) := do
  skipWsAndHash
  match ← peek? with
  | some b =>
    if isDigit b then
      let v ← parseUInt
      let m := if v > maxSeen then v else maxSeen
      ppmLoop (cnt + 1) m
    else pure (cnt, maxSeen)
  | none => pure (cnt, maxSeen)

def runPpm (bs : ByteArray) : Except String Bool :=
  (do
    skipWsAndHash
    expectStr "P3"
    skipWsAndHash; let w ← parseUInt
    skipWsAndHash; let h ← parseUInt
    skipWsAndHash; let maxv ← parseUInt
    let (cnt, maxSeen) ← ppmLoop 0 0
    skipWsAndHash; eof
    pure (cnt == w * h * 3 && maxSeen <= maxv)).run bs

-- 5. CSV
private partial def skipCsvQuotedBody : Parser Unit := do
  let b ← any
  if b == 34 then
    if (← peek?) == some 34 then
      skip
      skipCsvQuotedBody
    else pure ()
  else skipCsvQuotedBody

private def skipCsvField : Parser Unit := do
  match ← peek? with
  | some 34 => skip; skipCsvQuotedBody
  | some b =>
    if b != 44 && b != 13 && b != 10 then
      skip
      skipWhileP (fun x => x != 44 && x != 34 && x != 13 && x != 10)
    else fail "expected field"
  | none => fail "eof"

private partial def csvRowCols (cols : Int) : Parser Int := do
  match ← peek? with
  | some 44 => skip; skipCsvField; csvRowCols (cols + 1)
  | _ => expectStr "\r\n"; pure cols

private partial def csvLoop (rows cols : Int) (ok : Bool) : Parser Int := do
  match ← peek? with
  | none => pure (if ok then rows else -1)
  | some _ =>
    skipCsvField
    let c ← csvRowCols 1
    if rows == 0 then csvLoop 1 c true
    else csvLoop (rows + 1) cols (ok && c == cols)

def runCsv (bs : ByteArray) : Except String Int :=
  (csvLoop 0 0 true <* eof).run bs

-- 6. Arith
private partial def readIdentBytes (acc : ByteArray) : Parser ByteArray := do
  match ← peek? with
  | some b =>
    if isAlphaNum b then skip; readIdentBytes (acc.push b)
    else pure acc
  | none => pure acc

private def isIdentChar (b : UInt8) : Bool := isAlphaNum b

mutual
partial def arithAtom : Parser (ArithEnv → Int) := do
  skipWs
  match ← peek? with
  | some 40 =>
    skip
    let e ← arithExprP
    skipWs; expectByte 41
    pure e
  | some b =>
    if isDigit b then
      let n ← parseUInt
      pure (fun _ => n)
    else if isLower b then
      skip
      let name ← readIdentBytes (ByteArray.mk #[b])
      pure (fun env => lookupVar name env)
    else fail "expected atom"
  | none => fail "eof"

partial def arithMulLoop (lhs : ArithEnv → Int) : Parser (ArithEnv → Int) := do
  skipWs
  match ← peek? with
  | some 42 =>
    skip
    let rhs ← arithAtom
    arithMulLoop (fun env => lhs env * rhs env)
  | _ => pure lhs

partial def arithAddLoop (lhs : ArithEnv → Int) : Parser (ArithEnv → Int) := do
  skipWs
  match ← peek? with
  | some 43 =>
    skip
    let rhs ← arithAtom >>= arithMulLoop
    arithAddLoop (fun env => lhs env + rhs env)
  | some 45 =>
    skip
    let rhs ← arithAtom >>= arithMulLoop
    arithAddLoop (fun env => lhs env - rhs env)
  | _ => pure lhs

partial def arithCmpLoop (lhs : ArithEnv → Int) : Parser (ArithEnv → Int) := do
  skipWs
  match ← peek? with
  | some 61 =>
    skip
    let rhs ← arithAtom >>= arithMulLoop >>= arithAddLoop
    arithCmpLoop (fun env => if lhs env == rhs env then 1 else 0)
  | _ => pure lhs

partial def arithExprP : Parser (ArithEnv → Int) := do
  skipWs
  -- Check keyword `if` or `let` without consuming identifier prefixes
  let kw? : Option String ← attempt (do
    let b ← satisfy isLower
    let name ← readIdentBytes (ByteArray.mk #[b])
    let s := String.fromUTF8! name
    if s == "if" || s == "let" then pure (some s) else fail "not kw") <|> pure none
  match kw? with
  | some "if" =>
    let c ← arithExprP
    skipWs; expectStr "then"
    let t ← arithExprP
    skipWs; expectStr "else"
    let e ← arithExprP
    pure (fun env => if c env != 0 then t env else e env)
  | some "let" =>
    skipWs
    let b ← satisfy isLower
    let v ← readIdentBytes (ByteArray.mk #[b])
    skipWs; expectByte 61
    let rhs ← arithExprP
    skipWs; expectStr "in"
    let body ← arithExprP
    pure (fun env => let val := rhs env; body ((v, val) :: env))
  | _ =>
    let a ← arithAtom
    let m ← arithMulLoop a
    let ad ← arithAddLoop m
    arithCmpLoop ad
end

def runArith (bs : ByteArray) : Except String Int :=
  (do let f ← arithExprP; skipWs; eof; pure (f [])).run bs

-- 7. PGN
private def isPgnSymChar (b : UInt8) : Bool :=
  isAlphaNum b || b == 45 || b == 43 || b == 35 || b == 61 || b == 33 || b == 63

private partial def skipPgnStrBody : Parser Unit := do
  let b ← any
  if b == 34 then pure ()
  else if b == 92 then let _ ← any; skipPgnStrBody
  else skipPgnStrBody

private partial def skipPgnTags : Parser Unit := do
  skipWs
  match ← peek? with
  | some 91 => -- '['
    skip; skipWs
    let _ ← satisfy isAlpha; skipWhileP isPgnSymChar
    skipWs; expectByte 34; skipPgnStrBody
    skipWs; expectByte 93
    skipPgnTags
  | _ => pure ()

private partial def parsePgnMoves : Parser PgnTally := do
  skipWs
  match ← peek? with
  | some 42 => skip; pure (PgnTally.mk 0 0 0 1)
  | some b =>
    if isDigit b then
      -- Could be 1-0, 0-1, 1/2-1/2, or move number `<digits>.`
      let res? : Option PgnTally ←
        attempt (expectStr "1-0" *> pure (some (PgnTally.mk 1 0 0 0)))
        <|> attempt (expectStr "0-1" *> pure (some (PgnTally.mk 0 1 0 0)))
        <|> attempt (expectStr "1/2-1/2" *> pure (some (PgnTally.mk 0 0 1 0)))
        <|> pure none
      match res? with
      | some t => pure t
      | none =>
        skipWhileP isDigit; expectByte 46
        skipWs; let _ ← satisfy isAlpha; skipWhileP isPgnSymChar
        skipWs
        match ← peek? with
        | some b2 =>
          if isAlpha b2 then skip; skipWhileP isPgnSymChar else pure ()
        | none => pure ()
        parsePgnMoves
    else fail "expected move or result"
  | none => fail "eof"

private partial def pgnLoop (acc : PgnTally) : Parser PgnTally := do
  skipWs
  match ← peek? with
  | none => pure acc
  | some _ =>
    skipPgnTags
    let res ← parsePgnMoves
    pgnLoop (addPgn (acc, res))

def runPgn (bs : ByteArray) : Except String PgnTally :=
  (pgnLoop (PgnTally.mk 0 0 0 0) <* eof).run bs

-- 8. HTTP/1.1
private partial def httpHeadersLoop (acc : Int) : Parser Int := do
  match ← peek? with
  | some 13 => expectStr "\r\n"; pure acc
  | some b =>
    if isAlpha b then
      skip; skipWhileP (fun x => isAlphaNum x || x == 45); expectByte 58
      let _ ← satisfy (fun x => x == 32 || x == 9)
      skipWhileP (fun x => x == 32 || x == 9)
      skipWhileP (fun x => x != 13 && x != 10)
      expectStr "\r\n"
      httpHeadersLoop (acc + 1)
    else fail "expected header"
  | none => fail "eof"

private partial def httpLoop (acc : Int) : Parser Int := do
  match ← peek? with
  | none => pure acc
  | some _ =>
    skipWhileP isAlpha; expectByte 32
    expectByte 47; skipWhileP (fun x => x != 32 && x != 13 && x != 10); expectByte 32
    expectStr "HTTP/1."; let _ ← satisfy (fun x => x == 48 || x == 49); expectStr "\r\n"
    let n ← httpHeadersLoop 0
    httpLoop (acc + n)

def runHttp (bs : ByteArray) : Except String Int :=
  (httpLoop 0 <* eof).run bs

-- 9. TOML
private def isTomlIdentStart (b : UInt8) : Bool := isAlpha b || b == 95
private def isTomlIdent (b : UInt8) : Bool := isAlphaNum b || b == 95 || b == 45

private partial def skipTomlStrBody : Parser Unit := do
  let b ← any
  if b == 34 then pure ()
  else if b == 92 then let _ ← any; skipTomlStrBody
  else skipTomlStrBody

mutual
partial def tomlArrLoop : Parser Unit := do
  skipWsAndHash
  match ← peek? with
  | some 44 => skip; tomlValP; tomlArrLoop
  | _ => pure ()

partial def tomlValP : Parser Unit := do
  skipWsAndHash
  match ← peek? with
  | some 34 => skip; skipTomlStrBody
  | some 91 =>
    skip; skipWsAndHash
    match ← peek? with
    | some 93 => skip
    | _ => tomlValP; tomlArrLoop; skipWsAndHash; expectByte 93
  | some 116 => expectStr "true"
  | some 102 => expectStr "false"
  | some 45 => skip; let _ ← satisfy isDigit; skipWhileP isDigit
  | some b =>
    if isDigit b then skip; skipWhileP isDigit
    else fail "expected toml value"
  | none => fail "eof"
end

private partial def skipTomlSectionPath : Parser Unit := do
  skipWsAndHash
  match ← peek? with
  | some 46 =>
    skip; skipWsAndHash
    let _ ← satisfy isTomlIdentStart; skipWhileP isTomlIdent
    skipTomlSectionPath
  | _ => pure ()

private partial def tomlLoop (acc : Int) : Parser Int := do
  skipWsAndHash
  match ← peek? with
  | none => pure acc
  | some 91 =>
    skip; skipWsAndHash
    let _ ← satisfy isTomlIdentStart; skipWhileP isTomlIdent
    skipTomlSectionPath
    skipWsAndHash; expectByte 93
    tomlLoop acc
  | some _ =>
    let _ ← satisfy isTomlIdentStart; skipWhileP isTomlIdent
    skipWsAndHash; expectByte 61
    tomlValP
    tomlLoop (acc + 1)

def runToml (bs : ByteArray) : Except String Int :=
  (tomlLoop 0 <* eof).run bs

-- 10. Prometheus
private def isPromIdentStart (b : UInt8) : Bool := isAlpha b || b == 95 || b == 58
private def isPromIdent (b : UInt8) : Bool := isAlphaNum b || b == 95 || b == 58

private partial def skipPromStrBody : Parser Unit := do
  let b ← any
  if b == 34 then pure ()
  else if b == 92 then let _ ← any; skipPromStrBody
  else skipPromStrBody

private def skipPromNum : Parser Unit := do
  if (← peek?) == some 45 then skip
  let _ ← satisfy isDigit; skipWhileP isDigit
  if (← peek?) == some 46 then
    skip; let _ ← satisfy isDigit; skipWhileP isDigit
  match ← peek? with
  | some 101 | some 69 =>
    skip
    match ← peek? with
    | some 43 | some 45 => skip
    | _ => pure ()
    let _ ← satisfy isDigit; skipWhileP isDigit
  | _ => pure ()

private partial def promLabelsLoop (acc : Int) : Parser Int := do
  skipWsAndHash
  match ← peek? with
  | some 44 =>
    skip; skipWsAndHash
    let _ ← satisfy isPromIdentStart; skipWhileP isPromIdent
    skipWsAndHash; expectByte 61; skipWsAndHash
    expectByte 34; skipPromStrBody
    promLabelsLoop (acc + 1)
  | _ => pure acc

private partial def promLoop (acc : Int) : Parser Int := do
  skipWsAndHash
  match ← peek? with
  | none => pure acc
  | some _ =>
    let _ ← satisfy isPromIdentStart; skipWhileP isPromIdent
    skipWsAndHash
    let lbls ← match ← peek? with
      | some 123 =>
        skip; skipWsAndHash
        match ← peek? with
        | some 125 => skip; pure 0
        | _ =>
          let _ ← satisfy isPromIdentStart; skipWhileP isPromIdent
          skipWsAndHash; expectByte 61; skipWsAndHash
          expectByte 34; skipPromStrBody
          let n ← promLabelsLoop 1
          skipWsAndHash; expectByte 125
          pure n
      | _ => pure 0
    skipWsAndHash; skipPromNum
    skipWsAndHash
    match ← peek? with
    | some b =>
      if b == 45 || isDigit b then skipPromNum else pure ()
    | none => pure ()
    promLoop (acc + 1 + lbls)

def runProm (bs : ByteArray) : Except String Int :=
  (promLoop 0 <* eof).run bs

end LaspBench.ParsecBaseline
