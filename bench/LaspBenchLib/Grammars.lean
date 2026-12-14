import Lasp

/-!
# LaspBenchLib.Grammars

All 10 benchmark lexers and grammars written declaratively using `lasp`
HOAS combinators (`EnumGrammar` for unit-payload tokens, `StagedGrammar` for
typed-payload tokens). Matches the exact corpora and semantics of `hasp`/`flap`.
-/

namespace LaspBench

open Lasp
open Lasp.Hoas
open Lasp.Lexer

-- ---------------------------------------------------------------------------
-- 1. Dyck (balanced parentheses pair counter)
-- ---------------------------------------------------------------------------

inductive DyckTok where
  | lp | rp
  deriving DecidableEq, Repr

instance : TokenName DyckTok where
  tokenName | .lp => "'('" | .rp => "')'"

def dyckLexer : EnumLexer ByteArray DyckTok :=
  [ Regex.char '(' ==> emitEnum .lp
  , Regex.char ')' ==> emitEnum .rp
  ]

def dyckGrammar : EnumGrammar DyckTok Int :=
  fix fun p =>
    eps (const% (0 : Int))
      <|> (act% (fun (x : Int) (y : Int) => x + y + 1)
            <$$> between (enumTok DyckTok.lp) (enumTok DyckTok.rp) p
            <@@> p)

-- ---------------------------------------------------------------------------
-- 2. S-Expressions (atom counter, flap §6)
-- ---------------------------------------------------------------------------

inductive SexpTok where
  | lp | rp | atom
  deriving DecidableEq, Repr

instance : TokenName SexpTok where
  tokenName | .lp => "'('" | .rp => "')'" | .atom => "atom"

def sexpLexer : EnumLexer ByteArray SexpTok :=
  [ Regex.plus Regex.space ==> skip
  , Regex.char '(' ==> emitEnum .lp
  , Regex.char ')' ==> emitEnum .rp
  , (Regex.alpha ++ᵣ Regex.mkStar Regex.alphaNum) ==> emitEnum .atom
  ]

def sexpGrammar : EnumGrammar SexpTok Int :=
  fix fun p =>
    between (enumTok SexpTok.lp) (enumTok SexpTok.rp)
      (manyFoldL (act% (fun (p : Int × Int) => p.1 + p.2)) (const% (0 : Int)) p)
    <|> (enumTok SexpTok.atom $>> const% (1 : Int))

-- ---------------------------------------------------------------------------
-- 3. JSON (object counter on stream of JSON messages, flap §6)
-- ---------------------------------------------------------------------------

inductive JsonTok where
  | lbrace | rbrace | lbracket | rbracket | colon | comma
  | jbool | jnull | jnum | jstr
  deriving DecidableEq, Repr

instance : TokenName JsonTok where
  tokenName
    | .lbrace => "'{'" | .rbrace => "'}'" | .lbracket => "'['" | .rbracket => "']'"
    | .colon => "':'" | .comma => "','" | .jbool => "bool" | .jnull => "null"
    | .jnum => "number" | .jstr => "string"

private def jsonNumR : Regex :=
  Regex.opt (Regex.char '-')
    ++ᵣ (Regex.char '0' |ᵣ (Regex.charRange '1' '9' ++ᵣ Regex.mkStar Regex.digit))
    ++ᵣ Regex.opt (Regex.char '.' ++ᵣ Regex.plus Regex.digit)
    ++ᵣ Regex.opt (Regex.oneOf "eE" ++ᵣ Regex.opt (Regex.oneOf "+-") ++ᵣ Regex.plus Regex.digit)

private def jsonStrR : Regex :=
  Regex.char '"'
    ++ᵣ Regex.mkStar
      (Regex.noneOf "\"\\"
        |ᵣ (Regex.char '\\' ++ᵣ (Regex.oneOf "\"\\/bfnrt" |ᵣ (Regex.char 'u' ++ᵣ Regex.rep 4 Regex.hexDigit))))
    ++ᵣ Regex.char '"'

def jsonLexer : EnumLexer ByteArray JsonTok :=
  [ Regex.plus (Regex.oneOf " \t\n\r") ==> skip
  , Regex.char '{' ==> emitEnum .lbrace
  , Regex.char '}' ==> emitEnum .rbrace
  , Regex.char '[' ==> emitEnum .lbracket
  , Regex.char ']' ==> emitEnum .rbracket
  , Regex.char ':' ==> emitEnum .colon
  , Regex.char ',' ==> emitEnum .comma
  , Regex.string "true" ==> emitEnum .jbool
  , Regex.string "false" ==> emitEnum .jbool
  , Regex.string "null" ==> emitEnum .jnull
  , jsonNumR ==> emitEnum .jnum
  , jsonStrR ==> emitEnum .jstr
  ]

def jsonVal : EnumGrammar JsonTok Int :=
  fix fun val =>
    let kv := enumTok JsonTok.jstr *>> enumTok JsonTok.colon *>> val
    let obj := act% (fun (n : Int) => n + 1) <$$>
      between (enumTok JsonTok.lbrace) (enumTok JsonTok.rbrace)
        (sepByFoldL (act% (fun (p : Int × Int) => p.1 + p.2)) (const% (0 : Int)) kv (enumTok JsonTok.comma))
    let arr :=
      between (enumTok JsonTok.lbracket) (enumTok JsonTok.rbracket)
        (sepByFoldL (act% (fun (p : Int × Int) => p.1 + p.2)) (const% (0 : Int)) val (enumTok JsonTok.comma))
    choice
      [ obj
      , arr
      , enumTok JsonTok.jstr $>> const% (0 : Int)
      , enumTok JsonTok.jnum $>> const% (0 : Int)
      , enumTok JsonTok.jbool $>> const% (0 : Int)
      , enumTok JsonTok.jnull $>> const% (0 : Int)
      ]

def jsonGrammar : EnumGrammar JsonTok Int :=
  manyFoldL (act% (fun (p : Int × Int) => p.1 + p.2)) (const% (0 : Int)) jsonVal

-- ---------------------------------------------------------------------------
-- 4. PPM (Netpbm P3 semantic validator: pixel count & color range, flap §6)
-- ---------------------------------------------------------------------------

inductive PpmTok where
  | magic | int
  deriving DecidableEq, Repr

instance : TokenName PpmTok where
  tokenName | .magic => "'P3'" | .int => "integer"

def PpmPayload : PpmTok → Type
  | .magic => Unit
  | .int   => Int

structure PpmAcc where
  cnt     : Int
  maxSeen : Int
  deriving BEq, DecidableEq, Repr

def ppmLexer : StagedLexer ByteArray PpmTok PpmPayload :=
  [ (Regex.plus (Regex.oneOf " \t\n\r") |ᵣ (Regex.char '#' ++ᵣ Regex.mkStar (Regex.noneOf "\n\r"))) ==> skip
  , Regex.string "P3" ==> emit .magic
  , Regex.plus Regex.digit ==> emitInt .int
  ]

def ppmGrammar : StagedGrammar PpmTok PpmPayload Bool :=
  act% (fun (w h maxv : Int) (acc : PpmAcc) => acc.cnt == w * h * 3 && acc.maxSeen <= maxv)
    <$$> (tok (Payload := PpmPayload) PpmTok.magic *>> tok (Payload := PpmPayload) PpmTok.int)
    <@@> tok (Payload := PpmPayload) PpmTok.int
    <@@> tok (Payload := PpmPayload) PpmTok.int
    <@@> manyFoldL
      (act% (fun (p : PpmAcc × Int) =>
        let c := p.1.cnt + 1
        let m := if p.2 > p.1.maxSeen then p.2 else p.1.maxSeen
        PpmAcc.mk c m))
      (const% (PpmAcc.mk 0 0))
      (tok (Payload := PpmPayload) PpmTok.int)

-- ---------------------------------------------------------------------------
-- 5. CSV (RFC 4180 with escaped "" quotes and mandatory CRLF, flap §6)
-- ---------------------------------------------------------------------------

inductive CsvTok where
  | comma | crlf | field
  deriving DecidableEq, Repr

instance : TokenName CsvTok where
  tokenName | .comma => "','" | .crlf => "CRLF" | .field => "field"

structure CsvAcc where
  rows : Int
  cols : Int
  ok   : Bool
  deriving BEq, DecidableEq, Repr

private def csvQuotedR : Regex :=
  Regex.char '"' ++ᵣ Regex.mkStar (Regex.noneOf "\"" |ᵣ Regex.string "\"\"") ++ᵣ Regex.char '"'

private def csvPlainR : Regex :=
  Regex.plus (Regex.noneOf ",\"\r\n")

def csvLexer : EnumLexer ByteArray CsvTok :=
  [ Regex.string "\r\n" ==> emitEnum .crlf
  , Regex.char ',' ==> emitEnum .comma
  , csvQuotedR ==> emitEnum .field
  , csvPlainR ==> emitEnum .field
  ]

def csvGrammar : EnumGrammar CsvTok Int :=
  let csvRow :=
    (act% (fun (n : Int) => n + 1) <$$>
      (enumTok CsvTok.field *>> countMany (enumTok CsvTok.comma *>> enumTok CsvTok.field)))
      <<* enumTok CsvTok.crlf
  act% (fun (acc : CsvAcc) => if acc.ok then acc.rows else -1)
    <$$> manyFoldL
      (act% (fun (p : CsvAcc × Int) =>
        if p.1.rows == 0 then CsvAcc.mk 1 p.2 true
        else CsvAcc.mk (p.1.rows + 1) p.1.cols (p.1.ok && p.2 == p.1.cols)))
      (const% (CsvAcc.mk 0 0 true))
      csvRow

-- ---------------------------------------------------------------------------
-- 6. Arith / IntExp (arithmetic, comparison, let-binding, if-branching, flap §6)
-- ---------------------------------------------------------------------------

inductive ArithTok where
  | kwLet | kwIn | kwIf | kwThen | kwElse
  | aInt | aVar | aPlus | aMinus | aMul | aEq | lp | rp
  deriving DecidableEq, Repr

instance : TokenName ArithTok where
  tokenName
    | .kwLet => "'let'" | .kwIn => "'in'" | .kwIf => "'if'" | .kwThen => "'then'"
    | .kwElse => "'else'" | .aInt => "int" | .aVar => "var" | .aPlus => "'+'"
    | .aMinus => "'-'" | .aMul => "'*'" | .aEq => "'='" | .lp => "'('" | .rp => "')'"

def ArithPayload : ArithTok → Type
  | .aInt => Int
  | .aVar => ByteArray
  | _ => Unit

abbrev ArithEnv := List (ByteArray × Int)

def lookupVar (k : ByteArray) : ArithEnv → Int
  | [] => 0
  | (v, n) :: rest => if v == k then n else lookupVar k rest

def arithLexer : StagedLexer ByteArray ArithTok ArithPayload :=
  [ Regex.plus Regex.space ==> skip
  , Regex.string "let" ==> emit .kwLet
  , Regex.string "in" ==> emit .kwIn
  , Regex.string "if" ==> emit .kwIf
  , Regex.string "then" ==> emit .kwThen
  , Regex.string "else" ==> emit .kwElse
  , Regex.plus Regex.digit ==> emitInt .aInt
  , (Regex.lower ++ᵣ Regex.mkStar Regex.alphaNum) ==> emitSlice .aVar
  , Regex.char '+' ==> emit .aPlus
  , Regex.char '-' ==> emit .aMinus
  , Regex.char '*' ==> emit .aMul
  , Regex.char '=' ==> emit .aEq
  , Regex.char '(' ==> emit .lp
  , Regex.char ')' ==> emit .rp
  ]

def arithExpr : StagedGrammar ArithTok ArithPayload (ArithEnv → Int) :=
  let aTok (t : ArithTok) := tok (Payload := ArithPayload) t
  fix fun expr =>
    let ifExpr :=
      act% (fun (c t e : ArithEnv → Int) (env : ArithEnv) =>
        if c env != 0 then t env else e env)
        <$$> (aTok ArithTok.kwIf *>> expr)
        <@@> (aTok ArithTok.kwThen *>> expr)
        <@@> (aTok ArithTok.kwElse *>> expr)
    let letExpr :=
      act% (fun (v : ByteArray) (rhs body : ArithEnv → Int) (env : ArithEnv) =>
        let val := rhs env
        body ((v, val) :: env))
        <$$> (aTok ArithTok.kwLet *>> aTok ArithTok.aVar)
        <@@> (aTok ArithTok.aEq *>> expr)
        <@@> (aTok ArithTok.kwIn *>> expr)
    let atom :=
      choice
        [ act% (fun (n : Int) (_ : ArithEnv) => n) <$$> aTok ArithTok.aInt
        , act% (fun (v : ByteArray) (env : ArithEnv) => lookupVar v env) <$$> aTok ArithTok.aVar
        , between (aTok ArithTok.lp) (aTok ArithTok.rp) expr
        ]
    let mul := chainl1 atom
      (aTok ArithTok.aMul $>> const% (fun (f g : ArithEnv → Int) (env : ArithEnv) => f env * g env))
    let addOp :=
      (aTok ArithTok.aPlus $>> const% (fun (f g : ArithEnv → Int) (env : ArithEnv) => f env + g env))
      <|> (aTok ArithTok.aMinus $>> const% (fun (f g : ArithEnv → Int) (env : ArithEnv) => f env - g env))
    let add := chainl1 mul addOp
    let cmp := chainl1 add
      (aTok ArithTok.aEq $>> const% (fun (f g : ArithEnv → Int) (env : ArithEnv) => if f env == g env then 1 else 0))
    choice [ifExpr, letExpr, cmp]

def arithGrammar : StagedGrammar ArithTok ArithPayload Int :=
  act% (fun (f : ArithEnv → Int) => f []) <$$> arithExpr

-- ---------------------------------------------------------------------------
-- 7. PGN (Portable Game Notation chess corpus: result tally, flap §6)
-- ---------------------------------------------------------------------------

inductive PgnTok where
  | lbrack | rbrack | str | moveNum | sym | white | black | draw | star
  deriving DecidableEq, Repr

instance : TokenName PgnTok where
  tokenName
    | .lbrack => "'['" | .rbrack => "']'" | .str => "string" | .moveNum => "moveNum"
    | .sym => "symbol" | .white => "'1-0'" | .black => "'0-1'"
    | .draw => "'1/2-1/2'" | .star => "'*'"

structure PgnTally where
  w : Int
  b : Int
  d : Int
  u : Int
  deriving BEq, DecidableEq, Repr

def addPgn (p : PgnTally × PgnTally) : PgnTally :=
  PgnTally.mk (p.1.w + p.2.w) (p.1.b + p.2.b) (p.1.d + p.2.d) (p.1.u + p.2.u)

private def pgnStrR : Regex :=
  Regex.char '"' ++ᵣ Regex.mkStar (Regex.noneOf "\"\\" |ᵣ (Regex.char '\\' ++ᵣ Regex.anyByte)) ++ᵣ Regex.char '"'

def pgnLexer : EnumLexer ByteArray PgnTok :=
  [ Regex.plus (Regex.oneOf " \t\r\n") ==> skip
  , Regex.char '[' ==> emitEnum .lbrack
  , Regex.char ']' ==> emitEnum .rbrack
  , pgnStrR ==> emitEnum .str
  , Regex.string "1-0" ==> emitEnum .white
  , Regex.string "0-1" ==> emitEnum .black
  , Regex.string "1/2-1/2" ==> emitEnum .draw
  , Regex.char '*' ==> emitEnum .star
  , (Regex.plus Regex.digit ++ᵣ Regex.char '.') ==> emitEnum .moveNum
  , (Regex.alpha ++ᵣ Regex.mkStar (Regex.alphaNum |ᵣ Regex.oneOf "-+#=!?")) ==> emitEnum .sym
  ]

def pgnGrammar : EnumGrammar PgnTok PgnTally :=
  let pgnTag := enumTok PgnTok.lbrack *>> enumTok PgnTok.sym *>> enumTok PgnTok.str *>> enumTok PgnTok.rbrack
  let pgnMove := enumTok PgnTok.moveNum *>> enumTok PgnTok.sym *>> option (enumTok PgnTok.sym)
  let pgnResult :=
    choice
      [ enumTok PgnTok.white $>> const% (PgnTally.mk 1 0 0 0)
      , enumTok PgnTok.black $>> const% (PgnTally.mk 0 1 0 0)
      , enumTok PgnTok.draw  $>> const% (PgnTally.mk 0 0 1 0)
      , enumTok PgnTok.star  $>> const% (PgnTally.mk 0 0 0 1)
      ]
  let movesThenResult : Hoas _ SAct PgnTok (UnitPayload PgnTok) PgnTally :=
    fix fun m => (pgnMove *>> m) <|> pgnResult
  let pgnGame := skipSome pgnTag *>> movesThenResult
  manyFoldL (act% addPgn) (const% (PgnTally.mk 0 0 0 0)) pgnGame

-- ---------------------------------------------------------------------------
-- 8. HTTP/1.1 (pipelined requests & headers, RFC 9112)
-- ---------------------------------------------------------------------------

inductive HttpTok where
  | crlf | version | method | target | headerName | headerVal
  deriving DecidableEq, Repr

instance : TokenName HttpTok where
  tokenName
    | .crlf => "CRLF" | .version => "HTTP/1.x" | .method => "METHOD"
    | .target => "target" | .headerName => "headerName" | .headerVal => "headerVal"

def httpLexer : EnumLexer ByteArray HttpTok :=
  [ Regex.string "\r\n" ==> emitEnum .crlf
  , (Regex.string "HTTP/1." ++ᵣ Regex.oneOf "01" ++ᵣ Regex.string "\r\n") ==> emitEnum .version
  , ((Regex.string "GET"
      |ᵣ Regex.string "POST"
      |ᵣ Regex.string "PUT"
      |ᵣ Regex.string "DELETE"
      |ᵣ Regex.string "HEAD"
      |ᵣ Regex.string "PATCH"
      |ᵣ Regex.string "OPTIONS") ++ᵣ Regex.char ' ') ==> emitEnum .method
  , (Regex.char '/' ++ᵣ Regex.mkStar (Regex.noneOf " \r\n") ++ᵣ Regex.char ' ') ==> emitEnum .target
  , (Regex.alpha ++ᵣ Regex.mkStar (Regex.alphaNum |ᵣ Regex.char '-') ++ᵣ Regex.char ':') ==> emitEnum .headerName
  , (Regex.plus (Regex.oneOf " \t") ++ᵣ Regex.mkStar (Regex.noneOf "\r\n") ++ᵣ Regex.string "\r\n") ==> emitEnum .headerVal
  ]

def httpGrammar : EnumGrammar HttpTok Int :=
  let httpHeader := enumTok HttpTok.headerName *>> enumTok HttpTok.headerVal
  let httpReq :=
    (enumTok HttpTok.method *>> enumTok HttpTok.target *>> enumTok HttpTok.version *>> countMany httpHeader)
      <<* enumTok HttpTok.crlf
  manyFoldL (act% (fun (p : Int × Int) => p.1 + p.2)) (const% (0 : Int)) httpReq

-- ---------------------------------------------------------------------------
-- 9. TOML-subset configuration (sections, comments, typed values, nested arrays)
-- ---------------------------------------------------------------------------

inductive TomlTok where
  | lbrack | rbrack | eq | comma | dot | tbool | tint | tstr | ident
  deriving DecidableEq, Repr

instance : TokenName TomlTok where
  tokenName
    | .lbrack => "'['" | .rbrack => "']'" | .eq => "'='" | .comma => "','"
    | .dot => "'.'" | .tbool => "bool" | .tint => "int" | .tstr => "string"
    | .ident => "ident"

private def tomlStrR : Regex :=
  Regex.char '"'
    ++ᵣ Regex.mkStar (Regex.noneOf "\"\\\r\n" |ᵣ (Regex.char '\\' ++ᵣ Regex.oneOf "\"\\bfnrt"))
    ++ᵣ Regex.char '"'

def tomlLexer : EnumLexer ByteArray TomlTok :=
  [ (Regex.plus (Regex.oneOf " \t\r\n") |ᵣ (Regex.char '#' ++ᵣ Regex.mkStar (Regex.noneOf "\r\n"))) ==> skip
  , Regex.char '[' ==> emitEnum .lbrack
  , Regex.char ']' ==> emitEnum .rbrack
  , Regex.char '=' ==> emitEnum .eq
  , Regex.char ',' ==> emitEnum .comma
  , Regex.char '.' ==> emitEnum .dot
  , (Regex.string "true" |ᵣ Regex.string "false") ==> emitEnum .tbool
  , (Regex.opt (Regex.char '-') ++ᵣ Regex.plus Regex.digit) ==> emitEnum .tint
  , tomlStrR ==> emitEnum .tstr
  , ((Regex.alpha |ᵣ Regex.char '_') ++ᵣ Regex.mkStar (Regex.alphaNum |ᵣ Regex.oneOf "_-")) ==> emitEnum .ident
  ]

def tomlGrammar : EnumGrammar TomlTok Int :=
  let tomlSection :=
    between (enumTok TomlTok.lbrack) (enumTok TomlTok.rbrack)
      (enumTok TomlTok.ident *>> skipMany (enumTok TomlTok.dot *>> enumTok TomlTok.ident))
      $>> const% (0 : Int)
  let tomlVal : Hoas _ SAct TomlTok (UnitPayload TomlTok) Unit :=
    fix fun v =>
      choice
        [ enumTok TomlTok.tstr
        , enumTok TomlTok.tint
        , enumTok TomlTok.tbool
        , between (enumTok TomlTok.lbrack) (enumTok TomlTok.rbrack)
            (sepByFoldL (act% (fun (_ : Unit × Unit) => ())) (const% ()) v (enumTok TomlTok.comma))
        ]
  let tomlKV := (enumTok TomlTok.ident *>> enumTok TomlTok.eq *>> tomlVal) $>> const% (1 : Int)
  manyFoldL (act% (fun (p : Int × Int) => p.1 + p.2)) (const% (0 : Int)) (tomlSection <|> tomlKV)

-- ---------------------------------------------------------------------------
-- 10. Prometheus text exposition format (observability metrics & labels)
-- ---------------------------------------------------------------------------

inductive PromTok where
  | lbrace | rbrace | eq | comma | num | str | ident
  deriving DecidableEq, Repr

instance : TokenName PromTok where
  tokenName
    | .lbrace => "'{'" | .rbrace => "'}'" | .eq => "'='" | .comma => "','"
    | .num => "number" | .str => "string" | .ident => "ident"

private def promNumR : Regex :=
  Regex.opt (Regex.char '-')
    ++ᵣ Regex.plus Regex.digit
    ++ᵣ Regex.opt (Regex.char '.' ++ᵣ Regex.plus Regex.digit)
    ++ᵣ Regex.opt (Regex.oneOf "eE" ++ᵣ Regex.opt (Regex.oneOf "+-") ++ᵣ Regex.plus Regex.digit)

private def promStrR : Regex :=
  Regex.char '"'
    ++ᵣ Regex.mkStar (Regex.noneOf "\"\\\n" |ᵣ (Regex.char '\\' ++ᵣ Regex.oneOf "\"\\n"))
    ++ᵣ Regex.char '"'

def promLexer : EnumLexer ByteArray PromTok :=
  [ (Regex.plus (Regex.oneOf " \t\r\n") |ᵣ (Regex.char '#' ++ᵣ Regex.mkStar (Regex.noneOf "\r\n"))) ==> skip
  , Regex.char '{' ==> emitEnum .lbrace
  , Regex.char '}' ==> emitEnum .rbrace
  , Regex.char '=' ==> emitEnum .eq
  , Regex.char ',' ==> emitEnum .comma
  , promNumR ==> emitEnum .num
  , promStrR ==> emitEnum .str
  , ((Regex.alpha |ᵣ Regex.oneOf "_:") ++ᵣ Regex.mkStar (Regex.alphaNum |ᵣ Regex.oneOf "_:")) ==> emitEnum .ident
  ]

def promGrammar : EnumGrammar PromTok Int :=
  let labelPair := (enumTok PromTok.ident *>> enumTok PromTok.eq *>> enumTok PromTok.str) $>> const% (1 : Int)
  let labelSet :=
    between (enumTok PromTok.lbrace) (enumTok PromTok.rbrace)
      (sepByFoldL (act% (fun (p : Int × Int) => p.1 + p.2)) (const% (0 : Int)) labelPair (enumTok PromTok.comma))
  let optLabels := labelSet <|> eps (const% (0 : Int))
  let promSample :=
    (act% (fun (n : Int) => n + 1) <$$> (enumTok PromTok.ident *>> optLabels))
      <<* (enumTok PromTok.num *>> option (enumTok PromTok.num))
  manyFoldL (act% (fun (p : Int × Int) => p.1 + p.2)) (const% (0 : Int)) promSample

end LaspBench
