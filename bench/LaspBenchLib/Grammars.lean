import Lasp

/-!
# LaspBenchLib.Grammars

All 11 benchmark lexers and grammars written declaratively using `lasp`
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

-- ---------------------------------------------------------------------------
-- 11. Eclipse Biscuit v3.3 Datalog (46 tokens, // & /* */ comments vs /, Pratt exprs)
-- ---------------------------------------------------------------------------

inductive BiscuitTok where
  -- Keywords (10)
  | kwTrusting | kwScope | kwCheck | kwIf | kwAll | kwReject | kwPolicy | kwOr | kwBool | kwNull
  -- Punctuation (11)
  | lparen | rparen | lbrack | rbrack | lbrace | rbrace
  | comma | colon | semi | dot | larrow
  -- Operators (18)
  | oror | andand | eq | ne | heq | hne | le | ge | lt | gt
  | caret | pipe | amp | plus | minus | mul | div | bang
  -- Literals & Identifiers (7)
  | str | date | nat | hexBytes | pubKey | var | ident
  deriving DecidableEq, Repr

instance : TokenName BiscuitTok where
  tokenName
    | .kwTrusting => "'trusting'" | .kwScope => "scope-kw" | .kwCheck => "'check'"
    | .kwIf => "'if'" | .kwAll => "'all'" | .kwReject => "'reject'"
    | .kwPolicy => "policy-kw" | .kwOr => "'or'" | .kwBool => "bool" | .kwNull => "'null'"
    | .lparen => "'('" | .rparen => "')'" | .lbrack => "'['" | .rbrack => "']'"
    | .lbrace => "'{'" | .rbrace => "'}'" | .comma => "','" | .colon => "':'"
    | .semi => "';'" | .dot => "'.'" | .larrow => "'<-'"
    | .oror => "'||'" | .andand => "'&&'" | .eq => "'==='" | .ne => "'!=='"
    | .heq => "'=='" | .hne => "'!='" | .le => "'<='" | .ge => "'>='"
    | .lt => "'<'" | .gt => "'>'" | .caret => "'^'" | .pipe => "'|'"
    | .amp => "'&'" | .plus => "'+'" | .minus => "'-'" | .mul => "'*'"
    | .div => "'/'" | .bang => "'!'"
    | .str => "string" | .date => "date" | .nat => "nat"
    | .hexBytes => "hex-bytes" | .pubKey => "pubkey" | .var => "var" | .ident => "ident"

def BiscuitPayload : BiscuitTok → Type
  | .nat      => Int
  | .str      => String
  | .date     => String
  | .hexBytes => String
  | .pubKey   => String
  | .var      => String
  | .ident    => String
  | _         => Unit

structure BiscuitCounts where
  facts    : Nat := 0
  rules    : Nat := 0
  checks   : Nat := 0
  policies : Nat := 0
  nodes    : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

@[inline] def biscuitSpanStr (s : Lasp.Runtime.ByteSpan) : String :=
  s.toStringUnchecked

@[inline] def biscuitAddCounts (p : BiscuitCounts × BiscuitCounts) : BiscuitCounts :=
  { facts    := p.1.facts + p.2.facts
    rules    := p.1.rules + p.2.rules
    checks   := p.1.checks + p.2.checks
    policies := p.1.policies + p.2.policies
    nodes    := p.1.nodes + p.2.nodes }

@[inline] def biscuitAddNat (p : Nat × Nat) : Nat := p.1 + p.2
@[inline] def biscuitStrLen (s : String) : Nat := s.length
@[inline] def biscuitIntTag (i : Int) : Nat := if i >= 0 then 1 else 2
@[inline] def biscuitMkFactOrRule (p : Nat × (Bool × Nat)) : BiscuitCounts :=
  if p.2.1 then { rules := 1, nodes := p.1 + p.2.2 }
  else { facts := 1, nodes := p.1 }
@[inline] def biscuitMkRuleTail (n : Nat) : Bool × Nat := (true, n)
@[inline] def biscuitMkCheck (n : Nat) : BiscuitCounts := { checks := 1, nodes := n }
@[inline] def biscuitMkPolicy (n : Nat) : BiscuitCounts := { policies := 1, nodes := n }
@[inline] def biscuitBinOp (a b : Nat) : Nat := a + b + 1
@[inline] def biscuitNotOp (x : Nat) : Nat := x + 1
@[inline] def biscuitMethodOp (p : Nat × Nat) (x : Nat) : Nat := x + p.1 + p.2 + 1
@[inline] def biscuitIndexOp (i : Nat) (x : Nat) : Nat := x + i + 1

def biscuitLexer : StagedLexer ByteArray BiscuitTok BiscuitPayload :=
  let lineComment := Regex.string "//" ++ᵣ Regex.mkStar (Regex.noneOf "\n")
  let blockComment :=
    Regex.string "/*"
      ++ᵣ Regex.mkStar (Regex.noneOf "*" |ᵣ (Regex.plus (Regex.char '*') ++ᵣ Regex.noneOf "*/"))
      ++ᵣ Regex.plus (Regex.char '*') ++ᵣ Regex.char '/'
  let strChar :=
    Regex.mkBytes ((ByteSet.range 0x00 0x7F).diff (ByteSet.ofString "\"\\"))
      |ᵣ Regex.utf8NonAscii
      |ᵣ (Regex.byte 92 ++ᵣ Regex.oneOf "\"\\nrt0")
  let strLit := Regex.byte 34 ++ᵣ Regex.mkStar strChar ++ᵣ Regex.byte 34
  let d2 := Regex.digit ++ᵣ Regex.digit
  let dateLit :=
    Regex.plus Regex.digit ++ᵣ Regex.char '-' ++ᵣ d2 ++ᵣ Regex.char '-' ++ᵣ d2 ++ᵣ Regex.oneOf "Tt"
      ++ᵣ d2 ++ᵣ Regex.char ':' ++ᵣ d2 ++ᵣ Regex.char ':' ++ᵣ d2
      ++ᵣ Regex.opt (Regex.char '.' ++ᵣ Regex.plus Regex.digit)
      ++ᵣ (Regex.oneOf "Zz" |ᵣ (Regex.oneOf "+-" ++ᵣ d2 ++ᵣ Regex.char ':' ++ᵣ d2))
  let identStart := Regex.alpha |ᵣ Regex.utf8NonAscii
  let identCont := Regex.alphaNum |ᵣ Regex.oneOf "_:" |ᵣ Regex.utf8NonAscii
  let identR := identStart ++ᵣ Regex.mkStar identCont
  let varR := Regex.char '$' ++ᵣ Regex.plus identCont
  let hexR := Regex.string "hex:" ++ᵣ Regex.mkStar Regex.alphaNum
  let pkR :=
    (Regex.string "ed25519/" |ᵣ Regex.string "secp256r1/" |ᵣ Regex.string "secp384r1/")
      ++ᵣ Regex.plus Regex.hexDigit
  [ Regex.plus Regex.space ==> skip
  , lineComment  ==> skip
  , blockComment ==> skip
  , Regex.string "trusting"  ==> emit (Payload := BiscuitPayload) .kwTrusting
  , (Regex.string "authority" |ᵣ Regex.string "previous") ==> emit (Payload := BiscuitPayload) .kwScope
  , Regex.string "check"     ==> emit (Payload := BiscuitPayload) .kwCheck
  , Regex.string "if"        ==> emit (Payload := BiscuitPayload) .kwIf
  , Regex.string "all"       ==> emit (Payload := BiscuitPayload) .kwAll
  , Regex.string "reject"    ==> emit (Payload := BiscuitPayload) .kwReject
  , (Regex.string "allow" |ᵣ Regex.string "deny") ==> emit (Payload := BiscuitPayload) .kwPolicy
  , Regex.string "or"        ==> emit (Payload := BiscuitPayload) .kwOr
  , (Regex.string "true" |ᵣ Regex.string "false") ==> emit (Payload := BiscuitPayload) .kwBool
  , Regex.string "null"      ==> emit (Payload := BiscuitPayload) .kwNull
  , Regex.char '('     ==> emit (Payload := BiscuitPayload) .lparen
  , Regex.char ')'     ==> emit (Payload := BiscuitPayload) .rparen
  , Regex.char '['     ==> emit (Payload := BiscuitPayload) .lbrack
  , Regex.char ']'     ==> emit (Payload := BiscuitPayload) .rbrack
  , Regex.char '{'     ==> emit (Payload := BiscuitPayload) .lbrace
  , Regex.char '}'     ==> emit (Payload := BiscuitPayload) .rbrace
  , Regex.char ','     ==> emit (Payload := BiscuitPayload) .comma
  , Regex.char ':'     ==> emit (Payload := BiscuitPayload) .colon
  , Regex.char ';'     ==> emit (Payload := BiscuitPayload) .semi
  , Regex.char '.'     ==> emit (Payload := BiscuitPayload) .dot
  , Regex.string "<-"  ==> emit (Payload := BiscuitPayload) .larrow
  , Regex.string "===" ==> emit (Payload := BiscuitPayload) .eq
  , Regex.string "!==" ==> emit (Payload := BiscuitPayload) .ne
  , Regex.string "=="  ==> emit (Payload := BiscuitPayload) .heq
  , Regex.string "!="  ==> emit (Payload := BiscuitPayload) .hne
  , Regex.string "<="  ==> emit (Payload := BiscuitPayload) .le
  , Regex.string ">="  ==> emit (Payload := BiscuitPayload) .ge
  , Regex.char '<'     ==> emit (Payload := BiscuitPayload) .lt
  , Regex.char '>'     ==> emit (Payload := BiscuitPayload) .gt
  , Regex.string "||"  ==> emit (Payload := BiscuitPayload) .oror
  , Regex.string "&&"  ==> emit (Payload := BiscuitPayload) .andand
  , Regex.char '!'     ==> emit (Payload := BiscuitPayload) .bang
  , Regex.char '^'     ==> emit (Payload := BiscuitPayload) .caret
  , Regex.char '|'     ==> emit (Payload := BiscuitPayload) .pipe
  , Regex.char '&'     ==> emit (Payload := BiscuitPayload) .amp
  , Regex.char '+'     ==> emit (Payload := BiscuitPayload) .plus
  , Regex.char '-'     ==> emit (Payload := BiscuitPayload) .minus
  , Regex.char '*'     ==> emit (Payload := BiscuitPayload) .mul
  , Regex.char '/'     ==> emit (Payload := BiscuitPayload) .div
  , strLit       ==> emitWithSpan (Payload := BiscuitPayload) .str (act% biscuitSpanStr)
  , dateLit      ==> emitWithSpan (Payload := BiscuitPayload) .date (act% biscuitSpanStr)
  , Regex.plus Regex.digit ==> emitInt (Payload := BiscuitPayload) .nat
  , hexR         ==> emitWithSpan (Payload := BiscuitPayload) .hexBytes (act% biscuitSpanStr)
  , pkR          ==> emitWithSpan (Payload := BiscuitPayload) .pubKey (act% biscuitSpanStr)
  , varR         ==> emitWithSpan (Payload := BiscuitPayload) .var (act% biscuitSpanStr)
  , identR       ==> emitWithSpan (Payload := BiscuitPayload) .ident (act% biscuitSpanStr)
  ]

private def bTok {ctx : List Type} (k : BiscuitTok) :
    Hoas ctx SAct BiscuitTok BiscuitPayload (BiscuitPayload k) :=
  Hoas.tok (Payload := BiscuitPayload) k

private def bWk1 {ctx : List Type} {α β : Type}
    (g : Hoas ctx SAct BiscuitTok BiscuitPayload α) :
    Hoas (β :: ctx) SAct BiscuitTok BiscuitPayload α :=
  ⟨fun r => g.run (fun i => r (.there i))⟩

def biscuitGrammar : StagedGrammar BiscuitTok BiscuitPayload BiscuitCounts :=
  let termG : Hoas _ SAct BiscuitTok BiscuitPayload Nat :=
    fix fun term =>
      let arrTail : Hoas _ SAct BiscuitTok BiscuitPayload Nat :=
        (bTok .rbrack $>> const% (0 : Nat))
        <|> (foldL1 (act% biscuitAddNat) term (bTok .comma *>> term) <<* bTok .rbrack)
      let braceAfterFirst : Hoas _ SAct BiscuitTok BiscuitPayload Nat :=
        (bTok .colon *>>
          foldL1 (act% biscuitAddNat) term
            (bTok .comma *>> (act% biscuitAddNat <$$> Hoas.seq (term <<* bTok .colon) term))
          <<* bTok .rbrace)
        <|> (manyFoldL (act% biscuitAddNat) (const% (0 : Nat)) (bTok .comma *>> term) <<* bTok .rbrace)
      let braceTail : Hoas _ SAct BiscuitTok BiscuitPayload Nat :=
        (bTok .rbrace $>> const% (0 : Nat))
        <|> (bTok .comma *>> bTok .rbrace $>> const% (0 : Nat))
        <|> (act% biscuitAddNat <$$> Hoas.seq term braceAfterFirst)
      choice
        [ act% biscuitStrLen <$$> bTok .var
        , act% biscuitStrLen <$$> bTok .str
        , act% biscuitStrLen <$$> bTok .date
        , act% biscuitIntTag <$$> bTok .nat
        , act% biscuitIntTag <$$> (bTok .minus *>> bTok .nat)
        , act% biscuitStrLen <$$> bTok .hexBytes
        , bTok .kwBool $>> const% (1 : Nat)
        , bTok .kwNull $>> const% (1 : Nat)
        , bTok .lbrack *>> arrTail
        , bTok .lbrace *>> braceTail
        ]
  share termG fun termRef =>
    let predG : Hoas _ SAct BiscuitTok BiscuitPayload Nat :=
      act% biscuitAddNat <$$>
        Hoas.seq
          (act% biscuitStrLen <$$> bTok .ident)
          (between (bTok .lparen) (bTok .rparen)
            (foldL1 (act% biscuitAddNat) termRef (bTok .comma *>> termRef)))
    let scopeG {c : List Type} : Hoas c SAct BiscuitTok BiscuitPayload Nat :=
      (bTok .kwScope $>> const% (1 : Nat))
      <|> (act% biscuitStrLen <$$> bTok .pubKey)
    let scopesG {c : List Type} : Hoas c SAct BiscuitTok BiscuitPayload Nat :=
      foldL1 (act% biscuitAddNat) scopeG (bTok .comma *>> scopeG)
    let exprG : Hoas _ SAct BiscuitTok BiscuitPayload Nat :=
      fix fun expr =>
        let termInExpr := bWk1 termRef
        let primary :=
          between (bTok .lparen) (bTok .rparen) expr <|> termInExpr
        let methodArgs :=
          (bTok .rparen $>> const% (0 : Nat)) <|> (expr <<* bTok .rparen)
        let postOp : Hoas _ SAct BiscuitTok BiscuitPayload (Nat → Nat) :=
          (act% biscuitMethodOp <$$>
            Hoas.seq (bTok .dot *>> (act% biscuitStrLen <$$> bTok .ident)) (bTok .lparen *>> methodArgs))
          <|> (act% biscuitIndexOp <$$> (bTok .lbrack *>> expr <<* bTok .rbrack))
        let preOp : Hoas _ SAct BiscuitTok BiscuitPayload (Nat → Nat) :=
          bTok .bang $>> const% biscuitNotOp
        let binTok (k : BiscuitTok) : Hoas _ SAct BiscuitTok BiscuitPayload (Nat → Nat → Nat) :=
          bTok k $>> const% biscuitBinOp
        let levels : List (PrecLevel _ BiscuitTok BiscuitPayload Nat) :=
          [ { assoc := .left,     ops := [binTok .oror] }
          , { assoc := .left,     ops := [binTok .andand] }
          , { assoc := .nonAssoc, ops := [binTok .eq, binTok .ne, binTok .heq, binTok .hne,
                                          binTok .le, binTok .ge, binTok .lt, binTok .gt] }
          , { assoc := .left,     ops := [binTok .caret] }
          , { assoc := .left,     ops := [binTok .pipe] }
          , { assoc := .left,     ops := [binTok .amp] }
          , { assoc := .left,     ops := [binTok .plus, binTok .minus] }
          , { assoc := .left,     ops := [binTok .mul, binTok .div] }
          ]
        precedenceTable primary levels (prefixOp := some preOp) (postfixOp := some postOp)
    share predG fun predRef =>
    share (bWk1 scopesG) fun scopesRef =>
      let predRef2 := bWk1 predRef
      let exprInBody := bWk1 (bWk1 exprG)
      let bodyItem := predRef2 <|> exprInBody
      let ruleBody :=
        act% biscuitAddNat <$$>
          Hoas.seq
            (foldL1 (act% biscuitAddNat) bodyItem (bTok .comma *>> bodyItem))
            ((bTok .kwTrusting *>> scopesRef) <|> eps (const% (0 : Nat)))
      share ruleBody fun bodyRef =>
        let predRef3 := bWk1 predRef2
        let scopesRef3 := bWk1 scopesRef
        let queries :=
          foldL1 (act% biscuitAddNat) bodyRef (bTok .kwOr *>> bodyRef)
        share queries fun queriesRef =>
          let predRef4 := bWk1 predRef3
          let bodyRef4 := bWk1 bodyRef
          let scopesRef4 := bWk1 scopesRef3
          let stmt : Hoas _ SAct BiscuitTok BiscuitPayload BiscuitCounts :=
            choice
              [ act% biscuitMkCheck <$$>
                  (bTok .kwCheck *>> (bTok .kwIf <|> bTok .kwAll) *>> queriesRef <<* bTok .semi)
              , act% biscuitMkCheck <$$>
                  (bTok .kwReject *>> bTok .kwIf *>> queriesRef <<* bTok .semi)
              , act% biscuitMkPolicy <$$>
                  (bTok .kwPolicy *>> bTok .kwIf *>> queriesRef <<* bTok .semi)
              , act% biscuitMkFactOrRule <$$>
                  (Hoas.seq predRef4
                    ((act% biscuitMkRuleTail <$$> (bTok .larrow *>> bodyRef4))
                      <|> eps (const% (false, (0 : Nat))))
                    <<* bTok .semi)
              ]
          let optBlockTrust :=
            ((bTok .kwTrusting *>> scopesRef4 <<* bTok .semi) $>> const% ()) <|> epsUnit
          optBlockTrust *>> manyFoldL (act% biscuitAddCounts) (const% ({} : BiscuitCounts)) stmt

end LaspBench
