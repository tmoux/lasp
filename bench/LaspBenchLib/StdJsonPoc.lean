import Lean.Data.Json
import Lasp

/-!
# LaspBenchLib.StdJsonPoc

Proof-of-concept drop-in replacement for `Lean.Json.parse` (`Lean.Data.Json.Parser`)
built declaratively with `lasp`:
- Produces the exact `Lean.Json` AST (`Std.TreeMap.Raw String Lean.Json`, `Array Lean.Json`,
  unescaped UTF-8 `String` with RFC 8259 `\uXXXX` surrogate-pair decoding, and exact
  `Lean.JsonNumber`).
- Uses `Regex.utf8NonAscii` for RFC 3629 UTF-8 string validation in the fused DFA.
- Uses zero-copy `Lexer.emitWithSpan` (`Lasp.Runtime.ByteSpan`) so unescaped strings decode
  directly via one `lasp_bytes_to_string` allocation and numbers scan straight from the
  input `ByteArray` with zero intermediate `ByteArray`/`String` allocation.
- Exposes both:
  - `StdJsonPoc.parse : String → Except String Lean.Json` (drop-in for `Lean.Json.parse`)
  - `StdJsonPoc.parseBytes : ByteArray → Except String Lean.Json` (zero-copy `ByteArray`)
  - `StdJsonPoc.parsePrefix : ByteArray → USize → Except Lasp.ParseError (Lean.Json × USize)`
    (via `compile_prefix_parser`, for NDJSON / streaming JSON)
-/

namespace LaspBenchLib.StdJsonPoc

open Lasp Lasp.Regex Lasp.Lexer Lasp.Hoas

-- ---------------------------------------------------------------------------
-- 1. Zero-Copy `ByteSpan` Decoders for `String` and `Lean.JsonNumber`
-- ---------------------------------------------------------------------------

@[inline] private def hexVal (b : UInt8) : UInt32 :=
  if (48 : UInt8) <= b && b <= (57 : UInt8) then (b - 48).toUInt32
  else if (65 : UInt8) <= b && b <= (70 : UInt8) then (b - 55).toUInt32
  else (b - 87).toUInt32

/-- Slow path for JSON strings containing at least one `\` escape.
    Copies unescaped chunks in bulk via `sliceToStringUnchecked` and matches
    `Lean.Json.Parser.escapedChar` bit-for-bit (including UTF-16 surrogate pairs
    and `'\ufffd'` replacement for lone surrogates). -/
@[noinline] private def decodeJsonStringEscaped (bs : ByteArray) (start stop : USize) : String :=
  let len := bs.size
  let stopN := min stop.toNat len
  go bs stopN start.toNat start.toNat ""
where
  decodeHex4 (bs : ByteArray) (i : Nat) : UInt32 :=
    (hexVal (bs.get! i) <<< 12) |||
    (hexVal (bs.get! (i + 1)) <<< 8) |||
    (hexVal (bs.get! (i + 2)) <<< 4) |||
    hexVal (bs.get! (i + 3))

  go (bs : ByteArray) (stopN : Nat) (chunkStart i : Nat) (acc : String) : String :=
    if i >= stopN then
      if chunkStart < stopN then
        acc ++ Lasp.Runtime.sliceToStringUnchecked bs chunkStart.toUSize stopN.toUSize
      else acc
    else
      let b := bs.get! i
      if b != 92 then -- not '\\'
        go bs stopN chunkStart (i + 1) acc
      else
        let acc1 :=
          if chunkStart < i then
            acc ++ Lasp.Runtime.sliceToStringUnchecked bs chunkStart.toUSize i.toUSize
          else acc
        if i + 1 >= stopN then acc1
        else
          let esc := bs.get! (i + 1)
          match esc with
          | 34  => go bs stopN (i + 2) (i + 2) (acc1.push '"')    -- \"
          | 92  => go bs stopN (i + 2) (i + 2) (acc1.push '\\')   -- \\
          | 47  => go bs stopN (i + 2) (i + 2) (acc1.push '/')    -- \/
          | 98  => go bs stopN (i + 2) (i + 2) (acc1.push '\x08') -- \b
          | 102 => go bs stopN (i + 2) (i + 2) (acc1.push '\x0c') -- \f
          | 110 => go bs stopN (i + 2) (i + 2) (acc1.push '\n')   -- \n
          | 114 => go bs stopN (i + 2) (i + 2) (acc1.push '\r')   -- \r
          | 116 => go bs stopN (i + 2) (i + 2) (acc1.push '\t')   -- \t
          | 117 => -- \uXXXX
            if i + 6 <= stopN then
              let code := decodeHex4 bs (i + 2)
              if code < 0xD800 || code >= 0xE000 then
                go bs stopN (i + 6) (i + 6) (acc1.push (Char.ofNat code.toNat))
              else if code < 0xDC00 then
                -- High surrogate: check for trailing low surrogate \uDC00..\uDFFF
                if i + 12 <= stopN && bs.get! (i + 6) == 92 && bs.get! (i + 7) == 117 then
                  let low := decodeHex4 bs (i + 8)
                  if 0xDC00 <= low && low < 0xE000 then
                    let combined := (((code &&& 0x3FF) <<< 10) ||| (low &&& 0x3FF)) + 0x10000
                    go bs stopN (i + 12) (i + 12) (acc1.push (Char.ofNat combined.toNat))
                  else
                    go bs stopN (i + 6) (i + 6) (acc1.push '\ufffd')
                else
                  go bs stopN (i + 6) (i + 6) (acc1.push '\ufffd')
              else
                go bs stopN (i + 6) (i + 6) (acc1.push '\ufffd')
            else acc1
          | _ => go bs stopN (i + 2) (i + 2) acc1
  termination_by stopN - i

/-- Zero-copy JSON string token decoder (`"..."` → `String`).
    Unescaped strings take a single AVX2 `containsByte` check + single `lasp_bytes_to_string` copy. -/
@[inline] def decodeJsonString (span : Lasp.Runtime.ByteSpan) : String :=
  if span.stop <= span.start + 2 then ""
  else
    let innerStart := span.start + 1
    let innerStop := span.stop - 1
    if !Lasp.Runtime.spanContainsByte span.bs innerStart innerStop 92 then
      Lasp.Runtime.sliceToStringUnchecked span.bs innerStart innerStop
    else
      decodeJsonStringEscaped span.bs innerStart innerStop

/-- Zero-copy JSON number token decoder (`ByteSpan` → `Lean.JsonNumber`).
    Fast `UInt64` accumulator path for ≤18-digit mantissas, seamlessly promoting to `Nat`
    for arbitrary precision. Matches `Lean.Json.Parser.num` identically. -/
def decodeJsonNumber (span : Lasp.Runtime.ByteSpan) : Lean.JsonNumber :=
  let bs := span.bs
  let len := bs.usize
  let stop := if span.stop <= len then span.stop else len
  have hStop : stop <= len := by
    dsimp [stop]
    split
    · assumption
    · exact USize.le_refl _
  let i0 := span.start
  if h0 : i0 < stop then
    have hlt0 : i0 < len := USize.lt_of_lt_of_le h0 hStop
    let b0 := Lasp.Runtime.getByte bs len rfl i0 hlt0
    let (neg, i1) := if b0 == 45 then (true, i0 + 1) else (false, i0)
    -- Fast path: integer-only ≤18 digits (most common case in JSON)
    parseIntFast bs len rfl stop hStop neg i1 0 0
  else
    0
where
  @[inline] finish (neg : Bool) (mant : Nat) (fracDigits : Nat) : Lean.JsonNumber :=
    let signed : Int := if neg then -Int.ofNat mant else Int.ofNat mant
    Lean.JsonNumber.mk signed fracDigits

  parseExp (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
      (stop : USize) (hStop : stop <= len) (base : Lean.JsonNumber) (i : USize) : Lean.JsonNumber :=
    if h : i < stop then
      have hlt : i < len := USize.lt_of_lt_of_le h hStop
      let b := Lasp.Runtime.getByte bs len hlen i hlt
      let (expNeg, i1) :=
        if b == 45 then (true, i + 1)
        else if b == 43 then (false, i + 1)
        else (false, i)
      let e := parseExpNat bs len hlen stop hStop i1 0
      if expNeg then base.shiftr e
      else if e <= 1000000 then base.shiftl e
      else base
    else base

  parseExpNat (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
      (stop : USize) (hStop : stop <= len) (i : USize) (acc : Nat) : Nat :=
    if h : i < stop then
      have hlt : i < len := USize.lt_of_lt_of_le h hStop
      let b := Lasp.Runtime.getByte bs len hlen i hlt
      parseExpNat bs len hlen stop hStop (i + 1) (acc * 10 + (b - 48).toNat)
    else acc
  termination_by stop.toNat - i.toNat
  decreasing_by
    have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := Lasp.Runtime.usize_toNat_add_one h
    omega

  parseFracBig (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
      (stop : USize) (hStop : stop <= len) (neg : Bool) (i : USize)
      (mant : Nat) (fracDigits : Nat) : Lean.JsonNumber :=
    if h : i < stop then
      have hlt : i < len := USize.lt_of_lt_of_le h hStop
      let b := Lasp.Runtime.getByte bs len hlen i hlt
      if (48 : UInt8) <= b && b <= (57 : UInt8) then
        parseFracBig bs len hlen stop hStop neg (i + 1) (mant * 10 + (b - 48).toNat) (fracDigits + 1)
      else
        -- 'e' or 'E'
        parseExp bs len hlen stop hStop (finish neg mant fracDigits) (i + 1)
    else
      finish neg mant fracDigits
  termination_by stop.toNat - i.toNat
  decreasing_by
    have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := Lasp.Runtime.usize_toNat_add_one h
    omega

  parseIntBig (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
      (stop : USize) (hStop : stop <= len) (neg : Bool) (i : USize) (mant : Nat) : Lean.JsonNumber :=
    if h : i < stop then
      have hlt : i < len := USize.lt_of_lt_of_le h hStop
      let b := Lasp.Runtime.getByte bs len hlen i hlt
      if (48 : UInt8) <= b && b <= (57 : UInt8) then
        parseIntBig bs len hlen stop hStop neg (i + 1) (mant * 10 + (b - 48).toNat)
      else if b == 46 then -- '.'
        parseFracBig bs len hlen stop hStop neg (i + 1) mant 0
      else
        -- 'e' or 'E'
        parseExp bs len hlen stop hStop (finish neg mant 0) (i + 1)
    else
      finish neg mant 0
  termination_by stop.toNat - i.toNat
  decreasing_by
    have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := Lasp.Runtime.usize_toNat_add_one h
    omega

  parseFracFast (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
      (stop : USize) (hStop : stop <= len) (neg : Bool) (i : USize)
      (acc : UInt64) (digits : Nat) (fracDigits : Nat) : Lean.JsonNumber :=
    if h : i < stop then
      have hlt : i < len := USize.lt_of_lt_of_le h hStop
      let b := Lasp.Runtime.getByte bs len hlen i hlt
      if (48 : UInt8) <= b && b <= (57 : UInt8) then
        if digits < 18 then
          parseFracFast bs len hlen stop hStop neg (i + 1)
            (acc * 10 + (b - 48).toUInt64) (digits + 1) (fracDigits + 1)
        else
          parseFracBig bs len hlen stop hStop neg (i + 1)
            (acc.toNat * 10 + (b - 48).toNat) (fracDigits + 1)
      else
        -- 'e' or 'E'
        parseExp bs len hlen stop hStop (finish neg acc.toNat fracDigits) (i + 1)
    else
      finish neg acc.toNat fracDigits
  termination_by stop.toNat - i.toNat
  decreasing_by
    have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := Lasp.Runtime.usize_toNat_add_one h
    omega

  parseIntFast (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
      (stop : USize) (hStop : stop <= len) (neg : Bool) (i : USize)
      (acc : UInt64) (digits : Nat) : Lean.JsonNumber :=
    if h : i < stop then
      have hlt : i < len := USize.lt_of_lt_of_le h hStop
      let b := Lasp.Runtime.getByte bs len hlen i hlt
      if (48 : UInt8) <= b && b <= (57 : UInt8) then
        if digits < 18 then
          parseIntFast bs len hlen stop hStop neg (i + 1)
            (acc * 10 + (b - 48).toUInt64) (digits + 1)
        else
          parseIntBig bs len hlen stop hStop neg (i + 1)
            (acc.toNat * 10 + (b - 48).toNat)
      else if b == 46 then -- '.'
        parseFracFast bs len hlen stop hStop neg (i + 1) acc digits 0
      else
        -- 'e' or 'E'
        parseExp bs len hlen stop hStop (finish neg acc.toNat 0) (i + 1)
    else
      finish neg acc.toNat 0
  termination_by stop.toNat - i.toNat
  decreasing_by
    have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := Lasp.Runtime.usize_toNat_add_one h
    omega

-- ---------------------------------------------------------------------------
-- 2. RFC 8259 JSON Token Family, Lexer, and Grammar (Full `Lean.Json` AST)
-- ---------------------------------------------------------------------------

inductive StdJsonTok where
  | lbrace | rbrace | lbrack | rbrack | colon | comma
  | jtrue | jfalse | jnull | jstr | jnum
  deriving DecidableEq, Repr

instance : TokenName StdJsonTok where
  tokenName
    | .lbrace => "'{'" | .rbrace => "'}'" | .lbrack => "'['" | .rbrack => "']'"
    | .colon => "':'" | .comma => "','" | .jtrue => "'true'" | .jfalse => "'false'"
    | .jnull => "'null'" | .jstr => "string" | .jnum => "number"

def StdJsonPayload : StdJsonTok → Type
  | .jstr => String
  | .jnum => Lean.JsonNumber
  | _     => Unit

/-- RFC 8259 JSON lexer with exact UTF-8 validation (`Regex.utf8NonAscii`) and
    zero-copy `ByteSpan` decoders for strings and numbers. -/
def stdJsonLexer : StagedLexer ByteArray StdJsonTok StdJsonPayload :=
  let asciiStrChar := mkBytes ((ByteSet.range 0x20 0x7F).diff (ByteSet.ofString "\"\\"))
  let simpleEsc := byte 92 ++ᵣ oneOf "\"\\/bfnrt"
  let unicodeEsc := byte 92 ++ᵣ byte 117 ++ᵣ hexDigit ++ᵣ hexDigit ++ᵣ hexDigit ++ᵣ hexDigit
  let strChar := asciiStrChar |ᵣ utf8NonAscii |ᵣ simpleEsc |ᵣ unicodeEsc
  let strLit := byte 34 ++ᵣ mkStar strChar ++ᵣ byte 34
  let intPart := byte 48 |ᵣ (byteRange 49 57 ++ᵣ mkStar digit)
  let fracPart := byte 46 ++ᵣ plus digit
  let expPart := oneOf "eE" ++ᵣ opt (oneOf "+-") ++ᵣ plus digit
  let numLit := opt (byte 45) ++ᵣ intPart ++ᵣ opt fracPart ++ᵣ opt expPart
  [ plus space  ==> skip
  , char '{'    ==> emit .lbrace
  , char '}'    ==> emit .rbrace
  , char '['    ==> emit .lbrack
  , char ']'    ==> emit .rbrack
  , char ':'    ==> emit .colon
  , char ','    ==> emit .comma
  , string "true"  ==> emit .jtrue
  , string "false" ==> emit .jfalse
  , string "null"  ==> emit .jnull
  , strLit      ==> emitWithSpan .jstr (act% decodeJsonString)
  , numLit      ==> emitWithSpan .jnum (act% decodeJsonNumber)
  ]

@[inline] def emptyObj : Std.TreeMap.Raw String Lean.Json := ∅

@[inline] def singletonObj (p : String × Lean.Json) : Std.TreeMap.Raw String Lean.Json :=
  Std.TreeMap.Raw.insert emptyObj p.1 p.2

@[inline] def insertObj (p : Std.TreeMap.Raw String Lean.Json × (String × Lean.Json)) :
    Std.TreeMap.Raw String Lean.Json :=
  p.1.insert p.2.1 p.2.2

@[inline] def singletonArr (x : Lean.Json) : Array Lean.Json :=
  (Array.mkEmpty 4).push x

@[inline] def pushArr (p : Array Lean.Json × Lean.Json) : Array Lean.Json :=
  p.1.push p.2

/-- Full RFC 8259 JSON grammar constructing `Lean.Json` directly with O(1)-stack
    tail-recursive loops for arrays and objects (zero intermediate lists). -/
def stdJsonGrammar : Hoas [] SAct StdJsonTok StdJsonPayload Lean.Json :=
  fix fun val =>
    let t (x : StdJsonTok) : Hoas [Lean.Json] SAct StdJsonTok StdJsonPayload (StdJsonPayload x) :=
      tok x
    let arrElems : Hoas _ SAct StdJsonTok StdJsonPayload Lean.Json :=
      alt
        (t .rbrack $>> const% (Lean.Json.arr #[] : Lean.Json))
        ((act% (Lean.Json.arr : Array Lean.Json → Lean.Json)) <$$>
          (foldL1
            (act% pushArr)
            ((act% singletonArr) <$$> val)
            (t .comma *>> val)
          <<* t .rbrack))
    let jArr := t .lbrack *>> arrElems
    let kv : Hoas _ SAct StdJsonTok StdJsonPayload (String × Lean.Json) :=
      seq (t .jstr <<* t .colon) val
    let objElems : Hoas _ SAct StdJsonTok StdJsonPayload Lean.Json :=
      alt
        (t .rbrace $>> const% (Lean.Json.obj emptyObj : Lean.Json))
        ((act% (Lean.Json.obj : Std.TreeMap.Raw String Lean.Json → Lean.Json)) <$$>
          (foldL1
            (act% insertObj)
            ((act% singletonObj) <$$> kv)
            (t .comma *>> kv)
          <<* t .rbrace))
    let jObj := t .lbrace *>> objElems
    choice [
      jObj,
      jArr,
      (act% (Lean.Json.str : String → Lean.Json)) <$$> t .jstr,
      (act% (Lean.Json.num : Lean.JsonNumber → Lean.Json)) <$$> t .jnum,
      t .jtrue $>> const% (Lean.Json.bool true : Lean.Json),
      t .jfalse $>> const% (Lean.Json.bool false : Lean.Json),
      t .jnull $>> const% (Lean.Json.null : Lean.Json)
    ]

-- ---------------------------------------------------------------------------
-- 3. Staged Compilation (`compile_parser` + `compile_prefix_parser`)
-- ---------------------------------------------------------------------------

compile_parser parseJsonRaw (stdJsonLexer, stdJsonGrammar)
compile_prefix_parser parseJsonPrefix (stdJsonLexer, stdJsonGrammar)

/-- Zero-copy `ByteArray` entry point returning `Except String Lean.Json`. -/
@[inline] def parseBytes (bs : ByteArray) : Except String Lean.Json :=
  match parseJsonRaw bs with
  | .ok j => .ok j
  | .error e => .error (Lasp.ParseError.pretty bs e)

/-- Exact drop-in replacement signature for `Lean.Json.parse : String → Except String Lean.Json`. -/
@[inline] def parse (s : String) : Except String Lean.Json :=
  parseBytes s.toUTF8

end LaspBenchLib.StdJsonPoc
