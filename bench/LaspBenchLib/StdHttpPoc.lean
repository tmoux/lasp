import Std.Http.Protocol.H1.Parser
import Std.Http.Data.URI
import Lasp

/-!
# LaspBenchLib.StdHttpPoc

Drop-in `lasp` replacements for Lean 4's `Std.Http` parsers:
1. `parseMethodPrefix` — all 40 IANA HTTP methods compiled into a single zero-backtracking
   fused DFA (replacing 40 sequential `attempt <| skipBytes ...` branches in
   `Std.Http.Protocol.H1.parseMethod`).
2. `parseRequestLinePrefix` + `parseHeadersPrefix` → `parseHttpHead` — composable
   `compile_prefix_parser`s parsing a full HTTP/1.1 request head (`Std.Http.Request.Head`
   + `Array (String × String)` headers + cursor offset `USize` before the body).
3. `parseOriginTarget` — RFC 3986 origin-form request-target parser returning
   `Std.Http.RequestTarget` directly (drop-in benchmark vs `Std.Http.URI.Parser.parseRequestTarget`).
-/

namespace LaspBenchLib.StdHttpPoc

open Lasp Lasp.Regex Lasp.Lexer Lasp.Hoas
open Std.Http

-- ---------------------------------------------------------------------------
-- 1. All 40 IANA HTTP Methods in One Zero-Backtracking Fused DFA
-- ---------------------------------------------------------------------------

private def methodRules {Tok : Type} {Payload : Tok → Type} (tokM : Tok) (suffix : String := "")
    (hEq : Payload tokM = Method := by rfl) : List (LexRule SAct ByteArray Tok Payload) :=
  let mk (s : String) (m : Method) (src : String) : LexRule SAct ByteArray Tok Payload :=
    string (s ++ suffix) ==> emitConst tokM (hEq ▸ SAct.mkConst m src "Std.Http.Method")
  [ mk "GET"               .get               "Std.Http.Method.get"
  , mk "HEAD"              .head              "Std.Http.Method.head"
  , mk "DELETE"            .delete            "Std.Http.Method.delete"
  , mk "TRACE"             .trace             "Std.Http.Method.trace"
  , mk "ACL"               .acl               "Std.Http.Method.acl"
  , mk "QUERY"             .query             "Std.Http.Method.query"
  , mk "SEARCH"            .search            "Std.Http.Method.search"
  , mk "BASELINE-CONTROL"  .baselineControl   "Std.Http.Method.baselineControl"
  , mk "BIND"              .bind              "Std.Http.Method.bind"
  , mk "CONNECT"           .connect           "Std.Http.Method.connect"
  , mk "CHECKIN"           .checkin           "Std.Http.Method.checkin"
  , mk "CHECKOUT"          .checkout          "Std.Http.Method.checkout"
  , mk "COPY"              .copy              "Std.Http.Method.copy"
  , mk "LABEL"             .label             "Std.Http.Method.label"
  , mk "LINK"              .link              "Std.Http.Method.link"
  , mk "LOCK"              .lock              "Std.Http.Method.lock"
  , mk "MERGE"             .merge             "Std.Http.Method.merge"
  , mk "MKACTIVITY"        .mkactivity        "Std.Http.Method.mkactivity"
  , mk "MKCALENDAR"        .mkcalendar        "Std.Http.Method.mkcalendar"
  , mk "MKCOL"             .mkcol             "Std.Http.Method.mkcol"
  , mk "MKREDIRECTREF"     .mkredirectref     "Std.Http.Method.mkredirectref"
  , mk "MKWORKSPACE"       .mkworkspace       "Std.Http.Method.mkworkspace"
  , mk "MOVE"              .move              "Std.Http.Method.move"
  , mk "OPTIONS"           .options           "Std.Http.Method.options"
  , mk "ORDERPATCH"        .orderpatch        "Std.Http.Method.orderpatch"
  , mk "POST"              .post              "Std.Http.Method.post"
  , mk "PUT"               .put               "Std.Http.Method.put"
  , mk "PATCH"             .patch             "Std.Http.Method.patch"
  , mk "PRI"               .pri               "Std.Http.Method.pri"
  , mk "PROPFIND"          .propfind          "Std.Http.Method.propfind"
  , mk "PROPPATCH"         .proppatch         "Std.Http.Method.proppatch"
  , mk "REBIND"            .rebind            "Std.Http.Method.rebind"
  , mk "REPORT"            .report            "Std.Http.Method.report"
  , mk "UNBIND"            .unbind            "Std.Http.Method.unbind"
  , mk "UNCHECKOUT"        .uncheckout        "Std.Http.Method.uncheckout"
  , mk "UNLINK"            .unlink            "Std.Http.Method.unlink"
  , mk "UNLOCK"            .unlock            "Std.Http.Method.unlock"
  , mk "UPDATEREDIRECTREF" .updateredirectref "Std.Http.Method.updateredirectref"
  , mk "UPDATE"            .update            "Std.Http.Method.update"
  , mk "VERSION-CONTROL"   .versionControl    "Std.Http.Method.versionControl"
  ]

inductive MethodTok where | meth deriving DecidableEq, Repr
instance : TokenName MethodTok where tokenName | .meth => "HTTP method"
def MethodPayload : MethodTok → Type | .meth => Method

def methodOnlyLexer : StagedLexer ByteArray MethodTok MethodPayload :=
  methodRules .meth

def methodOnlyGrammar : Hoas [] SAct MethodTok MethodPayload Method :=
  tok (Payload := MethodPayload) .meth

compile_prefix_parser parseMethodPrefix (methodOnlyLexer, methodOnlyGrammar)

-- ---------------------------------------------------------------------------
-- 2. Zero-Copy Request-Target & Header-Line Decoders
-- ---------------------------------------------------------------------------

/-- Zero-copy origin-form `RequestTarget` decoder over `ByteSpan` (handles
    `/seg1/seg2?k1=v1&k2=v2` directly with AVX2 `scanUntil1`, falling back to
    `Std.Http.URI.Parser.parseRequestTarget` for rare authority/absolute forms). -/
def decodeRequestTarget (span : Lasp.Runtime.ByteSpan) : Option RequestTarget :=
  let bs := span.bs
  let len := bs.usize
  let stop := if span.stop <= len then span.stop else len
  have hStop : stop <= len := by
    dsimp [stop]
    split
    · assumption
    · exact USize.le_refl _
  let start := span.start
  if h0 : start < stop then
    have hlt0 : start < len := USize.lt_of_lt_of_le h0 hStop
    let b0 := Lasp.Runtime.getByte bs len rfl start hlt0
    if b0 == 47 then -- '/' : origin-form fast path
      let qPos := Lasp.Runtime.scanUntil1 bs len rfl start 63
      let pathEnd := if qPos < stop then qPos else stop
      match parseOriginPath bs len rfl (start + 1) pathEnd #[] with
      | none => none
      | some segs =>
        let path : URI.Path := { segments := segs, absolute := true }
        if qPos < stop then
          if qPos + 1 >= stop then
            some (.originForm path (some URI.Query.empty))
          else
            match parseOriginQuery bs len rfl (qPos + 1) stop URI.Query.empty with
            | none => none
            | some q => some (.originForm path (some q))
        else
          some (.originForm path none)
    else if b0 == 42 && start + 1 == stop then
      some .asteriskForm
    else
      let raw := bs.extract start.toNat stop.toNat
      (Std.Http.URI.Parser.parseRequestTarget <* Std.Internal.Parsec.eof).run raw |>.toOption
  else none
where
  parseOriginPath (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
      (pos pathEnd : USize) (acc : Array URI.EncodedSegment) :
      Option (Array URI.EncodedSegment) :=
    if pos >= pathEnd then some acc
    else
      let slashPos := Lasp.Runtime.scanUntil1 bs len hlen pos 47
      let segEnd := if slashPos < pathEnd then slashPos else pathEnd
      let rawSeg := bs.extract pos.toNat segEnd.toNat
      match URI.EncodedSegment.ofByteArray? rawSeg with
      | none => none
      | some seg =>
        let acc' := acc.push seg
        if hAdv : pos <= slashPos ∧ slashPos < pathEnd then
          if slashPos + 1 == pathEnd then
            some (acc'.push URI.EncodedString.empty)
          else
            parseOriginPath bs len hlen (slashPos + 1) pathEnd acc'
        else some acc'
  termination_by pathEnd.toNat - pos.toNat
  decreasing_by
    have hlt := USize.lt_iff_toNat_lt.mp hAdv.2
    have hle := USize.le_iff_toNat_le.mp hAdv.1
    have h1 := Lasp.Runtime.usize_toNat_add_one hAdv.2
    change pathEnd.toNat - (slashPos + 1).toNat < pathEnd.toNat - pos.toNat
    omega

  parseOriginQuery (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
      (pos stop : USize) (acc : URI.Query) : Option URI.Query :=
    if pos >= stop then some acc
    else
      let ampPos := Lasp.Runtime.scanUntil1 bs len hlen pos 38 -- '&'
      let pairEnd := if ampPos < stop then ampPos else stop
      let eqPos := Lasp.Runtime.scanUntil1 bs len hlen pos 61 -- '='
      let accOpt : Option URI.Query :=
        if eqPos < pairEnd then
          let rawKey := bs.extract pos.toNat eqPos.toNat
          let rawVal := bs.extract (eqPos + 1).toNat pairEnd.toNat
          match URI.EncodedQueryParam.ofByteArray? rawKey, URI.EncodedQueryParam.ofByteArray? rawVal with
          | some k, some v => some (acc.insertEncoded k (some v))
          | _, _ => none
        else
          let rawKey := bs.extract pos.toNat pairEnd.toNat
          match URI.EncodedQueryParam.ofByteArray? rawKey with
          | some k => some (acc.insertEncoded k none)
          | none => none
      match accOpt with
      | none => none
      | some acc' =>
        if hAdv : pos <= ampPos ∧ ampPos < stop then
          if ampPos + 1 == stop then
            match URI.EncodedQueryParam.ofByteArray? ByteArray.empty with
            | some k => some (acc'.insertEncoded k none)
            | none => none
          else
            parseOriginQuery bs len hlen (ampPos + 1) stop acc'
        else some acc'
  termination_by stop.toNat - pos.toNat
  decreasing_by
    have hlt := USize.lt_iff_toNat_lt.mp hAdv.2
    have hle := USize.le_iff_toNat_le.mp hAdv.1
    have h1 := Lasp.Runtime.usize_toNat_add_one hAdv.2
    change stop.toNat - (ampPos + 1).toNat < stop.toNat - pos.toNat
    omega

/-- Trim trailing SP (32) and HTAB (9) bytes from `bs[lo..hi)`. -/
@[inline] private def trimTrailingOws (bs : ByteArray) (len : USize) (hlen : len = bs.usize)
    (lo hi : USize) : USize :=
  if h1 : lo < hi then
    let prev := hi - 1
    if h2 : prev < len then
      let b := Lasp.Runtime.getByte bs len hlen prev h2
      if b == 32 || b == 9 then trimTrailingOws bs len hlen lo prev
      else hi
    else hi
  else lo
termination_by hi.toNat - lo.toNat
decreasing_by
  have hlt := USize.lt_iff_toNat_lt.mp h1
  have h1v : (1 : USize).toNat = 1 := by
    cases System.Platform.numBits_eq <;> simp_all
  have hle1 : (1 : USize) <= hi := USize.le_iff_toNat_le.mpr (by rw [h1v]; omega)
  have hsub := USize.toNat_sub_of_le hi 1 hle1
  rw [h1v] at hsub
  change (hi - 1).toNat - lo.toNat < hi.toNat - lo.toNat
  omega

/-- Zero-copy HTTP header line decoder (`name ":" OWS value OWS "\r\n"` → `String × String`).
    Splits on `:` via AVX2 `scanUntil1`, trims leading/trailing OWS in `USize`, and allocates
    each `String` once via `lasp_bytes_to_string`. -/
@[inline] def decodeHeaderLine (span : Lasp.Runtime.ByteSpan) : String × String :=
  let bs := span.bs
  let len := bs.usize
  let stop := if span.stop <= len then span.stop else len
  let start := if span.start <= stop then span.start else stop
  -- Strip trailing "\r\n"
  let lineEnd := if start + 2 <= stop then stop - 2 else start
  let colonPos := Lasp.Runtime.scanUntil1 bs len rfl start 58
  let nameEnd := if colonPos < lineEnd then colonPos else lineEnd
  let name := Lasp.Runtime.sliceToStringUnchecked bs start nameEnd
  let afterColon := if colonPos < lineEnd then colonPos + 1 else lineEnd
  -- Skip leading OWS (HTAB=9, SP=32): base=9, bitmask = (1<<0) | (1<<23) = 8388609
  let rawValStart := Lasp.Runtime.scanWhileBitmask64Fast bs len rfl afterColon 9 9 8388609
  let valStart := if rawValStart <= lineEnd then rawValStart else lineEnd
  let valEnd := trimTrailingOws bs len rfl valStart lineEnd
  let val := Lasp.Runtime.sliceToStringUnchecked bs valStart valEnd
  (name, val)

-- ---------------------------------------------------------------------------
-- 3. Composable HTTP/1.1 Request-Line Prefix Parser (`compile_prefix_parser`)
-- ---------------------------------------------------------------------------

inductive ReqLineTok where
  | method | targetSp | ver11 | ver10
  deriving DecidableEq, Repr

instance : TokenName ReqLineTok where
  tokenName
    | .method => "HTTP method" | .targetSp => "request-target"
    | .ver11 => "'HTTP/1.1'" | .ver10 => "'HTTP/1.0'"

def ReqLinePayload : ReqLineTok → Type
  | .method   => Method
  | .targetSp => Option RequestTarget
  | .ver11    => Version
  | .ver10    => Version

@[inline] def decodeTargetSp (span : Lasp.Runtime.ByteSpan) : Option RequestTarget :=
  if span.start < span.stop then
    decodeRequestTarget ⟨span.bs, span.start, span.stop - 1⟩
  else none

def reqLineLexer : StagedLexer ByteArray ReqLineTok ReqLinePayload :=
  let targetChar := mkBytes ((ByteSet.range 0x21 0x7E))
  [ string "\r\n"           ==> skip  -- RFC 9112 §2.2 leading empty lines
  ] ++ methodRules .method " " ++
  [ string "HTTP/1.1\r\n"   ==> emitConst .ver11 (const% (Version.v11 : Version))
  , string "HTTP/1.0\r\n"   ==> emitConst .ver10 (const% (Version.v10 : Version))
  , plus targetChar ++ᵣ byte 32 ==> emitWithSpan .targetSp (act% decodeTargetSp)
  ]

@[inline] def mkReqHeadOpt (p : (Method × Option RequestTarget) × Version) : Option Request.Head :=
  match p.1.2 with
  | some uri => some { method := p.1.1, version := p.2, uri := uri, headers := .empty }
  | none => none

def reqLineGrammar : Hoas [] SAct ReqLineTok ReqLinePayload (Option Request.Head) :=
  let t (x : ReqLineTok) : Hoas [] SAct ReqLineTok ReqLinePayload (ReqLinePayload x) := tok x
  (act% mkReqHeadOpt) <$$>
    seq (seq (t .method) (t .targetSp)) (alt (t .ver11) (t .ver10))

compile_prefix_parser parseRequestLineRaw (reqLineLexer, reqLineGrammar)

/-- Drop-in prefix parser for `Std.Http.Protocol.H1.parseRequestLine`. -/
@[inline] def parseRequestLine (bs : ByteArray) (startPos : USize := 0) :
    Except String (Request.Head × USize) :=
  match parseRequestLineRaw bs startPos with
  | .ok (some head, pos) => .ok (head, pos)
  | .ok (none, _) => .error "invalid request target"
  | .error e => .error (Lasp.ParseError.pretty bs e)

-- ---------------------------------------------------------------------------
-- 4. Composable HTTP/1.1 Headers Prefix Parser (`compile_prefix_parser`)
-- ---------------------------------------------------------------------------

inductive HdrTok where
  | hdrLine | endCrlf
  deriving DecidableEq, Repr

instance : TokenName HdrTok where
  tokenName | .hdrLine => "header-line" | .endCrlf => "CRLF"

def HdrPayload : HdrTok → Type
  | .hdrLine => String × String
  | .endCrlf => Unit

def headersLexer : StagedLexer ByteArray HdrTok HdrPayload :=
  let tcharSet :=
    ByteSet.ofString "!#$%&'*+-.^_`|~"
      |>.union (ByteSet.range 48 57)
      |>.union (ByteSet.range 65 90)
      |>.union (ByteSet.range 97 122)
  let fieldContentSet :=
    ByteSet.ofString " \t" |>.union (ByteSet.range 0x21 0x7E)
  let hdrLineRe :=
    plus (mkBytes tcharSet) ++ᵣ byte 58 ++ᵣ mkStar (mkBytes fieldContentSet) ++ᵣ string "\r\n"
  [ hdrLineRe     ==> emitWithSpan .hdrLine (act% decodeHeaderLine)
  , string "\r\n" ==> emit .endCrlf
  ]

@[inline] def emptyHdrs : Array (String × String) := #[]
@[inline] def pushHdr (p : Array (String × String) × (String × String)) : Array (String × String) :=
  p.1.push p.2

def headersGrammar : Hoas [] SAct HdrTok HdrPayload (Array (String × String)) :=
  let t (x : HdrTok) : Hoas [] SAct HdrTok HdrPayload (HdrPayload x) := tok x
  alt
    (t .endCrlf $>> const% emptyHdrs)
    (foldL1 (act% pushHdr)
      ((act% (fun (h : String × String) => (Array.mkEmpty 8).push h)) <$$> t .hdrLine)
      (t .hdrLine)
    <<* t .endCrlf)

compile_prefix_parser parseHeadersRaw (headersLexer, headersGrammar)

/-- Composed HTTP/1.1 request head parser (`request-line` + all headers up to `\r\n\r\n`),
    returning `(Request.Head, headers, bodyStartOffset)` without consuming the HTTP body. -/
@[inline] def parseHttpHead (bs : ByteArray) (startPos : USize := 0) :
    Except String (Request.Head × Array (String × String) × USize) :=
  match parseRequestLine bs startPos with
  | .error e => .error e
  | .ok (head, pos1) =>
    match parseHeadersRaw bs pos1 with
    | .error e => .error (Lasp.ParseError.pretty bs e)
    | .ok (hdrs, pos2) => .ok (head, hdrs, pos2)

-- ---------------------------------------------------------------------------
-- 5. Standalone Origin-Form Request Target Parser (`Std.Http.RequestTarget`)
-- ---------------------------------------------------------------------------

inductive OriginTok where
  | originTarget
  deriving DecidableEq, Repr

instance : TokenName OriginTok where
  tokenName | .originTarget => "origin-form request target"

def OriginPayload : OriginTok → Type
  | .originTarget => Option RequestTarget

def originTargetLexer : StagedLexer ByteArray OriginTok OriginPayload :=
  -- pchar / "/" / "?" (strict RFC 3986 origin-form starting with '/')
  let targetChar :=
    ByteSet.ofString "-._~!$&'()*+,;=:@/?%"
      |>.union (ByteSet.range 48 57)
      |>.union (ByteSet.range 65 90)
      |>.union (ByteSet.range 97 122)
  [ byte 47 ++ᵣ mkStar (mkBytes targetChar) ==> emitWithSpan .originTarget (act% decodeRequestTarget) ]

def originTargetGrammar : Hoas [] SAct OriginTok OriginPayload (Option RequestTarget) :=
  tok (Payload := OriginPayload) .originTarget

compile_parser parseOriginTargetRaw (originTargetLexer, originTargetGrammar)

/-- Drop-in replacement for `Std.Http.RequestTarget.parse?` on origin-form targets. -/
@[inline] def parseOriginTargetBytes (bs : ByteArray) : Option RequestTarget :=
  match parseOriginTargetRaw bs with
  | .ok opt => opt
  | .error _ => none

@[inline] def parseOriginTarget (s : String) : Option RequestTarget :=
  parseOriginTargetBytes s.toUTF8

end LaspBenchLib.StdHttpPoc
