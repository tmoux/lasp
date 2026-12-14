import Std.Tactic.BVDecide.LRAT.Parser
import Lean.Meta.Tactic.BVDecide.External
import Lasp

/-!
# LaspBenchLib.StdLratPoc

Drop-in `lasp` replacements for Lean 4's `bv_decide` SAT proof & witness parsers:
1. `Std.Tactic.BVDecide.LRAT.Parser.Text.parseActions`
   (`ByteArray → Except String (Array Std.Tactic.BVDecide.LRAT.IntAction)`)
2. `Lean.Meta.Tactic.BVDecide.External.ModelParser.parse`
   (`ByteArray → Except String (Array (Bool × Nat))`)

Both formats are strictly LL(1) and line-oriented; `lasp` compiles them to zero-backtracking
fused DFAs with unrolled integer parsing and O(1)-stack tail-recursive loops.
-/

namespace LaspBenchLib.StdLratPoc

open Lasp Lasp.Regex Lasp.Lexer Lasp.Hoas
open Std.Tactic.BVDecide.LRAT (IntAction)

-- ---------------------------------------------------------------------------
-- 1. Zero-Copy Signed Integer Helper
-- ---------------------------------------------------------------------------

/-- Parse a negative decimal literal `-[1-9][0-9]*` directly from `ByteSpan`. -/
@[inline] def parseNegInt (span : Lasp.Runtime.ByteSpan) : Int :=
  let bs := span.bs
  let len := bs.usize
  let stop := if span.stop <= len then span.stop else len
  let start := span.start + 1
  Int.neg (Lasp.Runtime.parseAsciiIntFast bs len rfl start stop)

-- ---------------------------------------------------------------------------
-- 2. Text LRAT Proof Parser (`Std.Tactic.BVDecide.LRAT.Parser.Text`)
-- ---------------------------------------------------------------------------

inductive LratTok where
  | posId | negLit | zero | delKw | nl
  deriving DecidableEq, Repr

instance : TokenName LratTok where
  tokenName
    | .posId => "positive-id" | .negLit => "negative-lit"
    | .zero => "'0'" | .delKw => "'d'" | .nl => "newline"

def LratPayload : LratTok → Type
  | .posId  => Int
  | .negLit => Int
  | _       => Unit

def lratLexer : StagedLexer ByteArray LratTok LratPayload :=
  let nlRe := string "\r\n" |ᵣ byte 10
  let commentLine := byte 99 ++ᵣ mkStar (noneOf "\r\n") ++ᵣ nlRe
  let posNum := byteRange 49 57 ++ᵣ mkStar digit
  let negNum := byte 45 ++ᵣ posNum
  [ plus (byte 32) ==> skip
  , commentLine    ==> skip
  , posNum         ==> emitInt .posId
  , negNum         ==> emitWithSpan .negLit (act% parseNegInt)
  , byte 48        ==> emit .zero
  , byte 100       ==> emit .delKw
  , nlRe           ==> emit .nl
  ]

@[inline] def emptyNatArr : Array Nat := #[]
@[inline] def emptyIntArr : Array Int := #[]
@[inline] def emptyResArr : Array (Nat × Array Nat) := #[]
@[inline] def emptyActArr : Array IntAction := #[]

@[inline] def pushPosNat (p : Array Nat × Int) : Array Nat :=
  p.1.push p.2.natAbs

@[inline] def pushLitInt (p : Array Int × Int) : Array Int :=
  p.1.push p.2

@[inline] def mkResItem (p : Int × Array Nat) : Nat × Array Nat :=
  (p.1.natAbs, p.2)

@[inline] def pushResItem (p : Array (Nat × Array Nat) × (Nat × Array Nat)) :
    Array (Nat × Array Nat) :=
  p.1.push p.2

@[inline] def pushAction (p : Array IntAction × IntAction) : Array IntAction :=
  p.1.push p.2

@[inline] def mkDelAction (ids : Array Nat) : IntAction :=
  .del ids

/-- Matches `Std.Tactic.BVDecide.LRAT.Parser.Text.parseRat` action construction exactly. -/
@[inline] def mkRatAction (p : Int × ((Array Int × Array Nat) × Array (Nat × Array Nat))) :
    IntAction :=
  let ident := p.1.natAbs
  let clause := p.2.1.1
  let rupHints := p.2.1.2
  let ratHints := p.2.2
  match clause.size, ratHints.size with
  | 0, 0 => .addEmpty ident rupHints
  | 0, _ => .addEmpty ident rupHints -- unreachable on valid LRAT (checked in post-pass if needed)
  | _, 0 =>
    if rupHints.isEmpty then
      let piv := clause[0]!
      let lit := if piv > 0 then (piv.natAbs, true) else (piv.natAbs, false)
      .addRat ident clause lit #[] #[]
    else
      .addRup ident clause rupHints
  | _, _ =>
    let piv := clause[0]!
    let lit := if piv > 0 then (piv.natAbs, true) else (piv.natAbs, false)
    .addRat ident clause lit rupHints ratHints

@[inline] def mkLineAction (p : Int × (Sum (Array Nat) ((Array Int × Array Nat) × Array (Nat × Array Nat)))) :
    IntAction :=
  match p.2 with
  | .inl delIds => .del delIds
  | .inr ratData => mkRatAction (p.1, ratData)

@[inline] def wrapInl (xs : Array Nat) :
    Sum (Array Nat) ((Array Int × Array Nat) × Array (Nat × Array Nat)) :=
  .inl xs

@[inline] def wrapInr (x : (Array Int × Array Nat) × Array (Nat × Array Nat)) :
    Sum (Array Nat) ((Array Int × Array Nat) × Array (Nat × Array Nat)) :=
  .inr x

@[inline] def singletonIntArr (x : Int) : Array Int :=
  (Array.mkEmpty 4).push x

def lratGrammar : Hoas [] SAct LratTok LratPayload (Array IntAction) :=
  let t (x : LratTok) : Hoas [] SAct LratTok LratPayload (LratPayload x) := tok x
  let idList : Hoas [] SAct LratTok LratPayload (Array Nat) :=
    manyFoldL (act% pushPosNat) (const% emptyNatArr) (t .posId)
  let lit : Hoas [] SAct LratTok LratPayload Int :=
    alt (t .posId) (t .negLit)
  let clause : Hoas [] SAct LratTok LratPayload (Array Int) :=
    alt
      (t .zero $>> const% emptyIntArr)
      (foldL1 (act% pushLitInt) ((act% singletonIntArr) <$$> lit) lit <<* t .zero)
  let resItem : Hoas [] SAct LratTok LratPayload (Nat × Array Nat) :=
    (act% mkResItem) <$$> seq (t .negLit) idList
  let ratHints : Hoas [] SAct LratTok LratPayload (Array (Nat × Array Nat)) :=
    manyFoldL (act% pushResItem) (const% emptyResArr) resItem
  let delRest := (act% wrapInl) <$$> ((t .delKw *>> idList) <<* t .zero)
  let ratRest := (act% wrapInr) <$$> (seq (seq clause idList) ratHints <<* t .zero)
  let action : Hoas [] SAct LratTok LratPayload IntAction :=
    ((act% mkLineAction) <$$> seq (t .posId) (alt delRest ratRest)) <<* t .nl
  manyFoldL (act% pushAction) (const% emptyActArr) action

compile_parser parseLratRaw (lratLexer, lratGrammar)

/-- Drop-in replacement for `Std.Tactic.BVDecide.LRAT.Parser.Text.parseActions.run`. -/
@[inline] def parseLratActions (bs : ByteArray) : Except String (Array IntAction) :=
  match parseLratRaw bs with
  | .ok acts => .ok acts
  | .error e => .error (Lasp.ParseError.pretty bs e)

-- ---------------------------------------------------------------------------
-- 3. SAT Witness Model Parser (`Lean.Meta.Tactic.BVDecide.External.ModelParser`)
-- ---------------------------------------------------------------------------

inductive ModelTok where
  | header | vTok | posLit | negLit | zero | nl
  deriving DecidableEq, Repr

instance : TokenName ModelTok where
  tokenName
    | .header => "'s SATISFIABLE'" | .vTok => "'v'"
    | .posLit => "positive-lit" | .negLit => "negative-lit"
    | .zero => "'0'" | .nl => "newline"

def ModelPayload : ModelTok → Type
  | .posLit => Int
  | .negLit => Int
  | _       => Unit

def modelLexer : StagedLexer ByteArray ModelTok ModelPayload :=
  let nlRe := string "\r\n" |ᵣ byte 10
  let posNum := byteRange 49 57 ++ᵣ mkStar digit
  let negNum := byte 45 ++ᵣ posNum
  [ plus (byte 32)                     ==> skip
  , string "s SATISFIABLE" ++ᵣ nlRe    ==> emit .header
  , byte 118                           ==> emit .vTok
  , posNum                             ==> emitInt .posLit
  , negNum                             ==> emitWithSpan .negLit (act% parseNegInt)
  , byte 48                            ==> emit .zero
  , nlRe                               ==> emit .nl
  ]

@[inline] def emptyModelArr : Array (Bool × Nat) := #[]

/-- Push a positive/negative literal into the single flat `Array (Bool × Nat)`,
    using `0` as a zero-allocation no-op sentinel for line continuation `nl v`. -/
@[inline] def pushModelLit (p : Array (Bool × Nat) × Int) : Array (Bool × Nat) :=
  if p.2 > 0 then p.1.push (true, p.2.natAbs)
  else if p.2 < 0 then p.1.push (false, p.2.natAbs)
  else p.1

def modelGrammar : Hoas [] SAct ModelTok ModelPayload (Array (Bool × Nat)) :=
  let t (x : ModelTok) : Hoas [] SAct ModelTok ModelPayload (ModelPayload x) := tok x
  let step : Hoas [] SAct ModelTok ModelPayload Int :=
    alt (t .posLit)
      (alt (t .negLit)
        ((t .nl *>> t .vTok) $>> const% (0 : Int)))
  t .header *>> t .vTok *>>
    manyFoldL (act% pushModelLit) (const% emptyModelArr) step
    <<* t .zero <<* option (t .nl)

compile_parser parseSatModelRaw (modelLexer, modelGrammar)

/-- Drop-in replacement for `Lean.Meta.Tactic.BVDecide.External.ModelParser.parse.run`. -/
@[inline] def parseSatModel (bs : ByteArray) : Except String (Array (Bool × Nat)) :=
  match parseSatModelRaw bs with
  | .ok m => .ok m
  | .error e => .error (Lasp.ParseError.pretty bs e)

/- Verbatim copy of `Lean.Meta.Tactic.BVDecide.External.ModelParser.parse` (module-private
   in Lean 4.35 `External.lean:43-85`), kept here for exact differential testing & benchmarking. -/
namespace StdModelBaseline
open Std.Internal.Parsec
open Std.Internal.Parsec.ByteArray
open Std.Tactic.BVDecide.LRAT.Parser.Text (skipNewline parseLit)

def parsePartialAssignment : Parser (Bool × (Array (Bool × Nat))) := do
  skipByteChar 'v'
  let idents ← many (attempt wsLit)
  let idents := idents.map (fun i => if i > 0 then (true, i.natAbs) else (false, i.natAbs))
  tryCatch
    (skipString " 0")
    (csuccess := fun _ => pure (true, idents))
    (cerror := fun _ => do
      skipNewline
      return (false, idents))
where
  @[inline] wsLit : Parser Int := do
    skipByteChar ' '
    parseLit

partial def parseLines : Parser (Array (Bool × Nat)) :=
  go #[]
where
  go (acc : Array (Bool × Nat)) : Parser (Array (Bool × Nat)) := do
    let (terminal?, additionalAssignment) ← parsePartialAssignment
    let acc := acc ++ additionalAssignment
    if terminal? then return acc else go acc

def parse : Parser (Array (Bool × Nat)) := do
  skipString "s SATISFIABLE"
  skipNewline
  parseLines
end StdModelBaseline

end LaspBenchLib.StdLratPoc
