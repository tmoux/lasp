/-!
# Lasp.Error

Structured cold-path parse error diagnostics with UTF-8 line/column
computation, expected token sets, and caret-annotated source snippets.
Zero overhead on the hot parsing path (only computed when parsing fails).
-/

namespace Lasp

inductive ErrorItem where
  | token (name : String)
  | label (desc : String)
  | eof
  deriving BEq, DecidableEq, Repr

instance : ToString ErrorItem where
  toString
    | .token s => s
    | .label s => s
    | .eof => "end of input"

structure ParseError where
  offset   : Nat
  line     : Nat
  column   : Nat
  found    : String
  expected : List ErrorItem
  deriving BEq, DecidableEq, Repr

namespace ParseError

/-- Compute 1-based `(line, column)` and the source line around byte `offset`. -/
def computeLineCol (bs : ByteArray) (offset : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let clamped := min offset bs.size
  let mut line := 1
  let mut lineStart := 0
  let mut i := 0
  while i < clamped do
    if h : i < bs.size then
      if bs[i] == 10 then -- '\n'
        line := line + 1
        lineStart := i + 1
    i := i + 1
  -- Find end of current line
  let mut lineEnd := clamped
  while lineEnd < bs.size do
    if h : lineEnd < bs.size then
      if bs[lineEnd] == 10 || bs[lineEnd] == 13 then
        break
    lineEnd := lineEnd + 1
  let col := (clamped - lineStart) + 1
  return (line, col, lineStart, lineEnd)

/-- Format a cold-path `ParseError` from input bytes, failure offset, and expected items. -/
def make (bs : ByteArray) (offset : Nat) (expected : List ErrorItem) : ParseError :=
  let (line, col, _, _) := computeLineCol bs offset
  let found :=
    if h : offset < bs.size then
      let b := bs[offset]
      if b >= 32 && b < 127 then s!"'{Char.ofNat b.toNat}'"
      else if b == 10 then "'\\n'"
      else if b == 13 then "'\\r'"
      else if b == 9 then "'\\t'"
      else s!"byte 0x{Nat.toDigits 16 b.toNat |> String.ofList}"
    else
      "end of input"
  { offset, line, column := col, found, expected }

/-- Pretty-print a `ParseError` with source line snippet and caret indicator. -/
def pretty (bs : ByteArray) (err : ParseError) (sourceName : String := "<input>") : String :=
  let (_, _, lineStart, lineEnd) := computeLineCol bs err.offset
  let slice := bs.extract lineStart lineEnd
  let lineStr := String.fromUTF8! slice
  let lineNumStr := toString err.line
  let pad := String.ofList (List.replicate lineNumStr.length ' ')
  let caretPad := String.ofList (List.replicate (err.column - 1) ' ')
  let expStr :=
    match err.expected with
    | [] => ""
    | [x] => s!"\nexpecting {x}"
    | xs =>
      let names := xs.map toString
      s!"\nexpecting {String.intercalate ", " names}"
  s!"{sourceName}:{err.line}:{err.column}:\n{pad} |\n{lineNumStr} | {lineStr}\n{pad} | {caretPad}^\nunexpected {err.found}{expStr}"

end ParseError
end Lasp
