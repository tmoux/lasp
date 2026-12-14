/-!
# Lasp.Token

Dependent token representation for `lasp`.
Unlike Haskell's GADT + `GEq`/`GCompare`/`Some` encoding, Lean 4 represents
a token family directly as an index type `Tok : Type` with `[DecidableEq Tok]`
and a payload type function `Payload : Tok → Type`.
-/

namespace Lasp

/-- Constant unit payload for plain enum token types (zero boilerplate). -/
abbrev UnitPayload (Tok : Type) : Tok → Type := fun _ => Unit

/-- A runtime token value is simply a dependent pair `(tag, payload)`. -/
abbrev TokenVal (Tok : Type) (Payload : Tok → Type) := Σ t : Tok, Payload t

/-- Optional human-readable token names for structured error reporting. -/
class TokenName (Tok : Type) where
  tokenName : Tok → String

instance [ToString Tok] : TokenName Tok where
  tokenName := toString

end Lasp
