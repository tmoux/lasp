import Lasp.Action
import Lasp.Ctx
import Lasp.Token
import Lasp.Types

/-!
# Lasp.Grammar

Intrinsically typed de Bruijn context-free grammar AST (`Grammar` / `RecBinds`)
and its type-annotated twin (`AnnGrammar` / `AnnRecBinds`) produced by
`Lasp.Typecheck`.
-/

namespace Lasp

mutual
/-- Intrinsically typed de Bruijn context-free grammar AST. -/
inductive Grammar (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) : List Type → Type → Type 1 where
  | eps    : arr Unit α → Grammar arr Tok Payload ctx α
  | tok    : (t : Tok) → Grammar arr Tok Payload ctx (Payload t)
  | bot    : Grammar arr Tok Payload ctx α
  | map    : arr α β → Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx β
  | seq    : Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx β →
             Grammar arr Tok Payload ctx (α × β)
  | alt    : Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx α →
             Grammar arr Tok Payload ctx α
  | var    : Idx ctx α → Grammar arr Tok Payload ctx α
  | letIn  : Grammar arr Tok Payload ctx α → Grammar arr Tok Payload (α :: ctx) β →
             Grammar arr Tok Payload ctx β
  | label  : String → Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx α
  | foldL  : arr (acc × α) acc → arr Unit acc → Grammar arr Tok Payload ctx α →
             Grammar arr Tok Payload ctx acc
  | foldL1 : arr (acc × α) acc → Grammar arr Tok Payload ctx acc →
             Grammar arr Tok Payload ctx α → Grammar arr Tok Payload ctx acc
  | fixRec : {recs : List Type} →
             RecBinds arr Tok Payload (recs ++ ctx) recs →
             Idx recs α →
             Grammar arr Tok Payload ctx α

/-- Mutually recursive grammar bindings for `fixRec`. -/
inductive RecBinds (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) : List Type → List Type → Type 1 where
  | nil  : RecBinds arr Tok Payload fullCtx []
  | cons : Grammar arr Tok Payload fullCtx α →
           RecBinds arr Tok Payload fullCtx rest →
           RecBinds arr Tok Payload fullCtx (α :: rest)
end

mutual
/-- Type-annotated grammar AST (every node carries its verified `Tp Tok`). -/
inductive AnnGrammar (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) : List Type → Type → Type 1 where
  | eps    : Tp Tok → arr Unit α → AnnGrammar arr Tok Payload ctx α
  | tok    : Tp Tok → (t : Tok) → AnnGrammar arr Tok Payload ctx (Payload t)
  | bot    : Tp Tok → AnnGrammar arr Tok Payload ctx α
  | map    : Tp Tok → arr α β → AnnGrammar arr Tok Payload ctx α →
             AnnGrammar arr Tok Payload ctx β
  | seq    : Tp Tok → AnnGrammar arr Tok Payload ctx α →
             AnnGrammar arr Tok Payload ctx β → AnnGrammar arr Tok Payload ctx (α × β)
  | alt    : Tp Tok → AnnGrammar arr Tok Payload ctx α →
             AnnGrammar arr Tok Payload ctx α → AnnGrammar arr Tok Payload ctx α
  | var    : Tp Tok → Idx ctx α → AnnGrammar arr Tok Payload ctx α
  | letIn  : Tp Tok → AnnGrammar arr Tok Payload ctx α →
             AnnGrammar arr Tok Payload (α :: ctx) β → AnnGrammar arr Tok Payload ctx β
  | label  : Tp Tok → String → AnnGrammar arr Tok Payload ctx α →
             AnnGrammar arr Tok Payload ctx α
  | foldL  : Tp Tok → arr (acc × α) acc → arr Unit acc →
             AnnGrammar arr Tok Payload ctx α → AnnGrammar arr Tok Payload ctx acc
  | foldL1 : Tp Tok → arr (acc × α) acc → AnnGrammar arr Tok Payload ctx acc →
             AnnGrammar arr Tok Payload ctx α → AnnGrammar arr Tok Payload ctx acc
  | fixRec : {recs : List Type} → Tp Tok →
             AnnRecBinds arr Tok Payload (recs ++ ctx) recs →
             Idx recs α →
             AnnGrammar arr Tok Payload ctx α

/-- Mutually recursive type-annotated bindings for `AnnGrammar.fixRec`. -/
inductive AnnRecBinds (arr : Type → Type → Type)
    (Tok : Type) (Payload : Tok → Type) : List Type → List Type → Type 1 where
  | nil  : AnnRecBinds arr Tok Payload fullCtx []
  | cons : AnnGrammar arr Tok Payload fullCtx α →
           AnnRecBinds arr Tok Payload fullCtx rest →
           AnnRecBinds arr Tok Payload fullCtx (α :: rest)
end

namespace AnnGrammar

def tp : AnnGrammar arr Tok Payload ctx α → Tp Tok
  | .eps t _ => t
  | .tok t _ => t
  | .bot t => t
  | .map t _ _ => t
  | .seq t _ _ => t
  | .alt t _ _ => t
  | .var t _ => t
  | .letIn t _ _ => t
  | .label t _ _ => t
  | .foldL t _ _ _ => t
  | .foldL1 t _ _ _ => t
  | .fixRec t _ _ => t

end AnnGrammar

end Lasp
