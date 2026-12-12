module

/-! # Source items in an operator-local evaluation strategy -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy

structure HeadTest (Field : Type) where
  field : Field
  head : String
  positive : Bool
  deriving Repr, DecidableEq

inductive Item (Mode Field : Type) where
  | field (key : Field) (subsidiary : Option Mode := none)
  | guarded (test : HeadTest Field) (key : Field) (subsidiary : Option Mode := none)
  | root
  deriving Repr, DecidableEq

inductive Completion where
  | normalForm | declaredValue
  deriving Repr, DecidableEq

abbrev NamedRows := List (String × List (Item String String))

/-- Instructions for constructors without a written word. Field visits are
elaborated from the presentation, so resolved words use only `Item`. -/
inductive FallbackItem where
  | root
  | demanded (retryRoot : Bool)
  deriving DecidableEq, BEq, Repr

end Mettapedia.GSLT.Control.LocalStrategy
