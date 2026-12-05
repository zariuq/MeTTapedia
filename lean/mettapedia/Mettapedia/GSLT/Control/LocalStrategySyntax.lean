/-! # Source items in an operator-local evaluation strategy -/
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

end Mettapedia.GSLT.Control.LocalStrategy
