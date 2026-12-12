module

public import Mettapedia.Languages.Lean.Declarations.Reading

/-!
# Mutual and nested block reading data

Pure data types representing mutual and registered-list inductive blocks read
from Lean recursors, separated from the `MetaM` readers and `lean_block%`
elaborator in `BlockReader.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Declarations

structure BlockMember where
  tag : Nat
  source : STerm
  reading : Reading
  nested : Bool
  deriving Repr

structure ConstructorOrigin where
  identifier : String
  member : Nat
  source : String
  arguments : List STerm
  deriving Repr

structure BlockRecursor where
  source : String
  resultMember : Nat
  motives : List Nat
  minors : List String
  kRule : Bool
  deriving Repr

structure BlockReading where
  name : String
  members : List BlockMember
  origins : List ConstructorOrigin
  recursors : List BlockRecursor
  deriving Repr

inductive BlockRefusal where
  | family (reason : Refusal)
  | malformedRecursor (name : String)
  | unknownContainer (owner container : String)
  | indexedNestedMember (owner : String)
  | nonUniformParameters (owner : String)
  | unknownMinor (recursor constructor : String)
  deriving Repr

def appliedFamily (family : SFamily) : STerm :=
  family.parameters.foldl (fun term parameter => .app term (.name parameter.name)) (.name family.name)

end Mettapedia.Languages.Lean.Declarations
