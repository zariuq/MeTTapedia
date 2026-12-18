module

public import Mettapedia.Languages.Lean.Spec.InductDecl

/-!
# A nested inductive block and its ordinary expansion
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

/-- The specialization of an installed family at the source parameters.
Constructor names are the original ones in temporary constructor order. -/
structure Copy where
  container : Container
  ctors : List Lean.Name

/-- An ordinary mutual declaration and the information needed to restore
its nested meanings. Copies follow the original types in creation order. -/
structure Expansion where
  auxiliary : InductDecl
  copies : List Copy

end Mettapedia.Languages.Lean.Spec.Nested
