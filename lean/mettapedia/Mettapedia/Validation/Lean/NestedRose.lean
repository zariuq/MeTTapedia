module

prelude
public import Init.Prelude

/-!
# A nested recursor in a closed Lean export

The two motives return booleans. A leaf returns false and an empty forest
returns true. A nonempty forest takes the recursive answer of its first tree.
The type checker must reduce both the tree and forest computation rules.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.NestedRose

inductive Rose where
  | leaf
  | node (children : List Rose)

/-- The auxiliary recursor takes its empty-list branch. -/
theorem empty :
    Eq (@Rose.rec (fun _ => Bool) (fun _ => Bool)
      false (fun _ ih => ih) true (fun _ _ first _ => first)
      (.node List.nil)) true :=
  Eq.refl true

/-- The cons rule calls the tree recursor again on the first child.
The remaining children are arbitrary. -/
theorem firstLeaf (rest : List Rose) :
    Eq (@Rose.rec (fun _ => Bool) (fun _ => Bool)
      false (fun _ ih => ih) true (fun _ _ first _ => first)
      (.node (.cons .leaf rest))) false :=
  Eq.refl false

end Mettapedia.Validation.Lean.NestedRose
