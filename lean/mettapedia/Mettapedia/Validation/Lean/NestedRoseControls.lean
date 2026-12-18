module

prelude
public import Init.Notation

/-!
# Nested induction across mutual families, composed containers and parameters

Each example has its own export roots. The proofs use the recursors directly
so conversion must evaluate the generated rules in the exported environment.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.NestedRoseControls

namespace Mutual

mutual
  inductive EvenT where
    | node (children : List OddT)
  inductive OddT where
    | node (children : List EvenT)
end

/-- The two empty forests have different answers. An even node with one
odd child must select the answer for the child's forest. -/
theorem even :
    Eq (@EvenT.rec (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
      (fun _ ih => ih) (fun _ ih => ih)
      false (fun _ _ first _ => first) true (fun _ _ first _ => first)
      (.node (.cons (.node .nil) .nil))) true :=
  Eq.refl true

/-- Starting with the other family reverses the observation. -/
theorem odd :
    Eq (@OddT.rec (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
      (fun _ ih => ih) (fun _ ih => ih)
      false (fun _ _ first _ => first) true (fun _ _ first _ => first)
      (.node (.cons (.node .nil) .nil))) false :=
  Eq.refl false

end Mutual

namespace Composed

inductive T where
  | node (children : List (Option (T × List T)))

/-- The outer list and the list in the second projection have different
empty cases. Computation passes through the option and the product. -/
theorem innerList :
    Eq (@T.rec (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
      (fun _ => Bool) (fun _ => Bool)
      (fun _ ih => ih)
      false (fun _ _ first _ => first)
      false (fun _ child => child)
      (fun _ _ _ second => second)
      true (fun _ _ first _ => first)
      (.node (.cons (.some (.mk (.node .nil) .nil)) .nil))) true :=
  Eq.refl true

end Composed

namespace Uniform

inductive Tm : Nat → Type where
  | leaf (n : Nat) : Tm n
  | node (n : Nat) (children : List (Tm n)) : Tm n

/-- The same parameter occurs in the tree and forest motives. -/
theorem firstLeaf (n : Nat) (rest : List (Tm n)) :
    Eq (@Tm.rec n (fun _ => Bool) (fun _ => Bool)
      false (fun _ ih => ih) true (fun _ _ first _ => first)
      (.node n (.cons (.leaf n) rest))) false :=
  Eq.refl false

end Uniform

end Mettapedia.Validation.Lean.NestedRoseControls
