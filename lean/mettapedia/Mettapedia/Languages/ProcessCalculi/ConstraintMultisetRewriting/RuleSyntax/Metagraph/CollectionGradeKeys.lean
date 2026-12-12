module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionGradeGeometry

/-! # Weight addresses for root occurrences and reached collection members

The member coordinate uses the collection's existing slot or class
identifier. The key denotes a weight, not unweighted presence.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted

open Publication CollectionMovement

inductive GradeKey where
  | root (occurrence : Nat)
  | member (port : Address Nat) (key : MemberId)
  deriving DecidableEq

def GradeKey.slot (port : Address Nat) (index : Nat) : GradeKey :=
  .member port (.slot index)

theorem GradeKey.slot_inj {p q : Address Nat} {i j : Nat} :
    GradeKey.slot p i = GradeKey.slot q j ↔ p = q ∧ i = j := by
  simp [GradeKey.slot]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted
