module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortFunctions
public import Mettapedia.Languages.Lean.Spec.EqualityShapes

/-!
# A level test for the equality recursor

A partial call has no answer. On a full call the graph bound
justifies reading the fourth operand, also when the two proof
arguments differ and neither one is syntactically reflexive.
No typing claim about the fourth operand at the result type
is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel recName)

namespace SortObservation

open ProjectionShapes EqualityShapes

variable {C : Constant} {f : TShape} {u v u' v' : VLevel}

/-- A constant respects the tests under a change of universe
arguments preserving the arity. This is stronger than needed for
conversion of its universe arguments. -/
def Supports (C : Constant) : Prop :=
  ∀ ⦃f c ls⦄, C f c ls → ∀ ⦃ks⦄, List.length ks = ls.length →
    Related f (.const c ls) (.const c ks)

private theorem partial_eq (xs : List Expr) (small : xs.length < 6) :
    Silent ((Expr.const (recName eqName) [v,u]).appN xs) := by
  intro out report
  rw [spine,List.append_nil] at report
  generalize recName eqName = name at report
  cases report
  simp at small
  omega

theorem Related.equality (bound : Returns minor f) :
    Related f (.const (recName eqName) [v,u]) (.const (recName eqName) [v',u']) := by
  apply Related.pending ⟨partial_eq [] (by decide),partial_eq [] (by decide)⟩
  intro α A A' _
  apply Related.pending ⟨partial_eq [A] (by simp),partial_eq [A'] (by simp)⟩
  intro i x x' _
  apply Related.pending ⟨partial_eq [A,x] (by simp),partial_eq [A',x'] (by simp)⟩
  intro p M M' _
  apply Related.pending ⟨partial_eq [A,x,M] (by simp),partial_eq [A',x',M'] (by simp)⟩
  intro r z z' keep
  apply Related.pending ⟨partial_eq [A,x,M,z] (by simp),partial_eq [A',x',M',z'] (by simp)⟩
  intro j y y' _
  apply Related.pending ⟨partial_eq [A,x,M,z,y] (by simp),partial_eq [A',x',M',z',y'] (by simp)⟩
  intro k h h' _
  have low : feed f [α,i,p,r,j,k] ≤ r := bound [α,i,p,r,j,k] rfl
  exact (Related.lower low keep).change (Same.equality v u A x M z y h).symm
    (Same.equality v' u' A' x' M' z' y' h').symm

theorem Supports.withRec (old : Supports C) : Supports (WithRec C) := by
  intro f c ls entry ks length
  cases entry with
  | old _ h => exact old h length
  | recursor graph =>
    rcases ks with _ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩ <;> cases length
    exact Related.equality graph.bound

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
