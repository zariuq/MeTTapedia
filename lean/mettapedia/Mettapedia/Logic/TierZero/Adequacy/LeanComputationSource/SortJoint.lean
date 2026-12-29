module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortLevels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortNatural
public import Mettapedia.Languages.Lean.Spec.EqualityOrder

/-!
# Level separation in both orders of the two active recursors

The observation relation covers simultaneous natural recursion
and equality transport. The two concrete theories are the actual
admissions in opposite orders, with their own registered equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel)

namespace SortObservation

open EqualityShapes (WithRec naturals)
open EqualityModel
open NatWeakHead
open Revision (Theory)
open ShapeLogRelCore (SafeCtx)

variable {t : Theory} {Γ : List LocalDecl} {U : Nat}

theorem simultaneous (model : ShapeCalculus.Model (WithRec naturals) t)
    (laws : ∀ ⦃d⦄, t.equations d → d = eqIotaEqn ∨ d = natRecZeroEq ∨ d = natRecSuccEq) :
    Sound (WithRec naturals) t := by
  refine ⟨model,Supports.withRec supports_natural,?_⟩
  intro d active
  rcases laws active with rfl | rfl | rfl
  · exact equality_rule
  · exact initial_rule
  · exact step_rule

theorem joint : Sound (WithRec naturals) Order.forward ∧ Sound (WithRec naturals) Order.reverse :=
  ⟨simultaneous Order.joint.1 (fun _ law => Order.law_set.mp law),
   simultaneous Order.joint.2 (fun _ law => Order.law_set.mp (Order.agreement.backward.laws law))⟩

theorem both_orders (ctx : SafeCtx Order.forward U Γ) (l k : VLevel) :
    (TypePath Order.forward U .safe Γ (.sort l) (.sort k) →
      l ≈ k) ∧ (TypePath Order.reverse U .safe Γ (.sort l) (.sort k) → l ≈ k) := by
  refine ⟨joint.1.sorts ctx,joint.2.sorts ?_⟩
  induction ctx with
  | nil => exact .nil
  | cdecl _ h ih => exact .cdecl ih (Order.holds_in_both.mp h)
  | ldecl _ h hv ih =>
    exact .ldecl ih (Order.holds_in_both.mp h) (Order.holds_in_both.mp hv)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
