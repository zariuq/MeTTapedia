module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductCastSeparation

/-!
# A level observer cannot simply be turned into typed readback

For this convertible pair the untyped observer returns two
products. Neither reported domain is well typed at any type in
the original context. The guarded model instead gives no head
observation for either expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst TypePath)

namespace ProductObservation

open EqualityModel (base)
open Equality (one two)
namespace DependentCast

open SortObservation (Report Same)
open NatWeakHead (TypePath)

theorem exposed (d : Expr) :
    Report (term d) [] (.product (d.inst a) (field.lift.inst a 1)) := by
  have move := (Same.equality two one carrier x motive (minor d) y h).apply a
  exact (move _ _).mpr ((Same.beta (fiber x) (.forallE d field.lift) a _ _).mpr .product)

theorem wrong_redex {T : Expr} : ¬ J (redex.inst a) (redex.inst a) T := by
  intro supplied
  have ok := (SortObservation.equality_base.regular EqualityModel.Order.base_history).generation
  have split := (equality 0 registered).split entered
  change J (.app (.lam (fiber x) field) a) (.app (.lam (fiber x) field) a) T at supplied
  obtain ⟨_,_,fn,input,_⟩ := ok.application entered supplied
  obtain ⟨_,shape,path⟩ := (ok.recover entered fn).1
  cases shape with
  | lambda => exact wrong_fibre ((split path).1.symm.cast input)

theorem disconnected : ¬ TypePath base 0 .safe scope (redex.inst a) (field.inst a) := by
  intro path
  generalize eq : field.inst a = e at path
  cases path with
  | same => cases eq
  | next _ step =>
    subst e
    exact wrong_domain (step.symm.trans step)

theorem separates :
    J (term redex) (term field) (.sort one) ∧
    Report (term redex) [] (.product (redex.inst a) (field.lift.inst a 1)) ∧
    Report (term field) [] (.product (field.inst a) (field.lift.inst a 1)) ∧
    (¬ TypePath base 0 .safe scope (redex.inst a) (field.inst a)) ∧
    (∀ T, (¬ J (redex.inst a) (redex.inst a) T) ∧ (¬ J (field.inst a) (field.inst a) T)) ∧
    ∃ ρ, Pair W interpretation scope ρ Subst.id Subst.id ∧
      Read W interpretation ρ Subst.id (term redex) = silent ∧
      Read W interpretation ρ Subst.id (term field) = silent :=
  ⟨compared,exposed _,exposed _,disconnected,fun _ => ⟨wrong_redex,wrong_domain⟩,guarded_pair.2⟩

end DependentCast

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
