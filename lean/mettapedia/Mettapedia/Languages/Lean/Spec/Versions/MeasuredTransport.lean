module

public import Mettapedia.Languages.Lean.Spec.Versions.RecursorTransport
public import Mettapedia.Algorithms.WellFoundedServices.MeasuredLoop
public import Mettapedia.Languages.Lean.Recursion.AccessibleNatBrec

/-!
# Transporting a measured program without choosing a graph value

When a natural-number measure exists, structural recursion on a bound
provides the inert recursor directly. Its source comparison needs only
the two unfolding equations. This is separate from the comparison with
an implementation whose construction uses choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.RecursorTransport

open Mettapedia.Order Mettapedia.Algorithms.WellFoundedServices
open Mettapedia.Languages.Lean.Recursion
open AccessibleRecipe (fuel)

universe u v
variable {α : Sort u} {C : α → Sort v}

theorem structural_eq (measure : α → Nat)
    (step : ∀ a, (∀ b, measure b < measure a → C b) → C a)
    (source : ∀ a, C a) (equations : ∀ a, source a = step a (fun b _ => source b)) :
    recMeasure measure step = source := by
  funext a
  exact (InertRecursor.ofMeasure measure).rec_eq_of_fix step source equations
    (accCode_measure measure a)

theorem measured_fix (measure : α → Nat)
    (step : ∀ a, (∀ b, measure b < measure a → C b) → C a) (x : α)
    (h : Acc (fun b a => measure b < measure a) x) :
    recMeasure measure step x = WellFounded.fixF step x h :=
  (recursor_eq_recMeasure measure (byFix _) step x).symm

/-- A proof that a recursive input has a smaller measure, combined
with an explicit bound, eliminates every occurrence of the seed. -/
theorem fuel_eq_structural (measure : α → Nat)
    (step : ∀ a, (∀ b, measure b < measure a → C b) → C a)
    (seed : ∀ a, C a) (depth : Nat) (x : α) (h : measure x < depth) :
    fuel measure step seed depth x = recMeasure measure step x := by
  induction depth generalizing x with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ depth ih =>
    rw [fuel,recMeasure_eq]
    exact congrArg (step x) (funext fun y => funext fun edge =>
      ih y (Nat.lt_of_lt_of_le edge (Nat.le_of_lt_succ h)))

/-- The actual course-of-values recipe is determined by the source
equation, with no reference to a particular implementation of Acc. -/
theorem course {B : Nat → Sort v} (step : ∀ n, @Nat.below B n → B n) :
    recMeasure id (AccessibleNatBrec.recipe step) =
      fun n => Nat.brecOn (motive := B) n step :=
  structural_eq id _ _ (AccessibleNatBrec.source_unfold step)

theorem course_fuel {B : Nat → Sort v} (step : ∀ n, @Nat.below B n → B n)
    (seed : ∀ n, B n) (depth n : Nat) (h : n < depth) :
    fuel id (AccessibleNatBrec.recipe step) seed depth n = Nat.brecOn n step :=
  (fuel_eq_structural id _ seed depth n h).trans (congrFun (course step) n)

open AccessibleRecipe.FuelControls (countRecipe)

theorem sufficient (n : Nat) : fuel id countRecipe (fun _ => 99) (n+1) n = n :=
  (fuel_eq_structural id countRecipe (fun _ => 99) _ _ (Nat.lt_succ_self n)).trans
    (congrFun (structural_eq id countRecipe id AccessibleRecipe.FuelControls.countRecipe_unfold) n)

theorem insufficient :
    fuel id countRecipe (fun _ => 99) 2 3 ≠ fuel id countRecipe (fun _ => 0) 2 3 := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.Revision.RecursorTransport
