module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConditionalTypes
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodDomainControls

/-!
# A correct conclusion cannot rescue a bad argument

For h : (A : Type) → A → A, the first argument of h fixes the
result even before we inspect the second. An actual proof still has
to have the chosen type. The examples distinguish these two uses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Required.Controls

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open EliminationInversion (empty_regular empty_sort_forallE_false)
open ReadbackTerms (Entered)
open FamilyObservation.Controls (prop one empty arrow identity lower upper empty_type arrow_type id_type)
open Domains.ExampleMethod (laws)

local notation "J" => Revision.Derives Theory.empty 0 _root_.Lean.DefinitionSafety.safe
local notation "R" => Required Theory.empty 0 _root_.Lean.DefinitionSafety.safe

def signature := Expr.forallE one (.forallE (.bvar 0) (.bvar 1))
def scope := [LocalDecl.cdecl signature]
def use (A x : Expr) := Expr.app (.app (.bvar 0) A) x

theorem entered : Entered .introduced 0 Domains.ExampleMethod.names .empty .safe scope :=
  .formed .initial (.forallEDF upper (.forallEDF (.bvar .zeroC) (.bvar (.succ .zeroC))))

theorem forecast (A x : Expr) : R scope (use A x) A := by
  have head : R scope (.bvar 0) signature := .variableAt .zeroC
  have next : R scope (.app (.bvar 0) A) (.forallE A A.lift) := by
    have entry := Required.apply (x := A) (B := .forallE (.bvar 0) (.bvar 1)) head
    simpa [Expr.inst, Expr.instVar, Expr.liftN_zero] using entry
  have h := Required.apply (x := x) next
  simpa [use, Expr.lift, Expr.inst_lift_self] using h

theorem good : J scope (use arrow identity) (use arrow identity) arrow := by
  have head : J scope (.bvar 0) (.bvar 0) signature := .bvar .zeroC
  have next : J scope (.app (.bvar 0) arrow) (.app (.bvar 0) arrow) (.forallE arrow arrow) :=
    .appDF head (arrow_type.weak empty_regular.closed (.cdecl signature))
  exact .appDF next (id_type.weak empty_regular.closed (.cdecl signature))

theorem different : ¬ Path .empty 0 .safe scope prop arrow := empty_sort_forallE_false entered

/-- This witness really is typed, but the result is not a proposition. -/
theorem wrong_result : ¬ J scope (use arrow identity) (use arrow identity) prop :=
  (forecast arrow identity).excludes empty_regular.generation laws.inversion entered
    (fun p => different p.symm) .same

theorem required_input : R scope empty prop :=
  .cast (.product .sort (.variableAt .zeroC))
    (.one (.sortDF (l := .imax (.succ .zero) .zero) (l' := .zero)
      (by decide) trivial Lean4Lean.VLevel.imax_zero))

/-- The expected type agrees with the forecast, yet no type at all
can be assigned to this application. -/
theorem wrong_input :
    R scope (use arrow empty) arrow ∧ ∀ y T, ¬ J scope (use arrow empty) y T := by
  have head : R scope (.bvar 0) signature := .variableAt .zeroC
  have next : R scope (.app (.bvar 0) arrow) (.forallE arrow arrow) := .apply head
  exact ⟨forecast ..,fun _ _ => next.wrong_operand empty_regular.generation laws.inversion
    entered required_input (laws.split entered) different⟩

/-- Even finding the common universe of the two argument types is
impossible here. The first parameter requires a type in Type. -/
theorem wrong_universe (y T : Expr) : ¬ J scope (.app (.bvar 0) empty) y T := by
  have head : R scope (.bvar 0) signature := .variableAt .zeroC
  refine head.different_sorts empty_regular.generation laws.inversion entered
    required_input .sort .sort (laws.split entered) laws.levels ?_
  intro same
  have clash := Lean4Lean.VLevel.equiv_def.mp same []
  simp [Lean4Lean.VLevel.eval] at clash

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Required.Controls
