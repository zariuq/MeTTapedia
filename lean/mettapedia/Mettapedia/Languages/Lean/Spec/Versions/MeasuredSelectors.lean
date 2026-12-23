module

public import Mettapedia.Languages.Lean.Spec.Versions.MeasuredNormalForm
public import Mettapedia.Logic.Relation.NormalizationExamples
import all Mettapedia.Logic.Relation.NormalizationExamples

/-!
# Measured executions of the predecessor and jump selectors

The selectors choose different edges. For these programs the structural
evaluator reduces even when the proof of accessibility is opaque. The
comparison with each unbounded selector is a separate equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.RecursorTransport.Normalization.Examples

open Mettapedia.Logic.Relation
open Mettapedia.Logic.Relation.NormalizationExamples

theorem ranked (select : CompleteStepSelector decreases) : Decreases select id :=
  fun _ y _ => y.property

theorem reduction :
    (compute predecessor id (ranked predecessor) 3).normalForm = 0 ∧
    (compute jumpToZero id (ranked jumpToZero) 3).normalForm = 0 := by
  decide +kernel

theorem direct (select : CompleteStepSelector decreases) (n : Nat) :
    (compute select id (ranked select) n).normalForm = 0 := by
  have terminal := (compute select id (ranked select) n).irreducible
  exact Nat.eq_zero_of_not_pos (terminal 0)

theorem port (select : CompleteStepSelector decreases) (n : Nat) :
    (select.normalize n (Nat.lt_wfRel.wf.apply n)).normalForm = 0 :=
  (agree predecessor id (ranked predecessor) decreases_confluent select _ _).trans
    (direct predecessor n)

theorem no_loop_measure (μ : Unit → Nat) : ¬ Decreases selfLoopSelector μ :=
  no_fixed_point selfLoopSelector μ (x := ()) rfl rfl

end Mettapedia.Languages.Lean.Spec.Revision.RecursorTransport.Normalization.Examples
