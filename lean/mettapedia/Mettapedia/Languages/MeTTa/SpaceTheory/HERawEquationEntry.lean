module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

@[expose] public section

/-!
# From a typed raw return to a materialized call

The final operand supplies a reduced call and its retained classes. A
dependent stop does not invoke a body. Materialization reads the reached
classes without erasing marks; a receiver then selects the space or
host operation appropriate to that input.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (invocationReturnType)
open HERawTypedPreparation (Job ReturnTo Returned requests)

structure Call where
  reduced : Value
  range : Atom
  live : List Atom
  scope : List String
  frame : RawBindingScopeExit.Frame

def Call.assemble (job : Job) (head : Value) (args : List Value) (frame : RawBindingScopeExit.Frame) : Call :=
  ⟨.expression .active (head :: args), invocationReturnType job.signature, job.site.live, job.site.scope, frame⟩

def finalCall (target : ReturnTo) (after : Returned) : Option Call :=
  if target.stops after.value then none else
  match target with
  | .head job => if (requests job).isEmpty then some (.assemble job after.value [] after.frame) else none
  | .operand job head earlier _ [] => some (.assemble job head (earlier.reverse ++ [after.value]) after.frame)
  | .operand _ _ _ _ (_ :: _) => none

theorem last_operand_is_assembled {job : Job} {head : Value} {earlier : List Value}
    {current : HERawTypedPreparation.Request} {after : Returned}
    (clean : (ReturnTo.operand job head earlier current []).stops after.value = false) :
    finalCall (.operand job head earlier current []) after =
      some (.assemble job head (earlier.reverse ++ [after.value]) after.frame) := by
  simp only [finalCall, clean, Bool.false_eq_true, ite_false]

theorem a_dependent_stop_never_invokes (target : ReturnTo) (after : Returned)
    (blocked : target.DependentStop after.value) : finalCall target after = none := by
  simp only [finalCall, (target.stops_exact after.value).mpr blocked, ite_true]

def Call.input (call : Call) : Value := RawBindingReadout.materialize (RawBindingScopeExit.graph call.frame) call.reduced

theorem Call.input_is_local_read (call : Call) :
    RawBindingReadout.Materializes (RawBindingScopeExit.graph call.frame) call.reduced call.input :=
  (RawBindingReadout.materializes_iff ..).mpr rfl

abbrev Result := Value × RawBindingScopeExit.Frame

#print axioms last_operand_is_assembled
#print axioms a_dependent_stop_never_invokes
#print axioms Call.input_is_local_read

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

end
