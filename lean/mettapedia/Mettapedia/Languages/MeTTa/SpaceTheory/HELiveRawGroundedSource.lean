module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

@[expose] public section

/-!
# The ordinary HE grounded producer

The grounded operator receives the arguments of the materialized
application. It does not receive the caller's continuation, its binding
frame, or its expected return type. Optional class patches belong to
the producer's ordered word. Materialization of the result and its
function test belong to the caller, after renewal.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval (NativeBindingMode NativeValueProvenance)
open Spec.Eval.Entry (Value Status)
open Spec.Eval.Completed (WorldEnvironment)
open HERawEquationEntry (Call)
open HELiveRawReturns (Session)
open HELiveRawBodies (Environment)

abbrev ExecuteBindings (Context World : Type) :=
  Context → World → GroundedValue → List Value → PrimitiveReply → World → Prop

variable {Context World Parent : Type}

def onArguments (execute : ExecuteBindings Context World) : Production Context World :=
  fun label world subject reply reached =>
    ∃ (status : Status) (operator : GroundedValue) (args : List Value),
      subject = .expression status (.grounded operator :: args) ∧ execute label world operator args reply reached

def emissionDispatch (dispatch : Spec.Eval.GroundedDispatch) : Spec.Eval.GroundedDispatch :=
  {dispatch with bindingMode := fun _ _ => .materialized, valueProvenance := fun _ _ => .emitted}

def installExecution (base : Environment Context World) (execute : ExecuteBindings Context World) : Environment Context World :=
  {base with dispatch := emissionDispatch base.dispatch, produceGrounded := onArguments execute}

theorem source_entry_exact (env : WorldEnvironment Context World) (execute : ExecuteBindings Context World)
    (profile : RawBindingReconciliation.Profile) (label : Context) (before : World)
    (call : Call) (bounds : Nat) (mode : NativeBindingMode) (provenance : NativeValueProvenance)
    (answer : Outcome) (reached : World) :
    Enter {env with dispatch := emissionDispatch env.dispatch} (onArguments execute) profile
      label before call bounds mode provenance answer reached ↔
      env.services.scopedGroundedCall = none ∧ mode = .materialized ∧ provenance = .emitted ∧
      ∃ (status : Status) (operator : GroundedValue) (arguments : List Value) (reply : PrimitiveReply),
        call.input = .expression status (.grounded operator :: arguments) ∧
        env.dispatch.executable (.grounded operator) ∧ execute label before operator arguments reply reached ∧
        capture profile call.input call.frame bounds reply = some answer := by
  constructor
  · intro entered
    obtain ⟨op,arguments,reply,operandShape,enabled,materialized,emitted,produced,completed⟩ := entered.primitive
    obtain ⟨status,grounded,args,shape,executed⟩ := produced
    have erased : call.input.erase = .expression (.grounded grounded :: args.map Value.erase) := by
      rw [shape]
      simp only [Value.erase,List.map_cons]
    have same := (List.cons.inj (Atom.expression.inj (operandShape.symm.trans erased))).1
    refine ⟨entered.authorized,materialized,emitted,status,grounded,args,reply,shape,?_ ,executed,completed⟩
    rw [← same]
    exact enabled
  · rintro ⟨authorized,rfl,rfl,status,operator,arguments,reply,shape,enabled,executed,completed⟩
    refine ⟨authorized,operator,arguments.map Value.erase,reply,?_,enabled,rfl,rfl,?_,completed⟩
    · rw [shape]
      simp only [Value.erase,List.map_cons]
    · exact ⟨status,operator,arguments,shape,executed⟩

theorem reached_source_entry_exact (base : Environment Context World) (execute : ExecuteBindings Context World)
    (before : Session World Parent) (label : Context) (call : Call) (bounds : Nat)
    (mode : NativeBindingMode) (provenance : NativeValueProvenance) (answer : Outcome) (reached : World) :
    (installExecution base execute).groundedAt before label call bounds mode provenance answer reached ↔
      base.services.scopedGroundedCall = none ∧ mode = .materialized ∧ provenance = .emitted ∧
      ∃ (status : Status) (operator : GroundedValue) (arguments : List Value) (reply : PrimitiveReply),
        call.input = .expression status (.grounded operator :: arguments) ∧
        base.dispatch.executable (.grounded operator) ∧ execute label before.ambient operator arguments reply reached ∧
        capture (base.bindingProfile {before with ambient := reached} label) call.input call.frame bounds reply = some answer :=
  source_entry_exact base.toWorldEnvironment execute _ label before.ambient call bounds mode provenance answer reached

theorem emitted_result_reads_its_reached_frame (occurrence : NativeOccurrence) :
    RawBindingReadout.Materializes (RawBindingScopeExit.graph occurrence.2) occurrence.1
      (readValue .materialized occurrence.2 occurrence.1) :=
  (RawBindingReadout.materializes_iff ..).mpr rfl

#print axioms source_entry_exact
#print axioms reached_source_entry_exact
#print axioms emitted_result_reads_its_reached_frame

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation

end
