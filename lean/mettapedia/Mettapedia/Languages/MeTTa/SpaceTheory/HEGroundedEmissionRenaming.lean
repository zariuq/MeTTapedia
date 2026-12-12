module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedSource
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawQueryConsumerRenaming
public import Mettapedia.Languages.MeTTa.HE.RawBindingSupportRenaming

/-!
# Coordinates of an ordinary grounded reply

A grounded producer runs on the materialized call. Its reply is
renewed in the reached world: a nonempty patch stays on the left of
the merge with the caller. Renaming changes neither which merge is
issued nor the order of its returned occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open RawBindingReconciliation (Request Reply Profile ProfileRenaming ReadRenaming Transports renameWord renameReply
  ask_transports traverse_transports evaluate evaluate_renamed termSupport_renamed frameSupport_renamed)
open RawBindingScopeExit (Frame renameFrame graph_reads_renamed)
open Spec.Eval (NativeBindingMode)
open Spec.Eval.Entry (Value)
open HERawEquationEntry (Call)
open HELiveRawReturns (Session)
open HELiveRawBodies (Environment)

def renameOccurrence (p : Equiv.Perm String) (one : NativeOccurrence) : NativeOccurrence :=
  (one.1.rename p,renameFrame p one.2)

def renameEmission (p : Equiv.Perm String) (one : Emission) : Emission :=
  (one.1.rename p,one.2.map (renameFrame p))

def PrimitiveReply.rename (p : Equiv.Perm String) : PrimitiveReply → PrimitiveReply
  | .ok word => .ok (word.map (renameEmission p))
  | .runtimeError message => .runtimeError message
  | .noReduce => .noReduce
  | .incorrectArgument => .incorrectArgument

def Outcome.rename (p : Equiv.Perm String) : Outcome → Outcome
  | .terminal value => .terminal (value.rename p)
  | .occurrences word => .occurrences (word.map (renameOccurrence p))

theorem occurrenceSupport_renamed (p : Equiv.Perm String) (one : NativeOccurrence) :
    occurrenceSupport (renameOccurrence p one) = (occurrenceSupport one).map p := by
  simp only [occurrenceSupport,renameOccurrence,termSupport_renamed,frameSupport_renamed,List.map_append]

theorem Outcome.support_renamed (p : Equiv.Perm String) (outcome : Outcome) :
    (outcome.rename p).support = outcome.support.map p := by
  cases outcome with
  | terminal value => exact termSupport_renamed p value
  | occurrences word =>
    simp only [Outcome.rename,Outcome.support,List.flatMap_map,occurrenceSupport_renamed,List.map_flatMap]

theorem renew_transports {p : Equiv.Perm String} {first second : Request → Reply}
    (reads : ReadRenaming p first second) (caller : Frame) (patch : Option Frame) :
    Transports p first second (renameReply p) (renew caller patch)
      (renew (renameFrame p caller) (patch.map (renameFrame p))) := by
  cases patch with
  | none => exact Projects.pure _ (some [caller])
  | some bindings =>
    cases bindings with
    | nil => exact Projects.pure _ (some [caller])
    | cons group rest =>
      cases caller with
      | nil => exact Projects.pure _ (some [group :: rest])
      | cons inherited later => exact ask_transports reads (.merge (group :: rest) (inherited :: later))

theorem prepare_transports {p : Equiv.Perm String} {first second : Request → Reply}
    (reads : ReadRenaming p first second) (caller : Frame) (word : List Emission) :
    Transports p first second (Option.map (List.map (renameOccurrence p))) (prepare caller word)
      (prepare (renameFrame p caller) (word.map (renameEmission p))) := by
  unfold prepare
  apply traverse_transports word (renameEmission p) (renameOccurrence p)
  intro one
  apply (renew_transports reads caller one.2).map
  intro reply
  cases reply with
  | none => rfl
  | some choices =>
    simp only [renameReply,renameWord,renameEmission,renameOccurrence,Option.map_some,List.map_map,Function.comp_def]

theorem capture_renamed {p : Equiv.Perm String} {first second : Profile} (profiles : ProfileRenaming p first second)
    (subject : Value) (caller : Frame) (bounds : Nat) (reply : PrimitiveReply) :
    capture second (subject.rename p) (renameFrame p caller) bounds (reply.rename p) =
      (capture first subject caller bounds reply).map (Outcome.rename p) := by
  cases reply with
  | runtimeError message => simp [capture,PrimitiveReply.rename,Outcome.rename,runtimeFault,Value.rename_expression]
  | noReduce | incorrectArgument =>
    simp [capture,PrimitiveReply.rename,Outcome.rename,Value.rename_ofAtom,Atom.notReducible]
  | ok word =>
    have reads := prepare_transports (evaluate_renamed profiles bounds) caller word
    simp only [capture,PrimitiveReply.rename,← reads.result,Option.map_map,Function.comp_def]
    cases (run (evaluate first bounds) (prepare caller word)).answer with
    | none => rfl
    | some hits =>
      cases hits with
      | nil => simp [completedWord,Outcome.rename,Value.rename_ofAtom,Atom.empty]
      | cons _ _ => rfl

theorem readValue_renamed (p : Equiv.Perm String) (mode : NativeBindingMode) (frame : Frame) (value : Value) :
    readValue mode (renameFrame p frame) (value.rename p) = (readValue mode frame value).rename p := by
  cases mode with
  | raw => rfl
  | materialized => exact RawBindingReadout.materialize_renames_value p (graph_reads_renamed p frame) value

variable {Context World Parent : Type}

/-- Transport the actual renewed reply. Only the producer's execution
law is supplied. Renewal and materialization are part of the source;
the compared profiles are those at the worlds after the callbacks. -/
theorem reached_emission_renamed (base : Environment Context World)
    (execute otherExecute : ExecuteBindings Context World) (p : Equiv.Perm String)
    (first second : Session World Parent) (label otherLabel : Context) (after otherAfter : World) (call : Call)
    (bounds : Nat) {outcome : Outcome}
    (profiles : ProfileRenaming p (base.bindingProfile {first with ambient := after} label)
      (base.bindingProfile {second with ambient := otherAfter} otherLabel))
    (effects : ∀ operator arguments reply, execute label first.ambient operator arguments reply after →
      otherExecute otherLabel second.ambient operator (arguments.map (Value.rename p)) (reply.rename p) otherAfter)
    (served : (installExecution base execute).groundedAt first label call bounds .materialized .emitted outcome after) :
    (installExecution base otherExecute).groundedAt second otherLabel (call.rename p) bounds
      .materialized .emitted (outcome.rename p) otherAfter := by
  obtain ⟨authorized,_,_,status,operator,arguments,reply,shape,enabled,produced,renewed⟩ :=
    (reached_source_entry_exact base execute first label call bounds .materialized .emitted outcome after).mp served
  apply (reached_source_entry_exact base otherExecute second otherLabel (call.rename p) bounds
    .materialized .emitted (outcome.rename p) otherAfter).mpr
  refine ⟨authorized,rfl,rfl,status,operator,arguments.map (Value.rename p),reply.rename p,?_,enabled,
    effects operator arguments reply produced,?_⟩
  · rw [Call.input_renamed,shape]
    simp only [Value.rename_expression,List.map_cons,Value.rename_grounded]
  · rw [Call.input_renamed]
    simpa only [Call.rename,renewed,Option.map_some] using capture_renamed profiles call.input call.frame bounds reply

#print axioms renew_transports
#print axioms capture_renamed
#print axioms readValue_renamed
#print axioms reached_emission_renamed
#print axioms Outcome.support_renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation
