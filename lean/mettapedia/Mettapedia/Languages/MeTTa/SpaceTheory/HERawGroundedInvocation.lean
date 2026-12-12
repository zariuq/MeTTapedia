module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry
public import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliationReplay
public import Mettapedia.Languages.MeTTa.HE.RawBindingReadoutSupport
public import Mettapedia.Machines.FirstAppearanceOrdinal

@[expose] public section

/-!
# Grounded HE outcomes on reached classes

A primitive returns values with optional class patches. Renewal uses
the same annotated reconciliation as the other raw HE operations.
The patch is on the left. No patch retains the caller's classes;
there is no loop filter at this operation. An open merge cannot
be observed as an empty grounded result.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (NativeBindingMode NativeValueProvenance)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (WorldEnvironment)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.FirstAppearanceOrdinal (remember mem_scan)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open HERawEquationEntry (Call)
open RawBindingScopeExit (Frame graph)
open RawBindingReconciliation (Profile Query Reply Request evaluate ask traverseWord collectWords termSupport frameSupport)
open RawBindingReconciliation.Replay (Ready Extends completed_query_replays completed_query_covered)

abbrev Emission := Value × Option Frame
abbrev NativeOccurrence := Value × Frame

inductive PrimitiveReply where
  | ok (word : List Emission)
  | runtimeError (message : String)
  | noReduce
  | incorrectArgument

/-- Default evaluation executes the already materialized application.
The primitive cannot receive the caller's continuation or return demand. -/
abbrev Production (Context World : Type) := Context → World → Value → PrimitiveReply → World → Prop

def renew (caller : Frame) : Option Frame → Query Reply
  | none | some [] => .pure (some [caller])
  | some patch@(_ :: _) => match caller with
    | [] => .pure (some [patch])
    | _ :: _ => ask (.merge patch caller)

def answerRenewal (read : Request → Reply) (caller : Frame) : Option Frame → Reply
  | none | some [] => some [caller]
  | some patch@(_ :: _) => match caller with
    | [] => some [patch]
    | _ :: _ => read (.merge patch caller)

theorem renewal_answer (read : Request → Reply) (caller : Frame) (patch : Option Frame) :
    (run read (renew caller patch)).answer = answerRenewal read caller patch := by
  cases patch with
  | none => rfl
  | some sent => cases sent <;> cases caller <;> rfl

theorem renewal_ready (caller : Frame) (patch : Option Frame) : Ready (renew caller patch) := by
  cases patch with
  | none => exact .pure _
  | some sent =>
    cases sent with
    | nil => exact .pure _
    | cons _ _ => cases caller with
      | nil => exact .pure _
      | cons _ _ => exact .ask _

def prepareOne (caller : Frame) (one : Emission) : Query (Option (List NativeOccurrence)) :=
  map (Option.map (List.map (one.1, ·))) (renew caller one.2)

def prepare (caller : Frame) (word : List Emission) : Query (Option (List NativeOccurrence)) :=
  traverseWord word (prepareOne caller)

theorem prepared_word (read : Request → Reply) (caller : Frame) (word : List Emission) :
    (run read (prepare caller word)).answer =
      collectWords word (fun one => (answerRenewal read caller one.2).map (List.map (one.1, ·))) := by
  rw [prepare,RawBindingReconciliation.run_traverse_word]
  simp only [prepareOne,run_map,renewal_answer]

theorem prepare_ready (caller : Frame) (word : List Emission) : Ready (prepare caller word) :=
  Ready.traverse word _ (fun one => (renewal_ready caller one.2).map _)

theorem no_patch_keeps_the_caller (value : Value) (caller : Frame) :
    prepareOne caller (value,none) = .pure (some [(value,caller)]) ∧
    prepareOne caller (value,some []) = .pure (some [(value,caller)]) := ⟨rfl,rfl⟩

theorem nonempty_patch_reads_the_left_merge (value : Value) (patch caller : Frame)
    (hasPatch : patch ≠ []) (hasCaller : caller ≠ []) :
    prepareOne caller (value,some patch) =
      map (Option.map (List.map (value, ·))) (ask (.merge patch caller)) := by
  cases patch <;> cases caller <;> simp_all [prepareOne,renew]

inductive Outcome where
  | terminal (value : Value)
  | occurrences (word : List NativeOccurrence)

def occurrenceSupport (one : NativeOccurrence) : List String :=
  termSupport one.1 ++ frameSupport one.2

def Outcome.support : Outcome → List String
  | .terminal value => termSupport value
  | .occurrences word => word.flatMap occurrenceSupport

/-- Record the whole admitted reply before its first continuation can
allocate. Recording a known name changes neither the supply nor a reply;
recording a new one does not consume an allocation counter. -/
def Outcome.reserve (outcome : Outcome) (before : Supply) : Supply :=
  {before with used := outcome.support.foldl remember before.used}

theorem Outcome.mem_reserved (outcome : Outcome) (before : Supply) (name : String) :
    name ∈ (outcome.reserve before).used ↔ name ∈ before.used ∨ name ∈ outcome.support :=
  mem_scan before.used outcome.support name

@[simp] theorem Outcome.reserve_next (outcome : Outcome) (before : Supply) : (outcome.reserve before).next = before.next := rfl

private theorem remember_known (before names : List String) (known : names ⊆ before) :
    names.foldl remember before = before := by
  induction names with
  | nil => rfl
  | cons name tail ih =>
    simp only [List.foldl_cons,remember,ite_eq_left (known List.mem_cons_self)]
    exact ih fun _ member => known (List.mem_cons_of_mem _ member)

theorem Outcome.reserve_known (outcome : Outcome) (before : Supply) (known : outcome.support ⊆ before.used) :
    outcome.reserve before = before := by
  unfold Outcome.reserve
  rw [remember_known before.used outcome.support known]

def completedWord : List NativeOccurrence → Outcome
  | [] => .terminal (.ofAtom Atom.empty)
  | first :: rest => .occurrences (first :: rest)

/-- A fresh diagnostic wraps the materialized application without
rebuilding its marked children. -/
def runtimeFault (subject : Value) (message : String) : Value :=
  .expression .active [.symbol "Error",subject,.symbol message]

theorem runtime_fault_erases (subject : Value) (message : String) :
    (runtimeFault subject message).erase = Atom.error subject.erase (.symbol message) := by
  simp [runtimeFault,Value.erase,Atom.error]

def capture (profile : Profile) (subject : Value) (caller : Frame) (bounds : Nat) : PrimitiveReply → Option Outcome
  | .ok word => ((run (evaluate profile bounds) (prepare caller word)).answer).map completedWord
  | .runtimeError message => some (.terminal (runtimeFault subject message))
  | .noReduce | .incorrectArgument => some (.terminal (.ofAtom Atom.notReducible))

theorem completed_ok_exact (profile : Profile) (subject : Value) (caller : Frame) (bounds : Nat)
    (word : List Emission) (answer : Outcome) :
    capture profile subject caller bounds (.ok word) = some answer ↔
      ∃ reached, collectWords word (fun one =>
        (answerRenewal (evaluate profile bounds) caller one.2).map (List.map (one.1, ·))) = some reached ∧
        completedWord reached = answer := by
  simp only [capture,prepared_word,Option.map_eq_some_iff]

theorem completed_capture_covered {profile : Profile} {subject : Value} {caller : Frame} {bounds : Nat}
    {word : List Emission} {answer : Outcome}
    (read : capture profile subject caller bounds (.ok word) = some answer) :
    RawBindingReconciliation.queryCovered profile bounds (prepare caller word) = true := by
  obtain ⟨_,compiled,_⟩ := Option.map_eq_some_iff.mp read
  exact completed_query_covered profile bounds (prepare_ready caller word) compiled

theorem covered_capture_stable {profile later : Profile} (extension : Extends profile later)
    {subject : Value} {caller : Frame} {bounds : Nat} {outcome : PrimitiveReply} {answer : Outcome}
    (read : capture profile subject caller bounds outcome = some answer) (extra : Nat) :
    capture later subject caller (bounds + extra) outcome = some answer := by
  cases outcome with
  | ok word =>
    obtain ⟨reached,compiled,done⟩ := Option.map_eq_some_iff.mp read
    have same := completed_query_replays extension bounds extra (prepare_ready caller word) compiled
    exact Option.map_eq_some_iff.mpr ⟨reached,(congrArg (·.answer) same).trans compiled,done⟩
  | runtimeError _ | noReduce | incorrectArgument => exact read

def readValue (mode : NativeBindingMode) (frame : Frame) (value : Value) : Value :=
  match mode with
  | .raw => value
  | .materialized => RawBindingReadout.materialize (graph frame) value

theorem readValue_supported (mode : NativeBindingMode) (one : NativeOccurrence) :
    termSupport (readValue mode one.2 one.1) ⊆ occurrenceSupport one := by
  cases mode with
  | raw => exact fun _ found => List.mem_append_left _ found
  | materialized =>
    exact RawBindingReadout.materialize_support (graph one.2) one.1
      (fun name slot look _ present => List.mem_append_right _
        (RawBindingReadout.frame_slots_bounded one.2 name slot look present))
      (fun _ found => List.mem_append_left _ found)

variable {Context World : Type}

/-- The source executes one grounded operator. A separate scoped producer
cannot be replaced silently by the plain read used here. -/
structure Enter (env : WorldEnvironment Context World) (produce : Production Context World)
    (profile : Profile) (label : Context) (world : World) (call : Call) (bounds : Nat)
    (mode : NativeBindingMode) (provenance : NativeValueProvenance) (answer : Outcome) (reached : World) : Prop where
  authorized : env.services.scopedGroundedCall = none
  primitive : ∃ grounded arguments outcome,
    call.input.erase = .expression (.grounded grounded :: arguments) ∧
    env.dispatch.executable (.grounded grounded) ∧
    mode = env.dispatch.bindingMode (.grounded grounded) arguments ∧
    provenance = env.dispatch.valueProvenance (.grounded grounded) arguments ∧
    produce label world call.input outcome reached ∧
    capture profile call.input call.frame bounds outcome = some answer

theorem Enter.host {env : WorldEnvironment Context World} {produce : Production Context World} {profile : Profile}
    {label : Context} {world reached : World} {call : Call} {bounds : Nat} {mode : NativeBindingMode}
    {provenance : NativeValueProvenance} {answer : Outcome}
    (source : Enter env produce profile label world call bounds mode provenance answer reached) :
    Spec.Eval.Minimal.HostCall env.dispatch call.input.erase := by
  obtain ⟨grounded,arguments,_,shaped,executable,_,_,_,_⟩ := source.primitive
  exact ⟨.grounded grounded,arguments,shaped,executable⟩

theorem no_reduce_is_not_empty (profile : Profile) (subject : Value) (caller : Frame) (bounds : Nat) :
    capture profile subject caller bounds .noReduce = some (.terminal (.ofAtom Atom.notReducible)) ∧
    capture profile subject caller bounds .incorrectArgument = some (.terminal (.ofAtom Atom.notReducible)) ∧
    capture profile subject caller bounds (.ok []) = some (.terminal (.ofAtom Atom.empty)) :=
  ⟨rfl,rfl,rfl⟩

#print axioms no_patch_keeps_the_caller
#print axioms nonempty_patch_reads_the_left_merge
#print axioms completed_ok_exact
#print axioms completed_capture_covered
#print axioms runtime_fault_erases
#print axioms covered_capture_stable
#print axioms Enter.host
#print axioms no_reduce_is_not_empty
#print axioms Outcome.mem_reserved
#print axioms Outcome.reserve_known
#print axioms readValue_supported

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation

end
