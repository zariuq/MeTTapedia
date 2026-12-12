module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEListNativeReports
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEListNativeReports
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldTransformRenaming
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldTransformRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldRenamingExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldRenamingExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule

/-!
The modeled port edits a child space silently, reads repeated occurrences, and enters either
of two identities carrying the same context handle. The tests run its finite offers on the
shared machine; the report theorem below uses the independent live source witness.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts.Examples

open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted reports ofTerm)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Trace observe)
open Mettapedia.Languages.MeTTa.HE (Bindings)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Result)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Continuation Task)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FiringSchedule (Select follow)
open FinitePortQueries (portPoints)
open Rows (matcher answers machineSystem)
open HEFocused (Focus NativeRequest Parent)
open HEControlOnTransform (encodeFocus rules)
open MachineReports (single single_wellFormed heStoreShows)
open EvaluationObservations (heView heEmit)
open HEWorldStepRenaming (sourceTheory configuration renameControl)
open HEWorldStepRenaming.Examples (World environment fetch repeatedWorld exchange renameWorld row entered
  native_two_publications renamed_native_keeps_sharing)
open HESnapshotExamples (code)

def request (name op arg : String) : NativeRequest :=
  ⟨[], [], none, .active, .symbol name, .symbol op, .symbol arg, Frame.empty⟩

def readRequest := request "model-store" "read" "ignored"
private def silentPut := request "model-store" "silent-put" "token"
private def unknown := request "unregistered" "silent-put" "token"
def history := [row "already-seen"]
def beforeEdit : World := (fun child => if child then [] else [.symbol "outside"],
  [Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed.Controls.argumentAliasFrame])
private def afterEdit : World := (Function.update beforeEdit.1 true [.symbol "token"], beforeEdit.2)
private def savedParent : List (Parent Bool) := [⟨false, []⟩]

private def driveNative (call : NativeRequest) (world : World) (older : List (Parent Bool))
    (published : List Result) (commands : List Select) :=
  let source := HEListNativeReports.entry call world true older published
  let service := answers (portPoints (nativeOffers code environment fetch .unmarked call world true))
  follow (FiringCursor.ordinary matcher service rules) 512 (fun _ => true) commands
    (.run commands.length (single (encodeFocus code source)))

private def silentEditChecked : Bool :=
  let actual := driveNative silentPut beforeEdit savedParent history [.publish, .publish]
  let expected := encodeFocus code ⟨afterEdit, false, .returning [], [], [], history⟩
  match actual.rest with
  | .run 0 last => actual.todo.isEmpty && actual.effects.length == 2 && last.occurrences.map Prod.snd == [expected]
  | _ => false

#guard silentEditChecked
#guard (driveNative unknown beforeEdit savedParent history [.publish, .publish]).effects.isEmpty
#guard (driveNative unknown beforeEdit savedParent history [.publish, .publish]).todo == [.publish, .publish]

private def twiceChecked (world : World) (name : String) : Bool :=
  let actual := driveNative readRequest world [] [] [.publish, .publish, .publish]
  let expected := encodeFocus code ⟨world, true, .returning [], [], [], [row name, row name]⟩
  match actual.rest with
  | .run 0 last => actual.todo.isEmpty && actual.effects.length == 3 && last.occurrences.map Prod.snd == [expected]
  | _ => false

#guard twiceChecked repeatedWorld "u"
#guard twiceChecked (renameWorld exchange repeatedWorld) "v"

def sharedEnvironment := { environment with services := { environment.services with contextPayload := fun _ => .int 1 } }
def sharedRequest : HEContextEntry.Request := ⟨[], [], none, .active, .evalc (.symbol "f") (.int 1), Frame.empty⟩
def caller : List Continuation := [.tupleTail (.var "kept")]
def openContext : Focus Bool World := ⟨beforeEdit, false, .work sharedRequest.task, caller, [], history⟩
def contextTask : Task := .invocation [] [] none (Frame.empty.read .unmarked (.symbol "f")) Frame.empty
def reachedContext (child : Bool) : Focus Bool World :=
  ⟨beforeEdit, child, .work contextTask, [], [⟨false, caller⟩], history⟩

private def driveContext (children : List Bool) (commands : List Select) :=
  let service := answers (portPoints (contextOffers code sharedEnvironment .unmarked children false sharedRequest))
  follow (FiringCursor.ordinary matcher service rules) 512 (fun _ => true) commands
    (.run 1 (single (encodeFocus code openContext)))

private def selectedContext (child : Bool) (commands : List Select) : Bool :=
  let actual := driveContext [false, true] commands
  match actual.rest with
  | .run 0 last => actual.todo.isEmpty && last.occurrences.map Prod.snd == [encodeFocus code (reachedContext child)]
  | _ => false

#guard selectedContext false [.publish]
#guard selectedContext true [.pass, .publish]
#guard (driveContext [false] [.pass, .publish]).effects.isEmpty
#guard (driveContext [false] [.pass, .publish]).todo == [.publish]

theorem either_identity_with_the_handle_is_a_real_firing (child : Bool) :
    EncodedFiring code (contextOffers code sharedEnvironment .unmarked [false, true] false sharedRequest)
      (single (encodeFocus code openContext)) (reachedContext child) := by
  have covers : CoversChildren sharedEnvironment .unmarked [false, true] sharedRequest := by
    intro _ _ selected _ _
    cases selected <;> simp
  apply (context_fires_iff code sharedEnvironment .unmarked [false, true] sharedRequest covers
    beforeEdit false caller [] history (single_wellFormed _) rfl (reachedContext child)).mpr
  exact (HEContextEntry.step_iff sharedRequest beforeEdit false caller [] history _).mpr ⟨child, rfl, rfl⟩

def reported (world : World) (demand : Demand)
    (result : Mettapedia.GSLT.Contracts.OccurrenceObservers.Result Result demand) : Prop :=
  let start := HEListNativeReports.entry readRequest world true [] []
  let service := portPoints (nativeOffers code environment fetch .unmarked readRequest world true)
  reports (readCompleted (sys := machineSystem service rules) (ofTerm (heStoreShows code) heView)
    (·.finished = true) heEmit (single (encodeFocus code start))) demand result

private theorem report_from_source (world : World) (trace : Trace Result) (demand : Demand)
    (finished : completed (sys := sourceTheory environment .unmarked) heView (·.finished = true) heEmit
      (HEFocused.restore (HEListNativeReports.entry readRequest world true [] [])) trace) :
    reported world demand (observe demand trace) := by
  have sameHost : listEnvironment environment fetch = environment := rfl
  apply (HEListNativeReports.reports_iff code environment fetch .unmarked readRequest world true [] []
    (fun _ impossible => by cases impossible) demand _).mp
  rw [sameHost]
  exact ⟨trace, (HEWorldStepRenaming.source_trace_iff environment .unmarked _ trace).mp finished, rfl⟩

/-- The completed finite-machine reports carry the same name twice, also after applying
one permutation to the real native world. This includes the silent invocation tick. -/
theorem coherent_duplicate_reports (demand : Demand) :
    reported repeatedWorld demand (observe demand [[], [row "u"], [row "u"]]) ∧
      reported (renameWorld exchange repeatedWorld) demand (observe demand [[], [row "v"], [row "v"]]) := by
  constructor
  · exact report_from_source _ _ demand native_two_publications
  · apply report_from_source _ _ demand
    have opened : HEFocused.restore (HEListNativeReports.entry readRequest (renameWorld exchange repeatedWorld) true [] []) =
        configuration exchange (renameWorld exchange) entered := by
      simp [HEListNativeReports.entry, readRequest, request, entered, configuration, renameControl,
        HEFocused.restore, HEFocused.enclose, HEFocused.Leaf.control, NativeRequest.task, Task.rename,
        Frame.rename, Frame.empty, Bindings.empty, Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation.renameBindings,
        Entry.Value.renameEnvironment]
    rw [opened]
    exact renamed_native_keeps_sharing

#print axioms either_identity_with_the_handle_is_a_real_firing
#print axioms coherent_duplicate_reports

end Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts.Examples
