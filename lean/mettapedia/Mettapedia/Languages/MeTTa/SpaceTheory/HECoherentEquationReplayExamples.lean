module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationOffers
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationOffers

/-!
A suspended parent can mention a name invisible to the current query. The source
permits the query to share that name. Its finite catalogue must therefore retain the
case, even while its other new representatives avoid every held name.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay.Examples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval
open Spec.Eval.Completed (Frame Result)
open Spec.Eval.Completed.Controls (representedAliasFrame)
open Spec.Eval.Steps (EquationWork)
open Spec.Type.Presentation.TypeSubst (typeVars)
open RecursiveTasks.Contextual (Task)
open HEInvocationEntry (Input Mode)
open HECheckedLookupPort (Batch)
open HEFocused (Parent)
open HECoherentTraceNames (Batches)
open MachineReports.UpToRenaming (Presents)
open HEWorldStepRenaming (renameTrace)
open HEWorldStepRenaming.ContinuationSupport (retainedNames stackNames continuationNames valueNames)
open HEWorldStepRenaming.TraceExtension (traceNames resultNames)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open HESnapshotExamples (World env code)

def initial : World :=
  (fun child => if child then [.expression [.symbol "=", .symbol "choose", .var "stored"]] else [], [])

def input : Input := ⟨[], [], .symbol "choose", representedAliasFrame⟩
def parents : List (Parent Bool) := [⟨false, [.tupleTail (.var "parked")]⟩]
def before : Result := (.var "first-name", Frame.empty)
def published : Result := (.var "seen", Frame.empty)
def history : Trace Result := [[published]]
def prior : Equiv.Perm String := Equiv.swap "first-name" "seen"

private def installed (ancestors : List (Parent Bool)) :=
  catalogue env initial true input (.raw none) [] ancestors [published] history ["public"] 12

private def selected (ancestors : List (Parent Bool)) (name : String) :
    Option (Batch (env.view initial true) input (.raw none)) :=
  (installed ancestors).bind fun alternatives =>
    alternatives.find? fun batch => batch.val.map EquationWork.body == [.var name]

-- This equality case is lost by compiling with only the active invocation and the old trace.
#guard (selected parents "parked").isSome
#guard !(selected [] "parked").isSome

theorem a_name_held_only_by_the_parent_is_fixed (adjust : Equiv.Perm String)
    (fence : Fixes (nameFence (entry initial true input (.raw none) [] parents [published]) history ["public"]) adjust) :
    adjust "parked" = "parked" := by
  let start := HEFocused.restore (entry initial true input (.raw none) [] parents [published])
  have held : "parked" ∈ stackNames start.stack := by
    simp [start, HEFocused.restore, HEFocused.enclose, entry, parents, continuationNames, valueNames, Entry.Value.erase, typeVars]
  have retained : "parked" ∈ retainedNames start :=
    List.mem_append_left _ (List.mem_append_right _ held)
  exact fence _ (List.mem_append_left _ (List.mem_append_right _ retained))

private theorem compatible_prefix : Batches prior [[before]] history := by
  have renamed : Result.rename prior before = published := by
    simp [prior, before, published, Result.rename, Frame.rename, Frame.empty, Bindings.empty,
      Spec.Bindings.ScopeObservation.renameBindings, Entry.Value.renameEnvironment]
  refine .cons (.cons ?_ .nil) .nil
  change Presents (Result.rename prior before) published
  simpa only [renamed] using Presents.refl published

theorem the_new_convention_keeps_an_earlier_nonidentity_mapping (adjust : Equiv.Perm String)
    (fence : Fixes (nameFence (entry initial true input (.raw none) [] parents [published]) history ["public"]) adjust) :
    Batches (adjust * prior) [[before]] history ∧ (adjust * prior) "first-name" = "seen" := by
  obtain ⟨_, _, unchanged⟩ := keeps_interface _ _ _ fence
  have priorImage : prior "first-name" = "seen" := Equiv.swap_apply_left _ _
  have still : "seen" ∈ nameFence (entry initial true input (.raw none) [] parents [published]) history ["public"] := by
    apply List.mem_append_right
    simp [traceNames, history, resultNames, published, Entry.Value.erase, typeVars]
  have preserved := keeps_prior_mapping _ _ _ (prior := prior) fence "first-name" (priorImage.symm ▸ still)
  exact ⟨unchanged ▸ postcompose_history adjust prior compatible_prefix, preserved.trans priorImage⟩

private theorem ordinary : NonGroundedCallRel env.dispatch input.value.erase := by
  simp [NonGroundedCallRel, Minimal.HostCall, Minimal.embeddedInstruction, input, env,
    Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.environment, Entry.Value.erase]

private theorem allowed : (Mode.raw none).mayInvoke input := by
  intro _ impossible
  cases impossible

private def initialStore : Store Expr :=
  ⟨[(0, HEControlOnTransform.encodeFocus code (entry initial true input (.raw none) [] parents [published]))], 1⟩

private def runs (batch : Batch (env.view initial true) input (.raw none)) : Bool :=
  let points := HEEquationOrbitPort.offers code env .unmarked initial true input (.raw none) [batch] allowed ordinary
  let service := Rows.answers (FinitePortQueries.portPoints points)
  let packet := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules)
    256 (fun _ => true) [.publish] (.run 1 initialStore)
  let expected := HEControlOnTransform.encodeFocus code
    ⟨initial, true, HEEquationOrbitPort.nextLeaf input (.raw none) batch.val, [], parents, [published]⟩
  match packet.rest with
  | .run 0 remainder => packet.todo.isEmpty && packet.effects.length == 1 && remainder.occurrences.map Prod.snd == [expected]
  | _ => false

#guard (selected parents "parked").map runs == some true
#guard (selected parents "seen").map runs == some true

private def failedArgument : Result := (.expression .active [.symbol "Error", .symbol "failed"], Frame.empty)

private def argumentBatch (answers : List Result) : Task :=
  .argumentBranches [] [] (.symbol "input") [(.symbol "do-not-evaluate", Atom.undefinedType)] answers

private def applicationStart : Store Expr := ⟨[(0, HEControlOnTransform.encodeFocus code
  ⟨initial, true, .work (argumentBatch [failedArgument]), [], parents, [published]⟩)], 1⟩

private def applicationRun (includeFollowup : Bool) :=
  let first := HEApplicationOffers.offers code env .unmarked (argumentBatch [failedArgument])
  let later := if includeFollowup then HEApplicationOffers.offers code env .unmarked (argumentBatch []) else []
  let service := Rows.answers (FinitePortQueries.portPoints (first ++ later))
  FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules)
    256 (fun _ => true) [.publish, .publish] (.run 2 applicationStart)

private def correctFollowup : Bool :=
  let packet := applicationRun true
  let expected := HEControlOnTransform.encodeFocus code
    ⟨initial, true, .returning [], [.prepend [failedArgument]], parents, [published]⟩
  match packet.rest with
  | .run 0 last => packet.effects.length == 2 && packet.todo.isEmpty && last.occurrences.map Prod.snd == [expected]
  | _ => false

#guard correctFollowup
-- The first offer alone cannot fabricate the next reply or consume its pending command.
#guard (applicationRun false).effects.length == 1 && (applicationRun false).todo == [.publish]

#print axioms a_name_held_only_by_the_parent_is_fixed
#print axioms the_new_convention_keeps_an_earlier_nonidentity_mapping

end Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay.Examples
