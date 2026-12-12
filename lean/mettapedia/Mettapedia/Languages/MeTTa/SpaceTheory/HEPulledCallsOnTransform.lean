module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERecursivePullControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine

@[expose] public section

/-!
# Recursive HE declaration and cast reads on Transform

The declaration and cast reads are primitive premises. The resulting work
runs on the existing continuation stack; a nested application does not
receive its completed results as a premise. The published word is read
from the firings, not recovered from their final answer bag.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEPulledCallsOnTransform

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open HERecursivePullControls
open TypeReadSupply (Supply)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval
open Spec.Eval.Completed (CallOffer CallPlanner Frame Policy Result readResult publishResult)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)

def initialConfiguration : WorldConfiguration Unit Supply :=
  ⟨initial, (), .work (.atom parentSite.live parentSite.scope parent parentSite.expected parentSite.caller), [], []⟩

def awaitingChild : WorldConfiguration Unit Supply :=
  ⟨afterWrapperCast, (), .work (.tuple childSite.live childSite.scope [child] childSite.caller), [], []⟩

def machine (profile : CallPlanner Unit Supply) :=
  heWorldMachine environment.view environment.services environment.dispatch environment.lookup
    Policy.ready () environment.arguments (some profile)

/-- The imported overload is also viable, but the local declaration is
chosen. Both casts and both selections have advanced the supply when the
single annotated report is published. -/
theorem nested_plan_and_casts_publish_on_transform :
    ∃ (start last : Fired (machine planner)) (path : Quiver.Path start last),
      Represents start (toWorldConfig initialConfiguration) ∧
      Cell.control (.returning []) 0 ∈ labels Prod.fst last.present ∧
      observePath (publication (machine planner)) path = [reported] ∧
      worldsOf (labels Prod.fst last.present) = {afterChild} := by
  obtain ⟨start, represented⟩ := exists_represents (toWorldConfig initialConfiguration)
  have source : initialConfiguration.SourceRel environment Policy.ready [reported] afterChild
      (planning := some planner) :=
    ⟨[reported], [reported], afterChild, .work nested_plan_runs_in_the_same_source_evaluator, .nil _, rfl⟩
  obtain ⟨last, path, terminal, read, reached⟩ :=
    (he_world_completed_ordered_iff (policy := Policy.ready) environment represented
      [reported] afterChild (some planner)).mp source
  exact ⟨start,last,path,represented,terminal,read,reached⟩

/-- An unavailable child read supplies neither a diagnostic nor a tuple
fallback. Even the empty report cannot be certified by terminating this
same continuation on Transform. -/
theorem unavailable_child_has_no_completed_transform_readout
    {start : Fired (machine (HEPullWorld.planner missingChildReads))}
    (represented : Represents start (toWorldConfig awaitingChild)) (reports : List Result) (final : Supply) :
    ¬ ∃ (last : Fired (machine (HEPullWorld.planner missingChildReads))) (path : Quiver.Path start last),
      Cell.control (.returning []) 0 ∈ labels Prod.fst last.present ∧
      observePath (publication (machine (HEPullWorld.planner missingChildReads))) path = reports ∧
      worldsOf (labels Prod.fst last.present) = {final} := by
  intro completed
  obtain ⟨current,_,childWorld,controlled,_,_⟩ :=
    (he_world_completed_ordered_iff (policy := Policy.ready) environment represented
      reports final (some (HEPullWorld.planner missingChildReads))).mpr completed
  cases controlled with
  | work source => exact unavailable_child_cannot_complete_the_tuple_tail ⟨current,childWorld,source⟩

def diagnostic (tag : String) : Atom := Atom.error parent.erase (.symbol tag)
def rawDiagnostic (tag : String) : Result := (Entry.Value.ofAtom (diagnostic tag), Frame.empty)

def savedDiagnostics : List (CallOffer Frame) :=
  [.diagnostic (diagnostic "BadArgType") Frame.empty,
   .diagnostic (diagnostic "BadArity") Frame.empty,
   .diagnostic (diagnostic "BadArgType") Frame.empty]

def diagnosticState : WorldConfiguration Unit Supply :=
  ⟨initial, (), .work (.offers parentSite savedDiagnostics), [.publish parent.erase], []⟩

def diagnosticWord : List Result :=
  ([rawDiagnostic "BadArgType", rawDiagnostic "BadArity", rawDiagnostic "BadArgType"].map
    (readResult .ready)).map (publishResult .ready parent.erase)

/-- Publication after an all-error offer list keeps its order and its
duplicate occurrences, including when the first and last have equal values. -/
theorem diagnostic_queue_publishes_order_and_multiplicity :
    ∃ (start last : Fired (machine planner)) (path : Quiver.Path start last),
      Represents start (toWorldConfig diagnosticState) ∧
      Cell.control (.returning []) 0 ∈ labels Prod.fst last.present ∧
      observePath (publication (machine planner)) path = diagnosticWord ∧
      diagnosticWord.length = 3 := by
  obtain ⟨start, represented⟩ := exists_represents (toWorldConfig diagnosticState)
  let raw := [rawDiagnostic "BadArgType", rawDiagnostic "BadArity", rawDiagnostic "BadArgType"]
  have queued : Completed.Stateful.CallOffersRel environment () .ready parentSite savedDiagnostics
      initial raw initial (planning := some planner) :=
    .diagnostic (.diagnostic (.diagnostic .nil))
  have priority : SuccessPriorityRel (fun result : Result => isErrorAtom result.1.erase)
      (raw.map (readResult .ready)) (raw.map (readResult .ready)) :=
    .allErrors (by simp [raw, rawDiagnostic, diagnostic, readResult, Atom.error, isErrorAtom])
  have source : diagnosticState.SourceRel environment .ready diagnosticWord initial (planning := some planner) :=
    ⟨raw, diagnosticWord, initial, .work queued, .cons (.publish priority) (.nil _), rfl⟩
  obtain ⟨last, path, terminal, read, _⟩ :=
    (he_world_completed_ordered_iff (policy := Policy.ready) environment represented
      diagnosticWord initial (some planner)).mp source
  exact ⟨start, last, path, represented, terminal, read, rfl⟩

#print axioms nested_plan_and_casts_publish_on_transform
#print axioms unavailable_child_has_no_completed_transform_readout
#print axioms diagnostic_queue_publishes_order_and_multiplicity

end Mettapedia.Languages.MeTTa.SpaceTheory.HEPulledCallsOnTransform

end
