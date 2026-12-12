module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationOrbitPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEContinuationSupport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentTraceNames
public import Mettapedia.Languages.MeTTa.HE.EquationFrontierAgreement
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence

/-!
# An equation lookup under a retained name correspondence

Compute the fixed names from the actual state the shared machine will replace, including
its suspended parents. Add the published trace and any externally visible names. These
are fixed by the orbit choice, not added to the query's exclusion set. In particular a
source choice may still share a name with an earlier answer that a local query cannot see.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay

open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (nodes)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval
open Spec.Eval.Completed (Policy Result WorldEnvironment)
open Spec.Eval.Steps (EquationFrontierRel EquationWork)
open EquationOrbitCatalogue (Problem WorkAgrees)
open RecursiveTasks.Contextual (Continuation WorldConfiguration)
open HEFocused (Focus Parent restore)
open HEInvocationEntry (Input Mode Request)
open HECheckedLookupPort (Batch)
open HENativeOnTransform (Presentation)
open HEEquationOrbitPort (problem compile offers nextLeaf)
open HEWorldStepRenaming (configuration renameTrace)
open HEWorldStepRenaming.ContinuationSupport (Agree retainedNames configuration_agrees)
open HEWorldStepRenaming.TraceExtension (traceNames trace_agrees)
open HECoherentTraceNames (Batches Row)
open MachineReports.UpToRenaming (Presents)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule (Publication follow)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

variable {Context World : Type}

def entry (world : World) (scope : Context) (input : Input) (mode : Mode)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result) : Focus Context World :=
  ⟨world, scope, .work (Request.invoke input mode).task, stack, parents, emitted⟩

def nameFence (state : Focus Context World) (past : Trace Result) (visible : List String) : List String :=
  visible ++ retainedNames (restore state) ++ traceNames past

theorem keeps_interface {p : Equiv.Perm String} (state : Focus Context World) (past : Trace Result)
    (visible : List String) (fixed : Fixes (nameFence state past visible) p) :
    Fixes visible p ∧ configuration p (Equiv.refl World) (restore state) = restore state ∧ renameTrace p past = past := by
  have restoreNeutral : configuration (Equiv.refl String) (Equiv.refl World) (restore state) = restore state := by
    cases restore state
    simp [configuration]
  have kept : Agree p (Equiv.refl String) (retainedNames (restore state)) := fun name remembered =>
    fixed name (List.mem_append_left _ (List.mem_append_right _ remembered))
  have pastKept : Agree p (Equiv.refl String) (traceNames past) := fun name published =>
    fixed name (List.mem_append_right _ published)
  refine ⟨fun name exposed => fixed name (List.mem_append_left _ (List.mem_append_left _ exposed)),
    (configuration_agrees (Equiv.refl World) (Equiv.refl World) (restore state) rfl kept).trans restoreNeutral, ?_⟩
  calc
    renameTrace p past = renameTrace (Equiv.refl String) past := trace_agrees _ _ past pastKept
    _ = past := by simp [renameTrace]

/-- Changing the target convention transports every occurrence in the previous
trace, even when source and target used different presentations of a binding frame. -/
theorem postcompose_history (adjust prior : Equiv.Perm String) {source target : Trace Result}
    (linked : Batches prior source target) : Batches (adjust * prior) source (renameTrace adjust target) := by
  change List.Forall₂ (List.Forall₂ (Row (adjust * prior))) source (target.map (List.map (Result.rename adjust)))
  rw [List.forall₂_map_right_iff]
  apply linked.imp
  intro before after batch
  rw [List.forall₂_map_right_iff]
  apply batch.imp
  intro original presented related
  simpa only [Result.rename_comp] using Presents.rename adjust related

theorem keeps_prior_mapping (state : Focus Context World) (past : Trace Result) (visible : List String)
    {adjust prior : Equiv.Perm String} (fixed : Fixes (nameFence state past visible) adjust)
    (source : String) (remembered : prior source ∈ nameFence state past visible) :
    (adjust * prior) source = prior source := fixed _ remembered

def catalogue (env : WorldEnvironment Context World) (world : World) (scope : Context)
    (input : Input) (mode : Mode) (stack : List Continuation) (parents : List (Parent Context))
    (emitted : List Result) (past : Trace Result) (visible : List String) (budget : Nat) :
    Option (List (Batch (env.view world scope) input mode)) :=
  compile (env.view world scope) input mode (nameFence (entry world scope input mode stack parents emitted) past visible) budget

/-- Every covered legal frontier has a representative at the actual condition port. There
is a finite machine schedule that selects it and retains the entire continuation. This is
a publication of the next machine configuration, not a completed answer of the caller.
The result records equality of the selected syntax and agreement of the binding theories. -/
theorem realizes_lookup (env : WorldEnvironment Context World) (policy : Policy) (code : Presentation Context World)
    (world : World) (scope : Context) (input : Input) (mode : Mode)
    (stack : List Continuation) (parents : List (Parent Context)) (emitted : List Result)
    (past : Trace Result) (visible : List String) (budget : Nat)
    {sourcePast : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior sourcePast past)
    {batches : List (Batch (env.view world scope) input mode)}
    (prepared : catalogue env world scope input mode stack parents emitted past visible budget = some batches)
    (allowed : mode.mayInvoke input) (ordinary : NonGroundedCallRel env.dispatch input.value.erase)
    {physical : Store Expr} (wellFormed : physical.WellFormed)
    (shown : Rows.bagOf physical = {HEControlOnTransform.encodeFocus code (entry world scope input mode stack parents emitted)})
    {incoming : Bindings} (agreement : BindingSourceAgreement incoming input.frame.bindings)
    {source : List EquationWork}
    (licensed : EquationFrontierRel (env.view world scope) (mode.protect input.live) input.value.erase incoming source) :
    let original := restore (entry world scope input mode stack parents emitted)
    let service := Rows.answers (FinitePortQueries.portPoints (offers code env policy world scope input mode batches allowed ordinary))
    ∃ p : Equiv.Perm String,
      Fixes (nameFence (entry world scope input mode stack parents emitted) past visible) p ∧
      configuration p (Equiv.refl World) original = original ∧ Batches (p * prior) sourcePast past ∧
      ∃ batch ∈ batches, List.Forall₂ WorkAgrees (source.map (EquationWork.rename p)) batch.val ∧
        ∃ reached : Store Expr,
          Fires Rows.matcher service HEControlOnTransform.rules physical reached ∧
          Rows.bagOf reached = {(HEControlOnTransform.encodeFocus code
            ⟨world, scope, nextLeaf input mode batch.val, stack, parents, emitted⟩)} ∧
          ∃ choices fuel, ∀ supply, fuel ≤ supply →
            let packet := follow (FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules)
              supply (fun _ => true) choices (.run 1 physical)
            packet.rest = .run 0 reached ∧ packet.todo = [] ∧ packet.effects.map Publication.after = [reached] := by
  let entered := entry world scope input mode stack parents emitted
  let fence := nameFence entered past visible
  have compiled : compile (env.view world scope) input mode fence budget = some batches := prepared
  have atRequest : Rows.bagOf physical = {(HEInvocationOnTransform.requestAtom code (.invoke input mode)
      world scope stack parents emitted)} := by
    simpa only [entry, HEControlOnTransform.encode_invocation] using shown
  obtain ⟨perm, fixed, picked, member, agrees, reached, fired, reads⟩ := HEEquationOrbitPort.realizes_query
    code env policy world scope input mode fence budget compiled allowed ordinary stack parents emitted
      wellFormed atRequest (EquationFrontierAgreement.frontier agreement licensed)
  have fixedFence : Fixes fence perm := fun name named => fixed name (by
    simp [Problem.fixedNames, problem, named])
  obtain ⟨_, keepsState, keepsTrace⟩ := keeps_interface entered past visible fixedFence
  have retains := postcompose_history perm prior linked
  rw [keepsTrace] at retains
  refine ⟨perm, fixedFence, keepsState, retains, picked, member, agrees, reached, fired, ?_, ?_⟩
  · rw [reads]
    cases nextLeaf input mode picked.val <;> rfl
  · let service := Rows.answers (FinitePortQueries.portPoints (offers code env policy world scope input mode batches allowed ordinary))
    let path : ExecutionPath (FiringSequence.system Rows.matcher service HEControlOnTransform.rules) physical reached :=
      .cons ⟨fired⟩ (.refl reached)
    obtain ⟨choices, fuel, runs⟩ := FiringSequence.realizes_path_ordinary Rows.matcher service
      HEControlOnTransform.rules path 0
    exact ⟨choices, fuel, fun supply sufficient => runs supply sufficient⟩

#print axioms keeps_interface
#print axioms keeps_prior_mapping
#print axioms postcompose_history
#print axioms realizes_lookup

end Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentEquationReplay
