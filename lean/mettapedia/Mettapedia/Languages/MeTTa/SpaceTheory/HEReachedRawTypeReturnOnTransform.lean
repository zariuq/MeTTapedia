module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReachedRawTypeReturn
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine

@[expose] public section

/-!
# The reached late argument diagnostic on Transform

Start at the second operand reached after the exposed scope exit. The
independent cast accounts for the fresh type family. The earlier argument,
function assembly, and final publication are actual saved continuations of
the shared machine: they do not discard this dependent diagnostic or invoke
the function with an error-shaped argument packet.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRawTypeReturnOnTransform

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open HEReachedRawTypeCycle (call space)
open HEReachedRawTypeReturn (reachedSecond laterDiagnostic badReply the_late_error_is_a_completed_cast_in_scope
  TailExit tail_exit_projects_the_demand)
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (WorldConfiguration Continuation WorldStackRel)
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels)
open Mettapedia.Machines.ProgressObservation (observePath)

def noNative : Spec.Eval.GroundedDispatch where
  executable := fun _ => False
  outcome := fun _ _ _ => False

def environment : WorldEnvironment Space Unit :=
  .readOnly ⟨fun _ => .int 0, fun _ => .int 0, fun _ _ _ _ _ => False⟩ noNative scopedLookup

def operand : Entry.Value := .symbol "b"
def diagnostic : Result := (.ofAtom laterDiagnostic, Frame.empty)

def reported : Result := publishResult .ready call (readResult .ready diagnostic)

def initialAt (demand : Atom) : WorldConfiguration Space Unit :=
  ⟨(), space, .work (.arguments [] [] [(operand,demand)] Frame.empty),
    [.argumentTail (.symbol "a"), .functionAssemble (.symbol "weave"), .calls [] [] Atom.atomType, .publish call], []⟩

def initial : WorldConfiguration Space Unit := initialAt reachedSecond

private theorem entry_is_a_cast :
    Entry.Rel Policy.ready.reentry (Frame.empty.read .ready operand).status
      (Frame.empty.read .ready operand).erase reachedSecond .cast := by
  simp only [Frame.read_empty, operand, Policy.ready, Entry.Value.status, Entry.Value.erase]
  refine .cast (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.symbol "b") (by decide)
    (.inl ⟨"b", rfl⟩) ?_
  intro impossible
  cases impossible

private theorem cast_step : Stateful.AtomRel environment space () [] [] operand reachedSecond Frame.empty
    [diagnostic] () (policy := .ready) := by
  refine .cast (raw := badReply) entry_is_a_cast ?_ ?_
  · have checked := the_late_error_is_a_completed_cast_in_scope
      (invocationTypeScope [] [] (.symbol "b") reachedSecond Bindings.empty) (by decide +kernel)
    simp only [Frame.read_empty, operand, Entry.Value.erase]
    simp only [environment, WorldEnvironment.readOnly, scopedLookup, Frame.empty, Policy.ready, id]
    have raw : TypeMatchingPolicy.raw.Rel = Spec.Type.TypeMatchRel := by
      funext expected actual before after
      rfl
    rw [raw]
    exact checked
  · refine .cons ⟨by simp [rawResult, diagnostic, Frame.empty], .same _, ?_⟩ .nil
    cbv

private theorem diagnostic_is_an_error : IsErrorRel diagnostic.1.erase := by
  simp only [diagnostic, Entry.Value.erase_ofAtom, laterDiagnostic, mkError, Atom.error, IsErrorRel]
  exact ⟨_,rfl⟩

private theorem argument_steps : Stateful.ArgumentsRel environment space () [] [] [(operand,reachedSecond)]
    Frame.empty [diagnostic] () (policy := .ready) := by
  refine .cons ?_ (.stopped ?_ .nil)
  · simpa only [argumentScope, List.flatMap_nil, List.nil_append] using cast_step
  · exact ⟨.inr diagnostic_is_an_error, by
      intro impossible
      simp only [diagnostic, Entry.Value.erase_ofAtom, laterDiagnostic, mkError, Atom.error, operand, Entry.Value.erase] at impossible
      cases impossible⟩

private theorem error_stays_outside_the_success_packet :
    argumentPrepend (.symbol "a") diagnostic = diagnostic ∧
    functionAssemble (.symbol "weave") diagnostic = diagnostic := by
  constructor <;> cbv

private theorem scoped_stack : WorldStackRel environment .ready space () initial.stack [diagnostic] [reported] () := by
  have arg : Continuation.WorldApplies environment .ready space () (.argumentTail (.symbol "a"))
      [diagnostic] [diagnostic] () := by
    simpa only [List.map_singleton, error_stays_outside_the_success_packet.1] using
      (Continuation.WorldApplies.argumentTail (environment := environment) (policy := .ready)
        (label := space) (world := ()) (.symbol "a") [diagnostic])
  have assemble : Continuation.WorldApplies environment .ready space () (.functionAssemble (.symbol "weave"))
      [diagnostic] [diagnostic] () := by
    simpa only [List.map_singleton, error_stays_outside_the_success_packet.2] using
      (Continuation.WorldApplies.functionAssemble (environment := environment) (policy := .ready)
        (label := space) (world := ()) (.symbol "weave") [diagnostic])
  have invokes : Continuation.WorldApplies environment .ready space () (.calls [] [] Atom.atomType)
      [diagnostic] [diagnostic] () := by
    apply Continuation.WorldApplies.calls
    exact .cons (.error diagnostic_is_an_error) .nil
  have failure : SuccessPriorityRel (fun row : Result => isErrorAtom row.1.erase)
      ([diagnostic].map (readResult .ready)) ([diagnostic].map (readResult .ready)) := by
    apply SuccessPriorityRel.allErrors
    intro row present
    have same : row = readResult .ready diagnostic := by simpa using present
    subst row
    simp only [readResult, Frame.read_empty, diagnostic, Entry.Value.erase_ofAtom]
    decide +kernel
  exact .cons arg (.cons assemble (.cons invokes (.cons (.publish failure) (.nil _))))

theorem reached_cast_and_saved_stack_have_a_source_run : initial.SourceRel environment .ready [reported] () :=
  ⟨[diagnostic], [reported], (), .work argument_steps, scoped_stack, rfl⟩

def machine := heWorldMachine environment.view environment.services environment.dispatch
  environment.lookup Policy.ready space environment.arguments

theorem the_late_bad_type_is_published_on_transform :
    ∃ (start last : Fired machine) (path : Quiver.Path start last),
      Represents start (toWorldConfig initial) ∧
      Cell.control (.returning []) 0 ∈ labels Prod.fst last.present ∧
      observePath (publication machine) path = [reported] ∧
      (observePath (publication machine) path).map rawResult = badReply := by
  obtain ⟨start, represented⟩ := exists_represents (toWorldConfig initial)
  obtain ⟨last, path, terminal, observed, _⟩ :=
    (he_world_completed_ordered_iff (policy := Policy.ready) environment represented [reported] ()).mp
      reached_cast_and_saved_stack_have_a_source_run
  have emitted : observePath (publication machine) path = [reported] := observed
  refine ⟨start, last, path, represented, terminal, emitted, ?_⟩
  rw [emitted]
  cbv

theorem the_demand_from_scope_exit_publishes_the_late_diagnostic
    {value : Entry.Value} {retained : RawBindingScopeExit.Frame} (exit : TailExit value retained) :
    retained = [] ∧ ∃ demand, value.erase = .expression [demand, Atom.atomType] ∧
      ∃ (start last : Fired machine) (path : Quiver.Path start last),
        Represents start (toWorldConfig (initialAt demand)) ∧
        Cell.control (.returning []) 0 ∈ labels Prod.fst last.present ∧
        observePath (publication machine) path = [reported] ∧
        (observePath (publication machine) path).map rawResult = badReply := by
  obtain ⟨parent, reached⟩ := tail_exit_projects_the_demand exit
  exact ⟨parent, reachedSecond, reached, the_late_bad_type_is_published_on_transform⟩

#print axioms reached_cast_and_saved_stack_have_a_source_run
#print axioms the_late_bad_type_is_published_on_transform
#print axioms the_demand_from_scope_exit_publishes_the_late_diagnostic

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRawTypeReturnOnTransform

end
