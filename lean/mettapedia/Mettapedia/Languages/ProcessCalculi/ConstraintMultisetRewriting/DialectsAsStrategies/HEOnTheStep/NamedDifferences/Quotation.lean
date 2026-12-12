module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine
public import Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings
public import Mettapedia.Languages.MeTTa.HE.Eval
public import Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls
public import Mettapedia.Languages.MeTTa.HE.RetainedNativeDispatchControls
public import Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.NamedDifferences.Basics
import all Mettapedia.Languages.MeTTa.HE.Eval
import all Mettapedia.Languages.MeTTa.HE.TypeCheck
import all Mettapedia.Languages.MeTTa.PeTTa.Unifying
import all Mettapedia.Languages.MeTTa.PeTTa.Streaming
import all Init.Data.Repr

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep

namespace NamedDifferences

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.HE (Space GroundedDispatch evalAtom Bindings)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings

/-! ## Authored quotation, code recovery and evaluation -/

section Quotation

open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls (World environment services)
open Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls.Quotation
  (quote unquote contextQuery contextQuery_closed libraryWorld prepared_quote unquote_context_space unquote_marker
    quoteCaller openQuote callerPair open_quote_retains_frame
    releaseCaller openRelease open_unquote_executes
    demandInput demandOutcome reachedByDemand authored_caller_demand)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Result Policy)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed.Stateful (CallRel)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration Control Continuation)
open Mettapedia.Languages.MeTTa.HE.RecursiveExecution.Contextual.Stateful (source_to_finished)

set_option quotPrecheck false in
local notation "prepared" =>
  (fun (label : Bool) (call expected : Atom) =>
    (show WorldConfiguration Bool World from
      ⟨libraryWorld, label, .work (.call [] [] (Entry.Value.ofAtom call) expected Frame.empty), [], []⟩))

local notation "stores" => (Store World (Control Bool) Continuation Result)

private theorem source_finishes_on_the_step {initial : WorldConfiguration Bool World}
    {answers : List Result} {after : World} {first : stores}
    (source : initial.SourceRel environment .unmarked answers after)
    (represented : Represents first (toWorldConfig initial)) :
    ∃ last : stores,
      Relation.ReflTransGen
        (StoreStep (heWorldMachine environment.view environment.services environment.dispatch
          environment.lookup .unmarked initial.context environment.arguments)) first last ∧
      Represents last (toWorldConfig ⟨after,initial.context,.returning [],[],answers⟩) :=
  he_world_source_prefix environment.arguments represented (source_to_finished source)

private theorem prepared_fires {label : Bool} {call expected : Atom} {answer : Result}
    (source : CallRel environment label libraryWorld [] [] (Entry.Value.ofAtom call) expected Frame.empty
      [answer] libraryWorld) :
    ∃ first last : stores, Represents first (toWorldConfig (prepared label call expected)) ∧
      Relation.ReflTransGen
        (StoreStep (heWorldMachine environment.view environment.services environment.dispatch
          environment.lookup .unmarked label environment.arguments)) first last ∧
      Represents last (toWorldConfig ⟨libraryWorld,label,.returning [],[],[answer]⟩) := by
  have evaluated : (prepared label call expected).SourceRel environment .unmarked [answer] libraryWorld :=
    ⟨_, _, _, .work source, .nil _, rfl⟩
  obtain ⟨first, here⟩ := exists_represents (toWorldConfig (prepared label call expected))
  obtain ⟨last, path, there⟩ := source_finishes_on_the_step evaluated here
  exact ⟨first, last, here, path, there⟩

/-- Authored unquote reaches the actual context operation, rather than exporting an inert
copy of the expression. Its independent source derivation lifts through publication. -/
theorem unquote_context_on_the_step (label : Bool) :
    ∃ first last : stores, ∃ frame : Frame,
      Represents first (toWorldConfig (prepared label (unquote contextQuery) Atom.undefinedType)) ∧
      Relation.ReflTransGen
        (StoreStep (heWorldMachine environment.view environment.services environment.dispatch
          environment.lookup .unmarked label environment.arguments)) first last ∧
      Represents last (toWorldConfig ⟨libraryWorld,label,.returning [],[],
        [(.grounded (services.contextPayload label), frame)]⟩) := by
  obtain ⟨frame, source⟩ := unquote_context_space label
  obtain ⟨first, last, here, path, there⟩ := prepared_fires source
  exact ⟨first, last, frame, here, path, there⟩

/-- On the same code, quote publishes the wrapper instead of a handle. -/
theorem quote_context_on_the_step (label : Bool) :
    ∃ first last : stores, ∃ frame : Frame,
      Represents first (toWorldConfig (prepared label (quote contextQuery) Atom.atomType)) ∧
      Relation.ReflTransGen
        (StoreStep (heWorldMachine environment.view environment.services environment.dispatch
          environment.lookup .unmarked label environment.arguments)) first last ∧
      Represents last (toWorldConfig ⟨libraryWorld,label,.returning [],[],
        [(Entry.Value.ofAtom (quote contextQuery), frame)]⟩) := by
  obtain ⟨frame, _, source⟩ := prepared_quote label contextQuery rfl contextQuery_closed
  obtain ⟨first, last, here, path, there⟩ := prepared_fires source
  exact ⟨first, last, frame, here, path, there⟩

set_option quotPrecheck false in
local notation "openQuoteEntry" =>
  (fun label : Bool => (show WorldConfiguration Bool World from
    ⟨libraryWorld,label,.work (.atom [] [] (Entry.Value.ofAtom openQuote) Atom.undefinedType quoteCaller),[],[]⟩))

/-- The open source input reaches completion on the step with the original caller's
binding and a distinct fresh rule binding. No prepared-call premise is used. -/
theorem open_quote_on_the_step (label : Bool) {first : stores}
    (represented : Represents first (toWorldConfig (openQuoteEntry label))) :
    ∃ last : stores, ∃ frame : Frame,
      Relation.ReflTransGen
        (StoreStep (heWorldMachine environment.view environment.services environment.dispatch
          environment.lookup .unmarked label environment.arguments)) first last ∧
      Represents last (toWorldConfig ⟨libraryWorld,label,.returning [],[],
        [(Entry.Value.ofAtom (quote callerPair), frame)]⟩) ∧
      (frame.read .unmarked (.var "atom")).erase = .symbol "prior" ∧
      (frame.read .unmarked (.var "quote#local")).erase = callerPair := by
  obtain ⟨frame, _, source, saved, localBinding⟩ := open_quote_retains_frame label
  have completed : (openQuoteEntry label).SourceRel environment .unmarked
      [(Entry.Value.ofAtom (quote callerPair), frame)] libraryWorld :=
    ⟨_, _, _, .work source, .nil _, rfl⟩
  obtain ⟨last, path, readout⟩ := source_finishes_on_the_step completed represented
  exact ⟨last, frame, path, readout, saved, localBinding⟩

set_option quotPrecheck false in
local notation "openReleaseEntry" =>
  (fun label : Bool => (show WorldConfiguration Bool World from
    ⟨libraryWorld,label,.work (.atom [] [] (Entry.Value.ofAtom openRelease) Atom.undefinedType releaseCaller),[],[]⟩))

/-- The open nested source term starts before the inner quote is evaluated. Its lifted
run publishes the handle, keeps the caller's code and records distinct rule bindings. -/
theorem open_unquote_on_the_step (label : Bool) {first : stores}
    (represented : Represents first (toWorldConfig (openReleaseEntry label))) :
    ∃ last : stores, ∃ frame : Frame,
      Relation.ReflTransGen
        (StoreStep (heWorldMachine environment.view environment.services environment.dispatch
          environment.lookup .unmarked label environment.arguments)) first last ∧
      Represents last (toWorldConfig ⟨libraryWorld,label,.returning [],[],
        [(.grounded (services.contextPayload label), frame)]⟩) ∧
      frame.bindings =
        (releaseCaller.bindings.assign "quote#local" contextQuery).assign "release#local" contextQuery ∧
      (frame.read .unmarked (.var "atom")).erase = contextQuery := by
  obtain ⟨frame, source, bindings, savedCode⟩ := open_unquote_executes label
  have completed : (openReleaseEntry label).SourceRel environment .unmarked
      [(.grounded (services.contextPayload label), frame)] libraryWorld :=
    ⟨_, _, _, .work source, .nil _, rfl⟩
  obtain ⟨last, path, readout⟩ := source_finishes_on_the_step completed represented
  exact ⟨last, frame, path, readout, bindings, savedCode⟩

def authoredDemandEntry (release label : Bool) : WorldConfiguration Bool World :=
  ⟨libraryWorld, label, .work (.atom [] [] (demandInput release) Atom.undefinedType Frame.empty), [], []⟩

/-- The actual outer syntax lifts through type selection, operand work
and publication, preserving the world reached by the declared demand. -/
theorem authored_demand_on_the_step (release label : Bool) {first : stores}
    (represented : Represents first (toWorldConfig (authoredDemandEntry release label))) :
    ∃ last : stores, ∃ frame : Frame,
      Relation.ReflTransGen
        (StoreStep (heWorldMachine environment.view environment.services environment.dispatch
          environment.lookup .unmarked label environment.arguments)) first last ∧
      Represents last (toWorldConfig ⟨reachedByDemand release label, label, .returning [], [],
        [(demandOutcome release, frame)]⟩) := by
  obtain ⟨frame, source⟩ := authored_caller_demand release label
  have completed : (authoredDemandEntry release label).SourceRel environment .unmarked
      [(demandOutcome release, frame)] (reachedByDemand release label) :=
    ⟨_, _, _, .work source, .nil _, rfl⟩
  obtain ⟨last, path, readout⟩ := source_finishes_on_the_step completed represented
  exact ⟨last, frame, path, readout⟩

/-- The same spelling does not denote a common operation: the prepared HE source rule restores
its original call on the marker, while PeTTa's streaming profile strips `quote` and leaves
the now-unrecognized `unquote` call as data. -/
theorem marker_dialects_separate :
    (∃ output : Frame,
      CallRel environment false libraryWorld [] [] (Entry.Value.ofAtom (unquote Atom.notReducible))
        Atom.undefinedType Frame.empty [(Entry.Value.ofAtom (unquote Atom.notReducible), output)]
        libraryWorld) ∧
    Streaming.values (Streaming.advance noProgram 40
      (Streaming.enter { state := Effects.empty } (unquote Atom.notReducible))) =
      [.expression [.symbol "unquote", Atom.notReducible]] ∧
    unquote Atom.notReducible ≠ .expression [.symbol "unquote", Atom.notReducible] := by
  obtain ⟨output, _, source⟩ := unquote_marker false
  exact ⟨⟨output, source⟩, by decide +kernel, by decide +kernel⟩

end Quotation


end NamedDifferences

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
