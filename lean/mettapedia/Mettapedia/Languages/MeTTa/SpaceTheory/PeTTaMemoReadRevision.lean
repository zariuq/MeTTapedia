module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ReadOnlyQueryControls
public import Mettapedia.Languages.MeTTa.PeTTa.EagerDFS
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Read revisions for completed PeTTa queries

A retained query has the evaluator's ordered answers and a certificate of
the spaces it consulted. After checking the call and its theory and registry
revisions, a reader can use the named data revisions or a world revision.
The versioning law relates those stamps to the resolved space observations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaMemoReadRevision

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Machines.VersionedValidation (IsVersioning mem_classFootprint)
open Eval SpaceSemantics Bridges.ReadOnlyQuerySource

inductive DataScope where
  | program
  | named (locations : List Atom)
  | world

def DataScope.classOf (scope : DataScope) (location : Atom) : Option Atom :=
  match scope with
  | .world => none
  | _ => some location

def DataScope.counters : DataScope → List (Option Atom)
  | .program => []
  | .named locations => locations.map some
  | .world => [none]

def DataScope.key (scope : DataScope) (version : Option Atom → Nat) : List Nat :=
  scope.counters.map version

theorem DataScope.key_agrees (scope : DataScope) {first last : Option Atom → Nat}
    (same : scope.key first = scope.key last) {counter : Option Atom} (inside : counter ∈ scope.counters) :
    first counter = last counter :=
  List.map_inj_left.mp same counter inside

/-- Every stamp gathered in a quiet world window is the stamp at its close,
even when the individual space guards open at different cuts. -/
theorem DataScope.key_at_window_close (scope : DataScope) {steps : Nat}
    {version : Cut steps → Option Atom → Nat} {world : Cut steps → Unit → Nat}
    (law : IsVersioning version (fun _ => ()) world)
    {first last : Cut steps} (sample : Option Atom → Cut steps)
    (within : ∀ counter ∈ scope.counters, first ≤ sample counter ∧ sample counter ≤ last)
    (quiet : world first () = world last ()) :
    scope.key (fun counter => version (sample counter) counter) = scope.key (version last) := by
  apply List.map_inj_left.mpr
  intro counter inside
  obtain ⟨afterStart, beforeClose⟩ := within counter inside
  apply law.same_of_stamps counter beforeClose
  intro region member
  rw [mem_classFootprint.mp member]
  have monotone := law.stamp_mono ()
  apply le_antisymm (monotone beforeClose)
  exact quiet.symm.le.trans (monotone afterStart)

def readAt (state : Effects.State) (location : Atom) : Option (List Atom) :=
  Effects.readHandle location >>= state.read

theorem returns_of_current_data_key {steps : Nat} {program : Program} {caller : Subst} {source : Atom}
    (compiled : Certified program caller source) (scope : DataScope) (history : Cut steps → Effects.State)
    {version : Cut steps → Option Atom → Nat}
    (law : IsVersioning (readAt ∘ history) scope.classOf version)
    {entered current : Cut steps} (later : entered ≤ current)
    (valid : Valid compiled.reads (history entered))
    (covered : ∀ read ∈ compiled.reads, scope.classOf read.1 ∈ scope.counters)
    (same : scope.key (version entered) = scope.key (version current)) :
    Returns program caller (history current) source (history current) compiled.values := by
  apply compiled.returns
  intro read member
  have unchanged := law.same_of_stamps read.1 later (fun counter belongs => by
    rw [mem_classFootprint.mp belongs]
    exact scope.key_agrees same (covered read member))
  exact unchanged.symm.trans (valid read member)

/-- The world revision covers every dependency of an admitted read-only
producer. An unchanged revision licenses replay of the entire answer list. -/
theorem returns_of_current_world_epoch {steps : Nat} {program : Program}
    {caller : Subst} {source : Atom} (compiled : Certified program caller source)
    (history : Cut steps → Effects.State) {version : Cut steps → Option Atom → Nat}
    (law : IsVersioning (readAt ∘ history) DataScope.world.classOf version)
    {entered current : Cut steps} (later : entered ≤ current)
    (valid : Valid compiled.reads (history entered))
    (quiet : version entered none = version current none) :
    Returns program caller (history current) source (history current) compiled.values := by
  apply returns_of_current_data_key compiled .world history law later valid
  · intro read _
    simp [DataScope.classOf, DataScope.counters]
  · simp [DataScope.key, DataScope.counters, quiet]

/-- Storage pressure drops an entire completed entry. The evaluator's
ordered publication is the original list, including duplicate occurrences. -/
def retain? {program : Program} {caller : Subst} {source : Atom}
    (limit : Nat) (complete : Option (Certified program caller source)) : Option (List Atom) := do
  let certified ← complete
  if certified.values.length ≤ limit then some certified.values else none

theorem retained_returns_whole {program : Program} {caller : Subst} {source : Atom}
    {complete : Option (Certified program caller source)} {limit : Nat} {answers : List Atom}
    (retained : retain? limit complete = some answers) :
    ∃ certified, complete = some certified ∧
      ∀ state, Valid certified.reads state → Returns program caller state source state answers := by
  cases complete with
  | none => simp [retain?] at retained
  | some certified =>
    by_cases fits : certified.values.length ≤ limit
    · have exactAnswers : certified.values = answers := by simpa [retain?, fits] using retained
      exact ⟨certified, rfl, fun state valid => exactAnswers ▸ certified.returns state valid⟩
    · simp [retain?, fits] at retained

theorem no_completion_to_retain {program : Program} {caller : Subst} {source : Atom} (limit : Nat) :
    retain? (program := program) (caller := caller) (source := source) limit none = none := rfl

open Bridges.ReadOnlyQueryExtraction.Controls in
theorem counted_query_read_covered :
    ∀ read ∈ prepared.normalize.reads,
      (DataScope.named [.symbol "&self"]).classOf read.1 ∈
        (DataScope.named [.symbol "&self"]).counters := by
  suffices prepared.normalize.reads = [(.symbol "&self", rows)] by
    simp [this, DataScope.classOf, DataScope.counters]
  decide +kernel

open Bridges.ReadOnlyQueryExtraction.Controls in
def twoSpaceQuery : Atom :=
  app "match" [.symbol "&self", app "r" [.var "x", .var "y"],
    app "match" [.symbol "&tails", app "s" [.var "y", .var "z"],
      app "triple" [.var "x", .var "y", .var "z"]]]

open Bridges.ReadOnlyQueryExtraction.Controls in
def twoSpaceState : Effects.State := { state with namedSpaces := [("&tails", rows)] }

open Bridges.ReadOnlyQueryExtraction.Controls in
def preparedTwoSpace : Certified program [] twoSpaceQuery :=
  (Bridges.ReadOnlyQueryExtraction.prepare 12 program [] twoSpaceState twoSpaceQuery).get (by decide +kernel)

def twoSpaceScope : DataScope := .named [.symbol "&self", .symbol "&tails"]

open Bridges.ReadOnlyQueryExtraction.Controls in
theorem two_space_query_reads_both_and_keeps_answer_order :
    preparedTwoSpace.normalize.reads = [(.symbol "&self", rows), (.symbol "&tails", rows)] ∧
      preparedTwoSpace.values = answers := by
  decide +kernel

theorem unrelated_revision_keeps_two_space_key :
    twoSpaceScope.key (fun counter => if counter = some (.symbol "&outside") then 1 else 0) =
      twoSpaceScope.key (fun _ => 0) := by
  decide +kernel

open Bridges.ReadOnlyQueryExtraction.Controls in
theorem a_missing_space_stamp_can_reuse_a_wrong_bag :
    let updated := { twoSpaceState with namedSpaces := [("&tails", [app "s" [integer 1, integer 2]])] }
    let leftOnly := DataScope.named [.symbol "&self"]
    let next := fun counter : Option Atom => if counter = some (.symbol "&tails") then 1 else 0
    leftOnly.key next = leftOnly.key (fun _ => 0) ∧
      twoSpaceScope.key next ≠ twoSpaceScope.key (fun _ => 0) ∧
      (Bridges.ReadOnlyQueryExtraction.prepare 12 program [] updated twoSpaceQuery).map (·.values) =
        some [app "triple" [integer 0, integer 1, integer 2], app "triple" [integer 0, integer 1, integer 2]] ∧
      preparedTwoSpace.values = answers := by
  decide +kernel

open Bridges.ReadOnlyQueryExtraction.Controls in
def nestedQuery : Certified program [] wrapped :=
  (Bridges.ReadOnlyQueryExtraction.prepare 12 program [] state wrapped).get (by decide +kernel)

open Bridges.ReadOnlyQueryExtraction.Controls in
theorem nested_query_retains_duplicates_in_order :
    retain? 4 (some nestedQuery) = some answers := by decide +kernel

theorem nested_query_over_budget_has_no_entry :
    retain? 3 (some nestedQuery) = none := by decide +kernel

#print axioms returns_of_current_data_key
#print axioms DataScope.key_at_window_close
#print axioms retained_returns_whole
#print axioms counted_query_read_covered
#print axioms two_space_query_reads_both_and_keeps_answer_order
#print axioms unrelated_revision_keeps_two_space_key
#print axioms a_missing_space_stamp_can_reuse_a_wrong_bag
#print axioms nested_query_retains_duplicates_in_order
#print axioms nested_query_over_budget_has_no_entry

namespace ReplayObservation

open EagerDFS.Destination

def nextOutput {Context : Type} (theory : SpaceSemantics.Program) (cursor : Cursor Context) :
    Option (List Atom) :=
  (observed ((machine .relational theory).run 1 cursor).2).map (fun reached => reached.1.output)

/-- A computed operand at its print operation adds the reached value to the
observable log before proceeding to match the producer's destination. -/
theorem binder_print_emits {Context : Type} (theory : SpaceSemantics.Program)
    (cursor : Cursor Context) (argument destination : Atom) (older : List Goal)
    (reached : cursor.control.goals = .invoke "println!" [argument] destination :: older)
    {environment : Environment} (resolved : resolve cursor.control.bindings = some environment) :
    nextOutput theory cursor = some (cursor.world.output ++ [read environment argument]) := by
  let next := {cursor with
    world := {cursor.world with output := cursor.world.output ++ [read environment argument]}
    control := replace cursor.control (.equate (Effects.boolean true) destination :: older)}
  have step : (machine .relational theory).step cursor = some (.silent next) := by
    simp [machine, reached, resolved, next]
  unfold nextOutput
  rw [(machine .relational theory).run_succ_silent (fuel := 0) step]
  rfl

/-- Serving an admitted completed value performs its ordinary receiver
constraint without extending the log. This is the literal-binding control. -/
theorem bound_answer_keeps_log {Context : Type} (theory : SpaceSemantics.Program)
    (cursor : Cursor Context) (answer receiver : Atom) (older : List Goal)
    (reached : cursor.control.goals = .equate answer receiver :: older)
    (after : Equations)
    (accepted : Refinement cursor.control.bindings answer receiver (some after)) :
    nextOutput theory cursor = some cursor.world.output := by
  have step := (return_square .relational theory cursor answer receiver older reached after).mp accepted
  unfold nextOutput
  rw [(machine .relational theory).run_succ_silent (fuel := 0) step]
  rfl

theorem computed_binder_replay_loses_observation {Context : Type} (theory : SpaceSemantics.Program)
    (source replay : Cursor Context) (argument destination answer receiver : Atom) (older : List Goal)
    (sourceReached : source.control.goals = .invoke "println!" [argument] destination :: older)
    (replayReached : replay.control.goals = .equate answer receiver :: older)
    {environment : Environment} (resolved : resolve source.control.bindings = some environment)
    (after : Equations)
    (accepted : Refinement replay.control.bindings answer receiver (some after))
    (same : source.world.output = replay.world.output) :
    nextOutput theory source ≠ nextOutput theory replay := by
  rw [binder_print_emits theory source argument destination older sourceReached resolved,
    bound_answer_keeps_log theory replay answer receiver older replayReached after accepted, ← same]
  intro equal
  have sizes := congrArg List.length (Option.some.inj equal)
  simp at sizes

#print axioms binder_print_emits
#print axioms bound_answer_keeps_log
#print axioms computed_binder_replay_loses_observation

end ReplayObservation

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaMemoReadRevision
