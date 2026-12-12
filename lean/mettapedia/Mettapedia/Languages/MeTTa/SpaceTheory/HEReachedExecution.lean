module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.PublicationSelector

/-! Drive the shared Transform cursor with the catalogue of each reached
HE request. Read back only the exact store that was published; a possible
reply alone is not a transition. Refusal to build or select a reply does
not complete a source computation. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedExecution

open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Policy Result)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open HEFocused (Focus restore restore_step)
open HEReachedOffers (Provider Read Destination RecordChoice prepare)
open HEEquationTickets (Book sweep retained)
open HENativeOnTransform (Presentation)
open HEControlOnTransform (encodeFocus rules)
open EvaluationObservations (heView heEmit)
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (nodes nodes_chain batches completed reports)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace Demand observe)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store publish_wellFormed)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (portPoints)
open FiringSchedule (Publication)
open FiringSequence (PublicationSelector)

variable {Context World : Type}

local notation "Observation" => Mettapedia.GSLT.Contracts.OccurrenceObservers.Result Result

abbrev Selector := PublicationSelector Rows.matcher rules

def specializing (known : AskKey Nat (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic.Tm)
    Rows.Bindings → Bool) : Selector :=
  PublicationSelector.specialized Rows.matcher rules known

structure Cursor (code : Presentation Context World) where
  focus : Focus Context World
  physical : Store Expr
  ready : physical.WellFormed
  shown : Rows.bagOf physical = {encodeFocus code focus}
  book : Book
  past : Trace Result

def start (code : Presentation Context World) (focus : Focus Context World) :
    Cursor code :=
  ⟨focus, MachineReports.single (encodeFocus code focus), MachineReports.single_wellFormed _,
    MachineReports.bagOf_single _, [], []⟩

abbrev Presented (code : Presentation Context World) (next : Store Expr) (dest : Destination Context World) :=
  Rows.bagOf next = {encodeFocus code dest.focus}

private def readBack (code : Presentation Context World) (next : Store Expr) (alphabet : List (Destination Context World)) :
    Option {dest : Destination Context World // Presented code next dest} :=
  alphabet.findSome? fun dest =>
    if shown : Presented code next dest then some ⟨dest, shown⟩ else none

private theorem readBack_member (code : Presentation Context World) (next : Store Expr)
    (alphabet : List (Destination Context World)) {readout : {dest : Destination Context World // Presented code next dest}}
    (computed : readBack code next alphabet = some readout) : readout.val ∈ alphabet := by
  induction alphabet with
  | nil => cases computed
  | cons first rest ih =>
    by_cases matchesFirst : Presented code next first
    · have same : (⟨first, matchesFirst⟩ : {dest : Destination Context World // Presented code next dest}) = readout :=
        Option.some.inj (by simpa only [readBack, List.findSome?_cons, dite_eq_left matchesFirst] using computed)
      rw [← same]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by
        simpa only [readBack, List.findSome?_cons, dite_eq_right matchesFirst] using computed))

private theorem readBack_complete (code : Presentation Context World) (next : Store Expr)
    (alphabet : List (Destination Context World)) {dest : Destination Context World}
    (available : dest ∈ alphabet) (shown : Presented code next dest) :
    ∃ actual, readBack code next alphabet = some actual ∧ actual.val.focus = dest.focus := by
  induction alphabet with
  | nil => cases available
  | cons first rest ih =>
    by_cases matching : Presented code next first
    · refine ⟨⟨first, matching⟩, by simp only [readBack, List.findSome?_cons, dite_eq_left matching], ?_⟩
      exact HEControlOnTransform.encodeFocus_injective code (Multiset.singleton_inj.mp (matching.symm.trans shown))
    · have suffix : dest ∈ rest := by
        rcases List.mem_cons.mp available with same | member
        · exact (matching (same ▸ shown)).elim
        · exact member
      obtain ⟨actual, checked, same⟩ := ih suffix
      exact ⟨actual, by simpa only [readBack, List.findSome?_cons, dite_eq_right matching] using checked, same⟩

structure Command where
  catalogueFuel : Nat
  seekFuel : Nat
  skip : Nat
  selection : Option RecordChoice := none

structure Advance (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) (command : Command) (before : Cursor code) where
  after : Cursor code
  read : Read code source p
  prepared : prepare code source p visible before.past command.catalogueFuel before.book before.focus command.selection = some read
  publication : Publication Expr
  starts : publication.before = before.physical
  arrives : publication.after = after.physical
  authorized : grant publication = true
  fired : Fires Rows.matcher (Rows.answers (portPoints read.offers)) rules before.physical after.physical
  recorded : after.past = before.past ++ [heEmit (heView (restore before.focus)) (heView (restore after.focus))]
  installed : ∃ dest ∈ read.destinations, after.focus = dest.focus ∧
    after.book = sweep (dest.captured ++ before.book) (retained after.focus)

theorem Advance.move {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    {visible : List String} {grant : Publication Expr → Bool} {command : Command} {before : Cursor code}
    (step : Advance code source p visible grant command before) :
    HEExecutablePorts.Move source.environment p before.focus step.after.focus :=
  HEExecutablePorts.reflects code source.environment p step.read.offers before.ready before.shown
    ⟨step.after.physical, step.fired, step.after.shown⟩

private theorem preserveStore {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    (read : Read code source p) {before next : Store Expr} (ready : before.WellFormed)
    (fired : Fires Rows.matcher (Rows.answers (portPoints read.offers)) rules before next) : next.WellFormed := by
  obtain ⟨chosen, _, rfl⟩ := (fires_iff Rows.matcher _ rules _ _).mp fired
  exact publish_wellFormed ready chosen.2.base

/-- No catalogue, no funded selected publication, or no exact readback
all leave the original cursor available to its caller. -/
@[no_expose] def advanceUsing (selector : Selector) (code : Presentation Context World)
    (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) (command : Command) (before : Cursor code) :
    Option (Advance code source p visible grant command before) := do
  let catalogue ← (prepare code source p visible before.past command.catalogueFuel before.book before.focus command.selection).attach
  let answers := Rows.answers (portPoints catalogue.val.offers)
  let chosen ← (selector.select answers command.seekFuel grant command.skip before.physical).attach
  let written := chosen.val
  let proof := selector.sound answers _ _ _ chosen.property
  let found ← (readBack code written.after catalogue.val.destinations).attach
  let target := found.val.val.focus
  let added := heEmit (heView (restore before.focus)) (heView (restore target))
  let next := ⟨target, written.after, preserveStore catalogue.val before.ready proof.2.1, found.val.property,
    sweep (found.val.val.captured ++ before.book) (retained target), before.past ++ [added]⟩
  return ⟨next, catalogue.val, catalogue.property, written, proof.1, rfl, proof.2.2, proof.2.1, rfl,
    found.val.val, readBack_member code written.after catalogue.val.destinations found.property, rfl, rfl⟩

def advance (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) (command : Command) (before : Cursor code) :
    Option (Advance code source p visible grant command before) :=
  advanceUsing (PublicationSelector.ordinary Rows.matcher rules) code source p visible grant command before

theorem advanceUsing_eq (selector : Selector) (code : Presentation Context World)
    (source : Provider Context World) (p : Policy) (visible : List String)
    (grant : Publication Expr → Bool) (command : Command) (before : Cursor code) :
    advanceUsing selector code source p visible grant command before =
      advance code source p visible grant command before := by
  rw [selector.eq_ordinary]
  rfl

/-- An actual allowed firing of a reached catalogue can be run by one
selection command whenever the catalogue also provides its readback. -/
theorem advance_complete (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) (fuel : Nat) (before : Cursor code)
    {selection : Option RecordChoice} {read : Read code source p}
    (prepared : prepare code source p visible before.past fuel before.book before.focus selection = some read)
    {dest : Destination Context World} (included : dest ∈ read.destinations)
    {rule : _} {selected : PointedMatch Expr Rows.Bindings}
    (chosen : (rule, selected) ∈ firings Rows.matcher (Rows.answers (portPoints read.offers)) rules before.physical)
    (allowed : grant (FiringSchedule.event before.physical selected) = true)
    (shown : Presented code (FiringSchedule.event before.physical selected).after dest) :
    ∃ skip lower, ∀ seekFuel, lower ≤ seekFuel → ∃ step,
      advance code source p visible grant ⟨fuel, seekFuel, skip, selection⟩ before = some step ∧
        step.after.focus = dest.focus ∧ step.read = read := by
  obtain ⟨skip, lower, scheduled⟩ := FiringSequence.selectPublication_complete Rows.matcher _ rules grant chosen allowed
  obtain ⟨selectedTarget, readout, same⟩ := readBack_complete code _ _ included shown
  refine ⟨skip, lower, fun seekFuel enough => ?_⟩
  unfold advance advanceUsing
  dsimp only [PublicationSelector.ordinary]
  rw [Option.attach_eq_some _ ⟨read, prepared⟩]
  dsimp only [Bind.bind, Option.bind]
  rw [Option.attach_eq_some _ ⟨_, scheduled seekFuel enough⟩]
  dsimp only [Bind.bind, Option.bind]
  rw [Option.attach_eq_some _ ⟨selectedTarget, readout⟩]
  exact ⟨_, rfl, same, rfl⟩

/-- Policy may protect names in the reached world, including inactive
spaces or newly stored snapshots. It is read at the actual cursor. -/
def executeUsing (selector : Selector) (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool) : List Command → Cursor code → Option (Cursor code)
  | [], current => some current
  | command :: more, current => do
      let step ← advanceUsing selector code source p (visible current) grant command current
      executeUsing selector code source p visible grant more step.after

def executeWith (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool) :
    List Command → Cursor code → Option (Cursor code) :=
  executeUsing (PublicationSelector.ordinary Rows.matcher rules) code source p visible grant

theorem executeUsing_eq (selector : Selector) (code : Presentation Context World)
    (source : Provider Context World) (p : Policy) (visible : Cursor code → List String)
    (grant : Publication Expr → Bool) (commands : List Command) (before : Cursor code) :
    executeUsing selector code source p visible grant commands before =
      executeWith code source p visible grant commands before := by
  rw [selector.eq_ordinary]
  rfl

abbrev execute (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) : List Command → Cursor code → Option (Cursor code) :=
  executeWith code source p (fun _ => visible) grant

theorem executeUsing_append (selector : Selector) (code : Presentation Context World)
    (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool) (first rest : List Command) (before : Cursor code) :
    executeUsing selector code source p visible grant (first ++ rest) before =
      (executeUsing selector code source p visible grant first before).bind
        (executeUsing selector code source p visible grant rest) := by
  induction first generalizing before with
  | nil => rfl
  | cons command more ih =>
    simp only [List.cons_append, executeUsing]
    cases advanceUsing selector code source p (visible before) grant command before with
    | none => rfl
    | some step =>
      exact ih step.after

theorem executeWith_append (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool) (first rest : List Command) (before : Cursor code) :
    executeWith code source p visible grant (first ++ rest) before =
      (executeWith code source p visible grant first before).bind (executeWith code source p visible grant rest) :=
  executeUsing_append (PublicationSelector.ordinary Rows.matcher rules) code source p visible grant first rest before

/-- Switching selectors consumes the suffix from the reached cursor,
with its exact book, visible names, and publication trace. -/
theorem execute_handback (firstRoute nextRoute : Selector) (code : Presentation Context World)
    (source : Provider Context World) (p : Policy) (visible : Cursor code → List String)
    (grant : Publication Expr → Bool) (first rest : List Command) (before : Cursor code) :
    executeUsing firstRoute code source p visible grant (first ++ rest) before =
      (executeUsing firstRoute code source p visible grant first before).bind
        (executeUsing nextRoute code source p visible grant rest) := by
  rw [firstRoute.eq_ordinary, nextRoute.eq_ordinary]
  exact executeUsing_append _ code source p visible grant first rest before

theorem execute_append (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) (first rest : List Command) (before : Cursor code) :
    execute code source p visible grant (first ++ rest) before =
      (execute code source p visible grant first before).bind (execute code source p visible grant rest) :=
  executeWith_append code source p (fun _ => visible) grant first rest before

/-- A reachable prefix keeps the actual cursor, evidence, and future
choices. A later refusal need not be interpreted as a completed result. -/
theorem execute_split (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) (first rest : List Command) {before after : Cursor code} :
    execute code source p visible grant (first ++ rest) before = some after ↔
      ∃ middle, execute code source p visible grant first before = some middle ∧
        execute code source p visible grant rest middle = some after := by
  rw [execute_append]
  exact Option.bind_eq_some_iff

theorem executeWith_reflect (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool) (commands : List Command)
    {before after : Cursor code} (ran : executeWith code source p visible grant commands before = some after) :
    ∃ path : ExecutionPath (HEControlOnTransform.source source.environment p) (restore before.focus) (restore after.focus),
      after.past = before.past ++ batches heEmit ((nodes path).map heView) ∧ path.length = commands.length := by
  induction commands generalizing before with
  | nil =>
    obtain rfl : before = after := Option.some.inj ran
    exact ⟨.refl _, List.append_nil before.past |>.symm, rfl⟩
  | cons next tail ih =>
    obtain ⟨head, fired, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨path, history, size⟩ := ih rest
    have moved := (HEControlOnTransform.source_step_iff source.environment p _ _).mpr (restore_step head.move)
    refine ⟨.cons ⟨moved⟩ path, ?_, congrArg (· + 1) size⟩
    change after.past = before.past ++ batches heEmit ((restore before.focus :: nodes path).map heView)
    obtain ⟨_, cut, _, _⟩ := nodes_chain path
    rw [history, head.recorded, List.append_assoc, cut]
    rfl

theorem execute_reflect (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) (commands : List Command)
    {before after : Cursor code} (ran : execute code source p visible grant commands before = some after) :
    ∃ path : ExecutionPath (HEControlOnTransform.source source.environment p) (restore before.focus) (restore after.focus),
      after.past = before.past ++ batches heEmit ((nodes path).map heView) ∧ path.length = commands.length :=
  executeWith_reflect code source p (fun _ => visible) grant commands ran

def reportUsing (selector : Selector) (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool) (commands : List Command)
    (initial : Focus Context World) (demand : Demand) : Option (Observation demand) := do
  let finished ← executeUsing selector code source p visible grant commands (start code initial)
  if (heView (restore finished.focus)).finished then some (observe demand finished.past) else none

def reportWith (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool) (commands : List Command)
    (initial : Focus Context World) (demand : Demand) : Option (Observation demand) :=
  reportUsing (PublicationSelector.ordinary Rows.matcher rules) code source p visible grant commands initial demand

theorem reportWith_eq (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool) (commands : List Command)
    (initial : Focus Context World) (demand : Demand) :
    reportWith code source p visible grant commands initial demand =
      (executeWith code source p visible grant commands (start code initial)).bind (fun finished =>
        if (heView (restore finished.focus)).finished then some (observe demand finished.past) else none) := rfl

theorem reportUsing_eq (selector : Selector) (code : Presentation Context World)
    (source : Provider Context World) (p : Policy) (visible : Cursor code → List String)
    (grant : Publication Expr → Bool) (commands : List Command) (initial : Focus Context World) (demand : Demand) :
    reportUsing selector code source p visible grant commands initial demand =
      reportWith code source p visible grant commands initial demand := by
  rw [selector.eq_ordinary]
  rfl

abbrev report (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) (commands : List Command)
    (initial : Focus Context World) (demand : Demand) : Option (Observation demand) :=
  reportWith code source p (fun _ => visible) grant commands initial demand

theorem reportWith_sound (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : Cursor code → List String) (grant : Publication Expr → Bool) (commands : List Command)
    (initial : Focus Context World) (demand : Demand) {answer : Observation demand}
    (ran : reportWith code source p visible grant commands initial demand = some answer) :
    reports (completed (sys := HEControlOnTransform.source source.environment p)
      heView (·.finished = true) heEmit (restore initial)) demand answer := by
  obtain ⟨finished, executed, observed⟩ := Option.bind_eq_some_iff.mp ran
  split at observed
  · rename_i done
    obtain rfl := Option.some.inj observed.symm
    obtain ⟨path, history, _⟩ := executeWith_reflect code source p visible grant commands
      (before := start code initial) (after := finished) executed
    refine ⟨finished.past, ⟨restore finished.focus, path, done, ?_⟩, rfl⟩
    exact history.symm
  · cases observed

theorem report_sound (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (grant : Publication Expr → Bool) (commands : List Command)
    (initial : Focus Context World) (demand : Demand) {answer : Observation demand}
    (ran : report code source p visible grant commands initial demand = some answer) :
    reports (completed (sys := HEControlOnTransform.source source.environment p)
      heView (·.finished = true) heEmit (restore initial)) demand answer :=
  reportWith_sound code source p (fun _ => visible) grant commands initial demand ran

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedExecution
