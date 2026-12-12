module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalPresentation

/-! Replay a licensed source move through the catalogue actually built
for the reached request. Distinguish exact successors from ones that
agree in binding theory; the latter is not a quotient of raw comparison. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedPortReplay

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Task Continuation)
open Spec.Eval.Steps (UnifyCandidateRel)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open HENativeOnTransform (Presentation)
open HEFocused (Focus Leaf restore)
open HEReachedOffers (Provider Read Destination Work RecordChoice prepare prepareWork)
open HEReachedExecution (Cursor Advance advance)
open HEExecutablePorts (Move EncodedFiring)
open HECoherentEquationReplay (nameFence keeps_interface)
open HECoherentTraceNames (Batches)
open HEWorldStepRenaming (renameFocus renameFocus_fixed renameLeaf renameParent)
open HEFocusPresentations (LeafAgrees FocusAgrees stacks_refl results_refl singleton ContinuationAgrees)
open MachineReports.UpToRenaming (forall₂_refl_of)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open ScopedInvocationSupport (boundedLookup)

variable {Context World : Type}

abbrev Prepared {code : Presentation Context World} (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) (task : Task) :=
  Work source p before.focus.world before.focus.scope (nameFence before.focus before.past visible) fuel task

abbrev Built {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    {visible : List String} {fuel : Nat} {before : Cursor code} {task : Task}
    (checked : Prepared source p visible fuel before task) (selection : Option RecordChoice := none) : Prop :=
  prepareWork source p before.focus.world before.focus.scope (nameFence before.focus before.past visible)
    fuel before.book task selection = some checked

theorem read_work (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) {task : Task} (active : before.focus.leaf = .work task)
    {selection : Option RecordChoice} {checked : Prepared source p visible fuel before task} (compiled : Built checked selection) :
    prepare code source p visible before.past fuel before.book before.focus selection =
      some ⟨checked.offers code, checked.destinations before.focus.stack before.focus.parents before.focus.emitted⟩ := by
  simp only [prepare, active, compiled, Option.map_some]

theorem from_work (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) {task : Task} (active : before.focus.leaf = .work task)
    {selection : Option RecordChoice} {checked : Prepared source p visible fuel before task} (compiled : Built checked selection)
    {dest : Destination Context World} (member : dest ∈ checked.destinations before.focus.stack before.focus.parents before.focus.emitted)
    (fired : EncodedFiring code (checked.offers code) before.physical dest.focus) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = dest.focus := by
  exact HEReachedReplay.from_firing code source p visible fuel before
    (read_work code source p visible fuel before active compiled) (dest := dest) member fired

theorem task_eq (state : Focus Context World) {task : Task} (active : state.leaf = .work task) :
    state = ⟨state.world, state.scope, .work task, state.stack, state.parents, state.emitted⟩ := by
  cases state
  cases active
  rfl

private theorem move_work {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    (before : Cursor code) {task : Task} (active : before.focus.leaf = .work task)
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    Move source.environment p
      ⟨before.focus.world, before.focus.scope, .work task, before.focus.stack, before.focus.parents, before.focus.emitted⟩ next := by
  rw [← task_eq before.focus active]
  exact moved

theorem show_work {code : Presentation Context World} (before : Cursor code)
    {task : Task} (active : before.focus.leaf = .work task) :
    Rows.bagOf before.physical = {(HEControlOnTransform.encodeFocus code
      ⟨before.focus.world, before.focus.scope, .work task, before.focus.stack, before.focus.parents, before.focus.emitted⟩)} := by
  rw [← task_eq before.focus active]
  exact before.shown

private theorem same_around (world : World) (state : Focus Context World) {first second : Leaf}
    (leaf : LeafAgrees first second) (front : List Continuation) :
    FocusAgrees Eq ⟨world, state.scope, first, front ++ state.stack, state.parents, state.emitted⟩
      ⟨world, state.scope, second, front ++ state.stack, state.parents, state.emitted⟩ :=
  ⟨rfl, rfl, leaf, stacks_refl _, forall₂_refl_of (fun _ => ⟨rfl, stacks_refl _⟩) _, results_refl _⟩

private theorem minimal_leaf {first second : Leaf} (same : HEMinimalOffers.LeafAgreement first second) :
    LeafAgrees first second := by
  cases same with
  | exact _ => exact .refl _
  | returning answers => exact .returning answers

private theorem snapshot_leaf {first second : Leaf} (same : HESnapshotOffers.LeafAgreement first second) :
    LeafAgrees first second := by
  cases same with
  | same => exact .refl _
  | restored environment bindings =>
    exact .work (.restore (.cons ⟨rfl, environment, bindings⟩ (results_refl _)) (FramePresentation.Agrees.refl _))

/-- A concrete unification presentation offered by the catalogue can be
selected exactly, without comparing it to the principal record. -/
theorem minimal_exact (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) {task : Task} (active : before.focus.leaf = .work task)
    (ordinary : HEMinimalPresentation.Ordinary task)
    (catalogue : HEMinimalOffers.Catalogue source.environment.dispatch p task)
    {selection : Option RecordChoice}
    (compiled : Built (Work.minimal (source := source) (world := before.focus.world) (label := before.focus.scope)
      (retained := nameFence before.focus before.past visible) (allowance := fuel) catalogue) selection)
    {candidate : HEMinimalOffers.Candidate source.environment.dispatch p task} (chosen : candidate ∈ catalogue.candidates) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = ⟨before.focus.world, before.focus.scope, candidate.body, candidate.front ++ before.focus.stack,
        before.focus.parents, before.focus.emitted⟩ := by
  let state := before.focus
  let dest : Destination Context World := ⟨⟨state.world, state.scope, candidate.body, candidate.front ++ state.stack,
    state.parents, state.emitted⟩, []⟩
  have found : dest ∈ (Work.minimal (source := source) (world := state.world) (label := state.scope)
      (retained := nameFence state before.past visible) (allowance := fuel) catalogue).destinations state.stack state.parents state.emitted :=
    List.mem_map.mpr ⟨candidate, chosen, rfl⟩
  exact from_work code source p visible fuel before active compiled (dest := dest) found
    (HEMinimalOffers.fires_member code source.environment p task catalogue chosen ordinary.native ordinary.noScope
      ordinary.snapshot state.world state.scope state.stack state.parents state.emitted before.ready (show_work before active))

/-- Any actual finite source unification output has a reached-store
command. The command specifies a raw record, but the catalogue must
earn its proof before either interpretation or publication occurs. -/
theorem unify_selected (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code)
    (live : List Atom) (scope : List String) (caller : Option Atom) (status : Entry.Status)
    (target pattern yes no : Entry.Value) (input output : Frame)
    (active : before.focus.leaf = .work
      (.minimal live scope caller (.expression status [.symbol "unify", target, pattern, yes, no]) input))
    (licensed : UnifyCandidateRel target.erase pattern.erase input.bindings output.bindings)
    (annotated : Entry.Value.UnifyRel p.rebuilding input.environment target pattern output.environment) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = {before.focus with leaf := .returning [(output.read p yes, output)]} := by
  let task := Task.minimal live scope caller (.expression status [.symbol "unify", target, pattern, yes, no]) input
  obtain ⟨lower, covered⟩ := HEMinimalOffers.compileSelected_eventually source.environment.dispatch p
    live scope caller status target pattern yes no input output licensed annotated
  obtain ⟨catalogue, computed, body, frames⟩ := covered lower le_rfl
  have built : Built (Work.minimal (source := source) (world := before.focus.world) (label := before.focus.scope)
      (retained := nameFence before.focus before.past visible) (allowance := lower) (task := task) catalogue)
      (some (.unify output.bindings)) := by
    exact congrArg (Option.map Work.minimal) computed
  have supported : HEMinimalPresentation.Ordinary task := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨command, step, ran, after⟩ := minimal_exact code source p visible lower before active supported catalogue built
    (candidate := catalogue.primary) List.mem_cons_self
  exact ⟨command, step, ran, by
    simpa only [HEMinimalOffers.Catalogue.primary, body, frames, List.nil_append] using after⟩

/-- Every ordinary minimal step has a command with the exact reached
frame. Binding-theory agreement alone would not suffice for later casts. -/
theorem minimal_move (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) {task : Task} (active : before.focus.leaf = .work task)
    (ordinary : HEMinimalPresentation.Ordinary task)
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = next := by
  let state := before.focus
  let fence := nameFence state before.past visible
  obtain ⟨body, front, licensed, rfl⟩ := (HEMinimalEntry.step_iff source.environment p task ordinary.supported
    ordinary.native ordinary.noScope ordinary.snapshot state.world state.scope state.stack state.parents state.emitted
    next).mp (move_work (source := source) before active moved)
  obtain ⟨proposed, fuel, catalogue, computed, exactBody, exactFront⟩ :=
    HEMinimalOffers.compile_plan source.environment.dispatch p licensed
  let prepared : Prepared source p visible fuel before task := .minimal catalogue
  have built : Built prepared (proposed.map RecordChoice.unify) := by
    cases proposed with
    | none =>
      exact HEReachedOffers.prepare_minimal source p state.world state.scope fence fuel before.book task ordinary.supported
        ordinary.native ordinary.noScope ordinary.snapshot computed
    | some record =>
      exact congrArg (Option.map Work.minimal) computed
  obtain ⟨command, step, ran, reached⟩ := minimal_exact code source p visible fuel before active ordinary catalogue built
    (candidate := catalogue.primary) List.mem_cons_self
  exact ⟨command, step, ran, by simpa only [HEMinimalOffers.Catalogue.primary, exactBody, exactFront] using reached⟩

/-- The principal result suffices for the binding-theory observation.
This is not a replay theorem for a later raw type comparison. -/
theorem minimal_logical (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) {task : Task} (active : before.focus.leaf = .work task)
    (ordinary : HEMinimalPresentation.Ordinary task)
    (catalogue : HEMinimalOffers.Catalogue source.environment.dispatch p task)
    (compiled : Built (Work.minimal (source := source) (world := before.focus.world) (label := before.focus.scope)
      (retained := nameFence before.focus before.past visible) (allowance := fuel) catalogue))
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      FocusAgrees Eq next step.after.focus := by
  let state := before.focus
  obtain ⟨body, front, licensed, target⟩ := (HEMinimalEntry.step_iff source.environment p task ordinary.supported
    ordinary.native ordinary.noScope ordinary.snapshot state.world state.scope state.stack state.parents state.emitted
    next).mp (move_work (source := source) before active moved)
  obtain ⟨agrees, sameFront⟩ := catalogue.covers body front licensed
  obtain ⟨command, step, runs, arrives⟩ := minimal_exact code source p visible fuel before active ordinary catalogue compiled
    (candidate := catalogue.primary) List.mem_cons_self
  exact ⟨command, step, runs, by
    rw [target, sameFront, arrives]
    exact same_around state.world state (minimal_leaf agrees) catalogue.front⟩

theorem snapshot (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) {task : Task} (active : before.focus.leaf = .work task)
    (covered : HESnapshotEntry.covered task = true)
    (catalogue : HESnapshotOffers.Catalogue source.environment.services p before.focus.world before.focus.scope task)
    (compiled : Built (Work.snapshot (source := source)
      (retained := nameFence before.focus before.past visible) (allowance := fuel) catalogue))
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      FocusAgrees Eq next step.after.focus := by
  let state := before.focus
  obtain ⟨outcome, present, body, target, agrees, fired⟩ := HESnapshotOffers.realizes_move code source.environment p
    state.world state.scope task covered catalogue state.stack state.parents state.emitted
    (move_work (source := source) before active moved) before.ready (show_work before active)
  let dest : Destination Context World := ⟨⟨outcome.next, state.scope, outcome.body, outcome.front ++ state.stack,
    state.parents, state.emitted⟩, []⟩
  have listed : dest ∈ (Work.snapshot (source := source) (retained := nameFence state before.past visible)
      (allowance := fuel) catalogue).destinations state.stack state.parents state.emitted :=
    List.mem_map.mpr ⟨outcome, present, rfl⟩
  obtain ⟨command, step, runs, arrives⟩ := from_work code source p visible fuel before active compiled listed fired
  exact ⟨command, step, runs, by
    rw [target, arrives]
    exact same_around outcome.next state (snapshot_leaf agrees) outcome.front⟩

theorem body (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) {task : Task} (active : before.focus.leaf = .work task)
    (covered : HEBodyEntry.covered task = true)
    (catalogue : HEBodyOffers.Catalogue (source.environment.view before.focus.world before.focus.scope)
      (boundedLookup (HEBodyOffers.alphabetFor (nameFence before.focus before.past visible)
        (source.environment.view before.focus.world before.focus.scope) task)) p task)
    (compiled : Built (Work.body (source := source) (world := before.focus.world) (label := before.focus.scope)
      (retained := nameFence before.focus before.past visible) (allowance := fuel) catalogue))
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ adjust : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) adjust ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus adjust (Equiv.refl World) next := by
  let state := before.focus
  let env := source.environment
  let space := env.view state.world state.scope
  obtain ⟨leaf, front, licensed, rfl⟩ := (HEBodyEntry.step_iff env p task covered state.world state.scope state.stack
    state.parents state.emitted next).mp (move_work (source := source) before active moved)
  have within : HEBodyEntry.Plan space scopedLookup p task leaf front := source.lookup ▸ licensed
  obtain ⟨adjust, fixed, represented⟩ := HEBodyOffers.represents (nameFence state before.past visible) space p within
  let body' := renameLeaf adjust leaf
  let front' := front.map (Continuation.rename adjust)
  have chosen : (body', front') ∈ catalogue.values := (catalogue.exact _).mpr represented
  let dest : Destination Context World := ⟨⟨state.world, state.scope, body', front' ++ state.stack, state.parents, state.emitted⟩, []⟩
  have listed : dest ∈ (Work.body (source := source) (world := state.world) (label := state.scope)
      (retained := nameFence state before.past visible) (allowance := fuel) catalogue).destinations state.stack state.parents state.emitted :=
    List.mem_map.mpr ⟨(body', front'), chosen, rfl⟩
  obtain ⟨command, step, runs, arrives⟩ := from_work code source p visible fuel before active compiled listed
    (HEBodyOffers.fires_member code env source.lookup p task state.world state.scope catalogue
      state.stack state.parents state.emitted before.ready (show_work before active) chosen)
  obtain ⟨_, stable, _⟩ := keeps_interface state before.past visible fixed
  have same := renameFocus_fixed stable
  have stackEq : state.stack.map (Continuation.rename adjust) = state.stack := congrArg Focus.stack same
  have parentsEq : state.parents.map (renameParent adjust) = state.parents := congrArg Focus.parents same
  have emittedEq : state.emitted.map (Result.rename adjust) = state.emitted := congrArg Focus.emitted same
  exact ⟨adjust, fixed, command, step, runs, by
    simpa only [dest, body', front', renameFocus, Equiv.refl_apply, List.map_append, stackEq, parentsEq, emittedEq] using arrives⟩

/-- Every body move can check its reached continuation, including an
exact typed native return. No accepted body catalogue is presumed. -/
theorem body_move (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) {task : Task} (active : before.focus.leaf = .work task)
    (covered : HEBodyEntry.covered task = true)
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ adjust : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) adjust ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus adjust (Equiv.refl World) next := by
  let state := before.focus
  let env := source.environment
  let space := env.view state.world state.scope
  let fence := nameFence state before.past visible
  obtain ⟨leaf, front, licensed, rfl⟩ := (HEBodyEntry.step_iff env p task covered state.world state.scope state.stack
    state.parents state.emitted next).mp (move_work (source := source) before active moved)
  have within : HEBodyEntry.Plan space scopedLookup p task leaf front := source.lookup ▸ licensed
  obtain ⟨adjust, fixed, represented⟩ := HEBodyOffers.represents fence space p within
  obtain ⟨recipe, fuel, chosen, computed, exactOutput⟩ := HEBodyOffers.select_exists fence space p
    (output := (renameLeaf adjust leaf, front.map (Continuation.rename adjust))) represented
  let prepared : Prepared source p visible fuel before task := .selectedBody chosen
  have compiled : Built prepared (some (.body recipe)) :=
    HEReachedOffers.prepare_selectedBody source p state.world state.scope fence fuel before.book task recipe computed
  let dest : Destination Context World :=
    ⟨⟨state.world, state.scope, chosen.val.1, chosen.val.2 ++ state.stack, state.parents, state.emitted⟩, []⟩
  have listed : dest ∈ prepared.destinations state.stack state.parents state.emitted := List.mem_singleton_self _
  obtain ⟨command, step, runs, arrives⟩ := from_work code source p visible fuel before active compiled listed
    (HEBodyOffers.fires_chosen code env source.lookup p task state.world state.scope chosen
      state.stack state.parents state.emitted before.ready (show_work before active))
  obtain ⟨_, stable, _⟩ := keeps_interface state before.past visible fixed
  have same := renameFocus_fixed stable
  have stackEq : state.stack.map (Continuation.rename adjust) = state.stack := congrArg Focus.stack same
  have parentsEq : state.parents.map (renameParent adjust) = state.parents := congrArg Focus.parents same
  have emittedEq : state.emitted.map (Result.rename adjust) = state.emitted := congrArg Focus.emitted same
  exact ⟨adjust, fixed, command, step, runs, by
    simpa only [dest, exactOutput, renameFocus, Equiv.refl_apply, List.map_append, stackEq, parentsEq, emittedEq] using arrives⟩

theorem atom (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task)
    (catalogue : HEScopedAtomPort.Prepared (nameFence before.focus before.past visible) source.profile
      (source.environment.view before.focus.world before.focus.scope) p request)
    (compiled : Built (Work.atom (source := source) (world := before.focus.world) (label := before.focus.scope)
      (allowance := fuel) request catalogue))
    {earlier : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior earlier before.past)
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ adjust : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) adjust ∧
      Batches (adjust * prior) earlier before.past ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus adjust (Equiv.refl World) next := by
  obtain ⟨⟨world, label, leaf, stack, parents, emitted⟩, physical, wellFormed, shown, book, past⟩ := before
  change leaf = .work request.task at active
  subst leaf
  let state := HEAtomCatalogue.entry world label request stack parents emitted
  let before : Cursor code := ⟨state, physical, wellFormed, shown, book, past⟩
  obtain ⟨adjust, fixed, _, history, ⟨reply, listed, readback⟩, fired⟩ :=
    HEScopedAtomPort.realizes_move code source.environment source.profile source.arguments source.lookup p request world label
      stack parents emitted past visible catalogue linked moved wellFormed shown
  let dest : Destination Context World :=
    ⟨HEAtomCatalogue.resumed world label p request reply stack parents emitted, []⟩
  have present : dest ∈ (Work.atom (source := source) (world := world) (label := label)
      (allowance := fuel) request catalogue).destinations stack parents emitted :=
    List.mem_map.mpr ⟨reply, listed, rfl⟩
  rw [← readback] at fired
  obtain ⟨command, step, runs, arrives⟩ := from_work code source p visible fuel before rfl compiled (dest := dest) present fired
  exact ⟨adjust, fixed, history, command, step, runs, arrives.trans readback⟩

/-- A prepared atom participates in the reached command protocol, with
its exact typed reply and one name adjustment for the whole history. -/
theorem atom_from_prepare (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task)
    {catalogue : HEScopedAtomPort.Prepared (nameFence before.focus before.past visible) source.profile
      (source.environment.view before.focus.world before.focus.scope) p request}
    (computed : HEScopedAtomPort.prepare (nameFence before.focus before.past visible) source.profile
      (source.environment.view before.focus.world before.focus.scope) p request fuel = some catalogue)
    {earlier : Trace Result} {prior : Equiv.Perm String} (linked : Batches prior earlier before.past)
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ adjust : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) adjust ∧
      Batches (adjust * prior) earlier before.past ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus adjust (Equiv.refl World) next :=
  atom code source p visible fuel before request active catalogue
    (HEReachedOffers.prepare_atom source p before.focus.world before.focus.scope _ fuel before.book request computed)
    linked moved

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedPortReplay
