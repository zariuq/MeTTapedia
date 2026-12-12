module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedExecution
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationPresentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentationReports
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEPresentationReplay

/-! Construct selection commands for licensed moves using the computed
catalogue, rather than assuming a source-machine simulation. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedReplay

open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Policy Result)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open HEFocused (Focus Leaf Parent NativeRequest restore)
open HENativeOnTransform (Presentation)
open HEReachedOffers (Provider Read Destination Work RecordChoice prepare prepareWork)
open HEReachedExecution (Cursor Advance Presented advance advance_complete execute start report)
open HEExecutablePorts (Move EncodedFiring)
open HEInvocationEntry (Input Mode Request continuation)
open HEInvocationOffers (Catalogue ReplyAgreement)
open HECheckedLookupPort (ReplyPlan)
open HECoherentEquationReplay (nameFence)
open HECoherentTraceNames (Batches)
open HEFocusPresentations (FocusAgrees named_views)
open HEWorldStepRenaming (renameFocus renameFocus_extend)
open EvaluationObservations (heView heEmit)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace Demand observe)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (EquationWork)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Task)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (portPoints)

variable {Context World : Type}

/-- A firing of this reached catalogue gives a command of the executable
cursor when its exact destination is among the computed readback values. -/
theorem from_firing (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code)
    {choice : Option RecordChoice} {read : Read code source p}
    (built : prepare code source p visible before.past fuel before.book before.focus choice = some read)
    {dest : Destination Context World} (found : dest ∈ read.destinations)
    (fired : EncodedFiring code read.offers before.physical dest.focus) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = dest.focus := by
  obtain ⟨after, move, shown⟩ := fired
  obtain ⟨selection, member, rfl⟩ := (fires_iff Rows.matcher (Rows.answers (portPoints read.offers))
    HEControlOnTransform.rules before.physical after).mp move
  have readback : Presented code (FiringSchedule.event before.physical selection.2).after dest := shown
  obtain ⟨skip, lower, selected⟩ := advance_complete code source p visible (fun _ => true) fuel before
    built found member rfl readback
  obtain ⟨step, ran, reached, _⟩ := selected lower le_rfl
  exact ⟨⟨fuel, lower, skip, choice⟩, step, ran, reached⟩

theorem returning (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (batch : List Result) (active : before.focus.leaf = .returning batch)
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = next := by
  obtain ⟨⟨world, label, leaf, stack, parents, emitted⟩, physical, wellFormed, shown, book, past⟩ := before
  change leaf = .returning batch at active
  subst leaf
  cases stack with
  | nil =>
    let here : Cursor code := ⟨⟨world, label, .returning batch, [], parents, emitted⟩, physical, wellFormed, shown, book, past⟩
    let dest : Destination Context World := ⟨next, []⟩
    let read : Read code source p := ⟨[], [dest]⟩
    have selected := (HEFocused.return_step_iff world label batch parents emitted next).mp moved
    have built : prepare code source p visible past 0 book ⟨world, label, .returning batch, [], parents, emitted⟩ =
        some read := by simp [prepare, selected, read, dest]
    exact from_firing code source p visible 0 here (read := read) built (dest := dest) (List.mem_singleton_self dest)
      ((HEExecutablePorts.return_fires_iff code source.environment p [] world label batch parents emitted
        wellFormed shown next).mpr selected)
  | cons frame tail =>
    let here : Cursor code := ⟨⟨world, label, .returning batch, frame :: tail, parents, emitted⟩,
      physical, wellFormed, shown, book, past⟩
    obtain ⟨body, front, needed, rfl⟩ :=
      (HESnapshotEntry.return_iff source.environment p frame batch world label tail parents emitted next).mp moved
    obtain ⟨chosen, ready, output⟩ := HEReturnOffers.complete needed
    let dest : Destination Context World := ⟨⟨world, label, body, front ++ tail, parents, emitted⟩, []⟩
    let read : Read code source p := ⟨HEReturnOffers.offers code source.environment p frame batch, [dest]⟩
    have built : prepare code source p visible past 0 book ⟨world, label, .returning batch, frame :: tail, parents, emitted⟩ =
        some read := by simp [prepare, ready, output, read, dest]
    exact from_firing code source p visible 0 here (read := read) built (dest := dest) (List.mem_singleton_self dest)
      ((HEReturnOffers.fires_iff code source.environment p frame batch world label tail parents emitted
        wellFormed shown dest.focus).mpr moved)

/-- Every pending root batch has an actual completed schedule. Equal
occurrences take separate commands and appear in separate timed batches. -/
theorem publishes (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (world : World) (label : Context) (answers : List Result)
    {before : Cursor code} {seen : List Result} (root : before.focus = ⟨world, label, .returning answers, [], [], seen⟩) :
    ∃ commands after, execute code source p visible (fun _ => true) commands before = some after ∧
      after.focus = ⟨world, label, .returning [], [], [], seen ++ answers⟩ ∧
      after.past = before.past ++ answers.map (fun answer => [answer]) ∧ commands.length = answers.length := by
  induction answers generalizing before seen with
  | nil => exact ⟨[], before, rfl, by simpa using root, by simp, rfl⟩
  | cons first rest ih =>
    let next : Focus Context World := ⟨world, label, .returning rest, [], [], seen ++ [first]⟩
    have move : Move source.environment p before.focus next := by rw [root]; exact .publish
    obtain ⟨command, step, advanced, focus⟩ := returning code source p visible before (first :: rest)
      (congrArg Focus.leaf root) move
    have batch : heEmit (heView (restore before.focus)) (heView (restore step.after.focus)) = [first] := by
      simp [root, focus, next, heEmit]
    obtain ⟨commands, after, completed, settled, history, size⟩ :=
      ih (before := step.after) (seen := seen ++ [first]) focus
    refine ⟨command :: commands, after, ?_, ?_, ?_, congrArg (· + 1) size⟩
    · exact Option.bind_eq_some_iff.mpr ⟨step, advanced, completed⟩
    · simpa only [List.append_assoc, List.singleton_append] using settled
    · rw [history, step.recorded, batch, List.append_assoc]
      rfl

theorem native (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : NativeRequest) (active : before.focus.leaf = .work request.task)
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = next := by
  obtain ⟨⟨world, label, leaf, stack, parents, emitted⟩, physical, wellFormed, shown, book, past⟩ := before
  change leaf = .work request.task at active
  subst leaf
  let state : Focus Context World := ⟨world, label, .work request.task, stack, parents, emitted⟩
  let here : Cursor code := ⟨state, physical, wellFormed, shown, book, past⟩
  let checked : Work source p world label (HECoherentEquationReplay.nameFence state past visible) 0 request.task := .native request
  let read : Read code source p := ⟨checked.offers code, checked.destinations stack parents emitted⟩
  have built : prepare code source p visible past 0 book state = some read := by cases request; rfl
  obtain ⟨batch, updated, offered, rfl⟩ := (HEFocused.native_step_iff request world label stack parents emitted next).mp moved
  let dest : Destination Context World := ⟨⟨updated, label, .returning batch, stack, parents, emitted⟩, []⟩
  have found : dest ∈ read.destinations := List.mem_map.mpr ⟨(batch, updated), offered, rfl⟩
  exact from_firing code source p visible 0 here (read := read) built (dest := dest) found
    ((HEExecutablePorts.native_fires_iff code source.base source.native p request world label stack parents emitted
      wellFormed shown dest.focus).mpr moved)

/-- An authorized explicit native reply can change the world and still
publish zero, one or many answers. One completed command list serves
every observation, including timing and multiplicity. -/
theorem native_reports (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (request : NativeRequest) (world : World) (label : Context)
    {answers : List Result} {updated : World}
    (chosen : (answers, updated) ∈ source.native label world request.name.erase request.operation.erase
      request.argument.erase request.frame) :
    let initial : Focus Context World := ⟨world, label, .work request.task, [], [], []⟩
    ∃ commands, ∀ demand : Demand,
      report code source p visible (fun _ => true) commands initial demand =
        some (observe demand ([] :: answers.map (fun answer => [answer]))) := by
  let initial : Focus Context World := ⟨world, label, .work request.task, [], [], []⟩
  let next : Focus Context World := ⟨updated, label, .returning answers, [], [], []⟩
  let here := start code initial
  have moved : Move source.environment p here.focus next :=
    (HEFocused.native_step_iff request world label [] [] [] next).mpr ⟨answers, updated, chosen, rfl⟩
  obtain ⟨command, step, accepted, arrives⟩ := native code source p visible here request rfl moved
  obtain ⟨tail, finish, completed, ended, trace, _⟩ :=
    publishes code source p visible updated label answers (before := step.after) (seen := []) arrives
  have beforeBatch : step.after.past = [[]] := by
    rw [step.recorded, arrives]
    rfl
  have seen : finish.past = [] :: answers.map (fun answer => [answer]) := by rw [trace, beforeBatch]; rfl
  have done : (heView (restore finish.focus)).finished = true := by rw [ended]; rfl
  have executed : execute code source p visible (fun _ => true) (command :: tail) here = some finish :=
    Option.bind_eq_some_iff.mpr ⟨step, accepted, completed⟩
  refine ⟨command :: tail, fun demand => ?_⟩
  change (execute code source p visible (fun _ => true) (command :: tail) here).bind _ = _
  rw [executed, Option.bind_some, if_pos done, seen]

theorem context (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEContextEntry.Request) (active : before.focus.leaf = .work request.task)
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = next := by
  obtain ⟨⟨world, label, leaf, stack, parents, emitted⟩, physical, wellFormed, shown, book, past⟩ := before
  change leaf = .work request.task at active
  subst leaf
  let state : Focus Context World := ⟨world, label, .work request.task, stack, parents, emitted⟩
  let here : Cursor code := ⟨state, physical, wellFormed, shown, book, past⟩
  let checked : Work source p world label (HECoherentEquationReplay.nameFence state past visible) 0 request.task := .scoped request
  let read : Read code source p := ⟨checked.offers code, checked.destinations stack parents emitted⟩
  have built : prepare code source p visible past 0 book state = some read := by
    rcases request with ⟨_, _, _, _, instruction, _⟩
    cases instruction <;> rfl
  let dest : Destination Context World := ⟨next, []⟩
  have found : dest ∈ read.destinations := by
    have selected := (HEContextEntry.step_iff request world label stack parents emitted next).mp moved
    cases shaped : request.childTask p with
    | none =>
      simp only [HEContextEntry.Resulting, shaped] at selected
      subst next
      simp [read, checked, Work.destinations, shaped, dest]
    | some entered =>
      obtain ⟨handle, task⟩ := entered
      simp only [HEContextEntry.Resulting, shaped] at selected
      obtain ⟨child, named, rfl⟩ := selected
      simp only [read, checked, Work.destinations, shaped]
      exact List.mem_filterMap.mpr ⟨child, source.context_complete child, by simp [named, dest]⟩
  exact from_firing code source p visible 0 here (read := read) built (dest := dest) found
    ((HEExecutablePorts.context_fires_iff code source.environment p source.contexts request
      (fun _ _ child _ _ => source.context_complete child) world label stack parents emitted
      wellFormed shown next).mpr moved)

theorem application (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (task : Task) (active : before.focus.leaf = .work task)
    (covered : HEApplicationEntry.covered task = true)
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = next := by
  obtain ⟨⟨world, label, leaf, stack, parents, emitted⟩, physical, wellFormed, shown, book, past⟩ := before
  change leaf = .work task at active
  subst leaf
  obtain ⟨body, front, planned, rfl⟩ :=
    (HEApplicationEntry.step_iff source.environment p task covered world label stack parents emitted next).mp moved
  let state : Focus Context World := ⟨world, label, .work task, stack, parents, emitted⟩
  let here : Cursor code := ⟨state, physical, wellFormed, shown, book, past⟩
  let dest : Destination Context World := ⟨⟨world, label, body, front ++ stack, parents, emitted⟩, []⟩
  let read : Read code source p := ⟨HEApplicationOffers.offers code source.environment p task, [dest]⟩
  have built : prepare code source p visible past 0 book state = some read := by
    change (prepareWork source p world label (nameFence state past visible) 0 book task).map
      (fun ready => ⟨ready.offers code, ready.destinations stack parents emitted⟩) = some read
    rw [HEReachedOffers.prepare_application source p world label _ 0 book planned]
    rfl
  exact from_firing code source p visible 0 here (read := read) built (dest := dest) (List.mem_singleton_self dest)
    (HEApplicationOffers.realizes code source.environment p task world label stack parents emitted planned wellFormed shown)

/-- The entered invocation's actual catalogue covers its source choices.
Equation replies use one permutation for the entire work batch; the
selected continuation keeps that batch rather than rebuilding it. -/
theorem invocation (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) (input : Input) (mode : Mode)
    (active : before.focus.leaf = .work (Request.invoke input mode).task)
    (catalogue : Catalogue source.environment p before.focus.world before.focus.scope input
      (nameFence before.focus before.past visible) fuel mode)
    (compiled : prepareWork source p before.focus.world before.focus.scope (nameFence before.focus before.past visible)
      fuel before.book (Request.invoke input mode).task = some (.enter input mode catalogue))
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ original beforeLeaf beforeFront,
      continuation p source.environment.dispatch (.invoke input mode) original = some (beforeLeaf, beforeFront) ∧
      ∃ plan ∈ catalogue.plans,
        ReplyAgreement (source.environment.view before.focus.world before.focus.scope) input mode
          (nameFence before.focus before.past visible) original plan.reply ∧
        next = ⟨plan.next, before.focus.scope, beforeLeaf, beforeFront ++ before.focus.stack,
          before.focus.parents, before.focus.emitted⟩ ∧
        ∃ body front, continuation p source.environment.dispatch (.invoke input mode) plan.reply = some (body, front) ∧
          ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
            step.after.focus = ⟨plan.next, before.focus.scope, body, front ++ before.focus.stack,
              before.focus.parents, before.focus.emitted⟩ := by
  obtain ⟨⟨world, label, leaf, stack, parents, emitted⟩, physical, wellFormed, shown, book, past⟩ := before
  change leaf = .work (Request.invoke input mode).task at active
  subst leaf
  let state : Focus Context World := ⟨world, label, .work (Request.invoke input mode).task, stack, parents, emitted⟩
  let here : Cursor code := ⟨state, physical, wellFormed, shown, book, past⟩
  let checked : Work source p world label (nameFence state past visible) fuel (Request.invoke input mode).task :=
    .enter input mode catalogue
  let read : Read code source p := ⟨checked.offers code, checked.destinations stack parents emitted⟩
  have built : prepare code source p visible past fuel book state = some read := by
    change (prepareWork source p world label (nameFence state past visible) fuel book (Request.invoke input mode).task).map
      (fun ready => ⟨ready.offers code, ready.destinations stack parents emitted⟩) = some read
    rw [compiled]
    rfl
  obtain ⟨original, beforeLeaf, beforeFront, beforePlan, plan, present, related, originalNext, body, front, scheduled, fired⟩ :=
    catalogue.realizes_move code stack parents emitted wellFormed shown moved
  obtain ⟨saved, found⟩ := Work.enter_destination catalogue present scheduled stack parents emitted
  let dest : Destination Context World := ⟨⟨plan.next, label, body, front ++ stack, parents, emitted⟩, saved⟩
  exact ⟨original, beforeLeaf, beforeFront, beforePlan, plan, present, related, originalNext, body, front, scheduled,
    from_firing code source p visible fuel here (read := read) built (dest := dest) found fired⟩

/-- An accepted retry offers exactly the retained step, with no condition
on the space that now holds the name of the original equation. -/
theorem retry (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (fuel : Nat) (before : Cursor code) (input : Input)
    (expected : Option Atom) (work : List EquationWork)
    (active : before.focus.leaf = .work (Request.retained input expected work).task)
    (plan : ReplyPlan source.environment p before.focus.world before.focus.scope (.retained input expected work))
    (compiled : prepareWork source p before.focus.world before.focus.scope (nameFence before.focus before.past visible)
      fuel before.book (Request.retained input expected work).task = some (.retry input expected work plan))
    {next : Focus Context World} (moved : Move source.environment p before.focus next) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = next := by
  obtain ⟨⟨world, label, leaf, stack, parents, emitted⟩, physical, wellFormed, shown, book, past⟩ := before
  change leaf = .work (Request.retained input expected work).task at active
  subst leaf
  let request := Request.retained input expected work
  let state : Focus Context World := ⟨world, label, .work request.task, stack, parents, emitted⟩
  let here : Cursor code := ⟨state, physical, wellFormed, shown, book, past⟩
  let checked : Work source p world label (nameFence state past visible) fuel request.task :=
    .retry input expected work plan
  let read : Read code source p := ⟨checked.offers code, checked.destinations stack parents emitted⟩
  have built : prepare code source p visible past fuel book state = some read := by
    change (prepareWork source p world label (nameFence state past visible) fuel book request.task).map
      (fun ready => ⟨ready.offers code, ready.destinations stack parents emitted⟩) = some read
    rw [compiled]
    rfl
  obtain ⟨reply, reachedWorld, body, front, licensed, scheduled, rfl⟩ :=
    (HEInvocationEntry.step_iff source.environment p request world label stack parents emitted next).mp moved
  obtain ⟨sameReply, sameWorld⟩ := HEEquationPresentation.retained_unique source.environment p world label
    input expected work licensed plan.permitted
  rw [sameReply] at scheduled
  let dest : Destination Context World := ⟨⟨plan.next, label, body, front ++ stack, parents, emitted⟩, []⟩
  have present : dest ∈ read.destinations :=
    Work.retry_destination (retained := nameFence state past visible) (allowance := fuel)
      plan scheduled stack parents emitted
  have fired : EncodedFiring code read.offers physical dest.focus :=
    plan.fires_in code scheduled stack parents emitted _ (fun _ member => member) wellFormed shown
  obtain ⟨command, step, runs, arrive⟩ := from_firing code source p visible fuel here (read := read) built present fired
  exact ⟨command, step, runs, by simpa only [dest, sameWorld] using arrive⟩

/-- A fresh choice at a reached request extends the one correspondence
used for the whole prefix. It need not fix new private names, but it may
not change protected names, the live continuation or earlier answers. -/
theorem extend_history {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    {visible : List String} {grant : FiringSchedule.Publication Expr → Bool} {command : HEReachedExecution.Command}
    {before : Cursor code} (step : Advance code source p visible grant command before)
    {first second : Focus Context World} {past : Trace Result} {prior adjust : Equiv.Perm String}
    {worldMap : Equiv.Perm World} {worlds : World → World → Prop}
    (history : Batches prior past before.past) (keepVisible : Fixes visible prior)
    (incoming : FocusAgrees worlds (renameFocus prior worldMap first) before.focus)
    (fixed : Fixes (nameFence before.focus before.past visible) adjust)
    (reached : FocusAgrees worlds (renameFocus adjust (Equiv.refl World) (renameFocus prior worldMap second))
      step.after.focus) :
    Fixes visible (adjust * prior) ∧
      FocusAgrees worlds (renameFocus (adjust * prior) worldMap second) step.after.focus ∧
      Batches (adjust * prior) (past ++ [heEmit (heView (restore first)) (heView (restore second))]) step.after.past := by
  obtain ⟨unchanged, priorHistory⟩ := HEPresentationReplay.keeps incoming fixed history
  have incoming' : FocusAgrees worlds (renameFocus (adjust * prior) worldMap first) before.focus := by
    rw [← renameFocus_extend, unchanged]
    exact incoming
  rw [renameFocus_extend] at reached
  obtain ⟨fixedVisible, _, _⟩ := HECoherentEquationReplay.keeps_interface before.focus before.past visible fixed
  refine ⟨fun name exposed => ?_, reached, ?_⟩
  · change adjust (prior name) = name
    rw [keepVisible name exposed]
    exact fixedVisible name exposed
  · rw [step.recorded]
    exact List.rel_append priorHistory (.cons (HECoherentTraceNames.emit_keeps_witness
      (named_views incoming') (named_views reached)) .nil)

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedReplay
