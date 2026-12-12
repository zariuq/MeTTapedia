module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedPortReplay

/-! Use a checked fresh-name orbit to enter the exact raw records of a
source equation frontier. Published answers and saved continuations are
protected by one name choice for the whole batch. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationReachedReplay

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Eval.Steps (EquationWork EquationFrontierRel)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open RecursiveTasks.Contextual (Task Continuation)
open EquationOrbitCatalogue (WorkAgrees)
open HEFocused (Focus Leaf)
open HENativeOnTransform (Presentation)
open HEInvocationEntry (Input Mode Request Licensed)
open HECheckedLookupPort (Batch)
open HEReachedOffers (Provider Work Destination Read)
open HEReachedExecution (Cursor advance advance_complete Presented execute)
open HEReachedPortReplay (Built read_work show_work task_eq)
open HECoherentEquationReplay (nameFence keeps_interface)
open HEWorldStepRenaming (renameFocus renameFocus_fixed renameLeaf renameParent)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (portPoints)

variable {Context World : Type}

private theorem chooses_equations (source : Provider Context World) (p : Policy) (world : World) (label : Context)
    (input : Input) (mode : Mode) (safe : mode.mayInvoke input)
    (ordinary : NonGroundedCallRel source.environment.dispatch input.value.erase)
    {work : List EquationWork}
    (legal : EquationFrontierRel (source.environment.view world label) (mode.protect input.live)
      input.value.erase input.frame.bindings work) :
    HEInvocationOffers.choose source.environment.dispatch source.callable input mode = .equations safe ordinary := by
  have licensed : Licensed source.environment p world label (.invoke input mode) (.query work) world :=
    ⟨rfl, safe, ordinary, legal⟩
  have lane := (HEInvocationOffers.choose source.environment.dispatch source.callable input mode).covers_lane licensed
  cases route : HEInvocationOffers.choose source.environment.dispatch source.callable input mode with
  | equations => rfl
  | error | embedded | grounded =>
    rw [route] at lane
    cases lane

theorem renames_outcome (state : Focus Context World) (past : Trace Result) (visible : List String)
    (input : Input) (mode : Mode) (active : state.leaf = .work (Request.invoke input mode).task)
    (work : List EquationWork) {names : Equiv.Perm String} (fixed : Fixes (nameFence state past visible) names) :
    renameFocus names (Equiv.refl World) {state with leaf := HEEquationOrbitPort.nextLeaf input mode work} =
      {state with leaf := HEEquationOrbitPort.nextLeaf input mode (work.map (EquationWork.rename names))} := by
  obtain ⟨_, focuses, _⟩ := keeps_interface state past visible fixed
  have same := renameFocus_fixed focuses
  have stack : state.stack.map (Continuation.rename names) = state.stack := congrArg Focus.stack same
  have parents : state.parents.map (renameParent names) = state.parents := congrArg Focus.parents same
  have emitted : state.emitted.map (Result.rename names) = state.emitted := congrArg Focus.emitted same
  have localTask : ((Request.invoke input mode).task).rename names = (Request.invoke input mode).task := by
    have leaves := congrArg Focus.leaf same
    change renameLeaf names state.leaf = state.leaf at leaves
    rw [active] at leaves
    exact Leaf.work.inj leaves
  have leaf : renameLeaf names (HEEquationOrbitPort.nextLeaf input mode work) =
      HEEquationOrbitPort.nextLeaf input mode (work.map (EquationWork.rename names)) := by
    cases mode with
    | typed expected =>
      obtain ⟨liveEq, scopeEq, valueEq, expectedEq, frameEq⟩ :
          input.live.map (renameTypeVars names) = input.live ∧ input.scope.map names = input.scope ∧
          input.value.rename names = input.value ∧ renameTypeVars names expected = expected ∧
          input.frame.rename names = input.frame := by
        simpa only [Request.task, Task.rename, Task.call.injEq] using localTask
      cases work with
      | nil => simp [HEEquationOrbitPort.nextLeaf, renameLeaf, Result.rename, valueEq, frameEq]
      | cons first rest =>
        simp only [HEEquationOrbitPort.nextLeaf, renameLeaf, Request.task, Mode.expected, Task.rename, List.map_cons,
          liveEq, scopeEq, valueEq, expectedEq, frameEq]
    | raw caller =>
      obtain ⟨liveEq, scopeEq, _, valueEq, frameEq⟩ :
          input.live.map (renameTypeVars names) = input.live ∧ input.scope.map names = input.scope ∧
          caller.map (renameTypeVars names) = caller ∧ input.value.rename names = input.value ∧
          input.frame.rename names = input.frame := by
        simpa only [Request.task, Task.rename, Task.invocation.injEq] using localTask
      cases work with
      | nil => simp [HEEquationOrbitPort.nextLeaf, renameLeaf, Result.rename, frameEq]
      | cons first rest =>
        simp only [HEEquationOrbitPort.nextLeaf, renameLeaf, Request.task, Mode.expected, Task.rename, List.map_cons,
          liveEq, scopeEq, valueEq, frameEq]
  simp only [renameFocus, Equiv.refl_apply, stack, parents, emitted, leaf]

/-- An accepted finite name catalogue covers the entire source frontier
with the *exact* renamed raw records, not just their binding theories.
The larger budget leaves the chosen fresh instances and index unchanged. -/
theorem select_frontier (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (mode : Mode)
    (active : before.focus.leaf = .work (Request.invoke input mode).task)
    (safe : mode.mayInvoke input) (ordinary : NonGroundedCallRel source.environment.dispatch input.value.erase)
    {budget : Nat} {batches : List (Batch (source.environment.view before.focus.world before.focus.scope) input mode)}
    (catalogue : HEEquationOrbitPort.compile (source.environment.view before.focus.world before.focus.scope) input mode
      (nameFence before.focus before.past visible) budget = some batches)
    {work : List EquationWork}
    (legal : EquationFrontierRel (source.environment.view before.focus.world before.focus.scope) (mode.protect input.live)
      input.value.erase input.frame.bindings work) :
    ∃ names : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) names ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus names (Equiv.refl World)
          {before.focus with leaf := HEEquationOrbitPort.nextLeaf input mode work} ∧
        (HEEquationTickets.recover step.after.book input (work.map (EquationWork.rename names))).isSome = true := by
  let state := before.focus
  let here := source.environment.view state.world state.scope
  let fence := nameFence state before.past visible
  obtain ⟨names, fixed, base, listed, related⟩ := HEEquationOrbitPort.compile_covers catalogue legal
  have keep : Fixes fence names := fun name seen => fixed name
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ seen)))
  have agreed : List.Forall₂ WorkAgrees base.val (work.map (EquationWork.rename names)) :=
    MachineReports.UpToRenaming.forall₂_symm_of (fun _ _ same =>
      ⟨same.position.symm, same.left.symm, same.right.symm, same.pattern.symm, same.body.symm, same.bindings.symm⟩) related
  have heForm : ∀ job ∈ work.map (EquationWork.rename names),
      Spec.Match.SolutionTheory.HEAssignmentsNonVariable job.bindings := by
    intro job member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, occurrence⟩ := legal.occurrence present
    exact Spec.Eval.Steps.HEMergeRel.nonVariable_rename names occurrence.result.1.nonVariable
  have pairing : ∀ {xs ys : List EquationWork}, List.Forall₂ WorkAgrees xs ys →
      (∀ job ∈ ys, Spec.Match.SolutionTheory.HEAssignmentsNonVariable job.bindings) →
      List.Forall₂ HEEquationRecordSelection.Reselected xs ys := by
    intro xs ys paired shapes
    induction paired with
    | nil => exact .nil
    | cons here _ ih =>
        exact .cons ⟨here, shapes _ List.mem_cons_self⟩
          (ih fun job member => shapes job (List.mem_cons_of_mem _ member))
  have exactShape := pairing agreed heForm
  obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp listed
  obtain ⟨recordFuel, selected⟩ := HEEquationRecordSelection.select_eventually p input base exactShape
  let fuel := budget + recordFuel
  obtain ⟨batch, checked, records⟩ := selected fuel (by dsimp [fuel]; omega)
  have larger := HEEquationOrbitPort.compile_stable here input mode fence catalogue recordFuel
  let request := (Request.invoke input mode).task
  let workChoice := (work.map (EquationWork.rename names)).map EquationWork.bindings
  let compiled : HEReachedPortReplay.Prepared source p visible fuel before request :=
    Work.selectedEquation input mode safe ordinary batch
  have prepared : Built compiled (some (.equations index workChoice)) :=
    HEReachedOffers.prepare_selectedEquation source p state.world state.scope fence fuel before.book input mode
      safe ordinary (chooses_equations source p state.world state.scope input mode safe ordinary legal)
      larger index atIndex workChoice checked
  let destination : Destination Context World :=
    ⟨{state with leaf := HEEquationOrbitPort.nextLeaf input mode batch.val}, [HEEquationTickets.capture batch]⟩
  have present : destination ∈ compiled.destinations state.stack state.parents state.emitted :=
    List.mem_singleton_self _
  let plan := HECheckedLookupPort.enter source.environment p state.world state.scope input mode batch safe ordinary
  have fired : HEExecutablePorts.EncodedFiring code (compiled.offers code) before.physical destination.focus :=
    plan.fires_in code (HEEquationOrbitPort.query_continuation source.environment p input mode batch.val)
      state.stack state.parents state.emitted _ (fun _ mem => mem) before.ready (show_work before active)
  let read : Read code source p := ⟨compiled.offers code, compiled.destinations state.stack state.parents state.emitted⟩
  obtain ⟨written, firing, decoded⟩ := fired
  obtain ⟨picked, member, applied⟩ := (fires_iff Rows.matcher (Rows.answers (portPoints read.offers))
    HEControlOnTransform.rules before.physical written).mp firing
  have shown : Presented code (FiringSchedule.event before.physical picked.2).after destination := by
    rw [show (FiringSchedule.event before.physical picked.2).after = written from applied.symm]
    exact decoded
  obtain ⟨skip, sufficient, executes⟩ := advance_complete code source p visible (fun _ => true) fuel before
    (read := read) (read_work code source p visible fuel before active prepared) present member rfl shown
  obtain ⟨step, ran, reached, actualRead⟩ := executes sufficient le_rfl
  obtain ⟨installed, listed, _, installedBook⟩ := step.installed
  have listedHere : installed ∈ read.destinations := by rw [← actualRead]; exact listed
  have exactDest : installed = destination := List.mem_singleton.mp listedHere
  rw [exactDest] at installedBook
  refine ⟨names, keep, ⟨fuel, sufficient, skip, some (.equations index workChoice)⟩, step, ran, ?_, ?_⟩
  · rw [renames_outcome state before.past visible input mode active work keep]
    simpa only [destination, records] using reached
  · rw [← records]
    cases shape : batch.val with
    | nil => rfl
    | cons first rest =>
      have activeRetry : step.after.focus.leaf = .work (Request.retained input mode.expected (first :: rest)).task := by
        simp only [reached, destination, shape, HEEquationOrbitPort.nextLeaf]
      have needed := HEEquationTickets.retained_active activeRetry
      rw [installedBook, HEEquationTickets.sweep_preserves _ _ needed, ← shape]
      exact HEEquationTickets.recover_captured batch before.book List.suffix_rfl

/-- An independently licensed equation lookup needs no assumed accepted
catalogue: finite orbit enumeration and exact record selection both acquire
sufficient allowance, preserving the ticket for the renamed frontier. -/
theorem replay_frontier (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (mode : Mode)
    (active : before.focus.leaf = .work (Request.invoke input mode).task) {work : List EquationWork}
    (licensed : Licensed source.environment p before.focus.world before.focus.scope (.invoke input mode)
      (.query work) before.focus.world) :
    ∃ names : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) names ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus names (Equiv.refl World)
          {before.focus with leaf := HEEquationOrbitPort.nextLeaf input mode work} ∧
        (HEEquationTickets.recover step.after.book input (work.map (EquationWork.rename names))).isSome = true := by
  obtain ⟨_, safe, ordinary, legal⟩ := licensed
  obtain ⟨lower, ready⟩ := HEEquationOrbitPort.compile_eventually
    (source.environment.view before.focus.world before.focus.scope) input mode (nameFence before.focus before.past visible)
  obtain ⟨_, catalogue⟩ := ready lower le_rfl
  exact select_frontier code source p visible before input mode active safe ordinary catalogue legal

private theorem ticket_ready (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (expected : Option Atom) (work : List EquationWork)
    (saved : (HEEquationTickets.recover before.book input work).isSome = true) :
    ∃ lower, ∃ plan : HECheckedLookupPort.ReplyPlan source.environment p before.focus.world before.focus.scope
        (.retained input expected work),
      Built (Work.retry (source := source) (retained := nameFence before.focus before.past visible)
        (allowance := lower) input expected work plan) := by
  obtain ⟨evidence, found⟩ := Option.isSome_iff_exists.mp saved
  obtain ⟨lower, checked⟩ := HECheckedLookupPort.resume_eventually source.environment p before.focus.world before.focus.scope
    input expected work evidence.down
  obtain ⟨plan, ready⟩ := checked lower le_rfl
  exact ⟨lower, plan, HEReachedOffers.prepare_retry source p before.focus.world before.focus.scope _ lower before.book
    input expected work found ready⟩

/-- A saved frontier makes retry available at a finite allowance. The
world may have changed since the frontier was entered. Its view is
not inspected by this proof or by the retry computation. -/
theorem retry_installed (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (expected : Option Atom) (work : List EquationWork)
    (active : before.focus.leaf = .work (Request.retained input expected work).task)
    (saved : (HEEquationTickets.recover before.book input work).isSome = true)
    {after : Focus Context World} (moved : HEExecutablePorts.Move source.environment p before.focus after) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = after := by
  obtain ⟨lower, plan, compiled⟩ := ticket_ready code source p visible before input expected work saved
  exact HEReachedReplay.retry code source p visible lower before input expected work active plan
    compiled moved

theorem retry_progress (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (expected : Option Atom) (work : List EquationWork)
    (active : before.focus.leaf = .work (Request.retained input expected work).task)
    (saved : (HEEquationTickets.recover before.book input work).isSome = true) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step := by
  obtain ⟨lower, plan, compiled⟩ := ticket_ready code source p visible before input expected work saved
  obtain ⟨body, frames, schedule⟩ := plan.schedules
  let state := before.focus
  let after : Focus Context World := ⟨plan.next, state.scope, body, frames ++ state.stack, state.parents, state.emitted⟩
  have moved : HEExecutablePorts.Move source.environment p before.focus after := by
    rw [task_eq before.focus active]
    exact (HEInvocationEntry.step_iff source.environment p (.retained input expected work)
      state.world state.scope state.stack state.parents state.emitted after).mpr ⟨plan.reply, plan.next, body, frames,
        plan.permitted, schedule, rfl⟩
  obtain ⟨command, step, executes, _⟩ := HEReachedReplay.retry code source p visible lower before input expected work active plan
    compiled moved
  exact ⟨command, step, executes⟩

/-- A nonempty legal frontier uses two actual commands: seal the exact
renamed batch, then start its first occurrence by recovering the installed
certificate. The second command does not need an externally supplied step. -/
theorem selects_then_retries (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (mode : Mode)
    (active : before.focus.leaf = .work (Request.invoke input mode).task)
    (safe : mode.mayInvoke input) (ordinary : NonGroundedCallRel source.environment.dispatch input.value.erase)
    {first : EquationWork} {rest : List EquationWork}
    (legal : EquationFrontierRel (source.environment.view before.focus.world before.focus.scope) (mode.protect input.live)
      input.value.erase input.frame.bindings (first :: rest)) :
    ∃ names : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) names ∧
      ∃ enter retry after, execute code source p visible (fun _ => true) [enter, retry] before = some after ∧
        HEExecutablePorts.Move source.environment p
          (renameFocus names (Equiv.refl World) {before.focus with leaf := HEEquationOrbitPort.nextLeaf input mode (first :: rest)})
          after.focus := by
  obtain ⟨names, fixed, initial, entered, ran, reached, holds⟩ :=
    replay_frontier code source p visible before input mode active ⟨rfl, safe, ordinary, legal⟩
  have retained : entered.after.focus.leaf = .work
      (Request.retained input mode.expected ((first :: rest).map (EquationWork.rename names))).task := by
    rw [reached, renames_outcome before.focus before.past visible input mode active (first :: rest) fixed]
    rfl
  obtain ⟨retry, final, resumed⟩ := retry_progress code source p visible entered.after input mode.expected _ retained holds
  refine ⟨names, fixed, initial, retry, final.after, ?_, ?_⟩
  · apply Option.bind_eq_some_iff.mpr
    refine ⟨entered, ran, ?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨final, resumed, rfl⟩
  · rw [← reached]
    exact final.move

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationReachedReplay
