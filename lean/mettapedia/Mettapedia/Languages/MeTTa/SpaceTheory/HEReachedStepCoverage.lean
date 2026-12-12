module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationReachedReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRecordReplay

/-! Local completeness of the reached Transform cursor. The dispatcher
uses one source instruction at a time. Host availability is stated for
primitive reads; an equation retry uses its installed immutable ticket. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedStepCoverage

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Task Continuation)
open HEFocused (Focus Leaf NativeRequest)
open HEInvocationEntry (Input Mode Request Reply Licensed)
open HECheckedLookupPort (ReplyPlan)
open HEReachedOffers (Provider Work Destination)
open HEReachedExecution (Cursor advance)
open HEReachedPortReplay (Built Prepared from_work show_work task_eq)
open HEExecutablePorts (Move)
open HENativeOnTransform (Presentation)
open HECoherentEquationReplay (nameFence)
open HEWorldStepRenaming (renameFocus renameFocus_refl)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)

variable {Context World : Type}

structure PrimitiveReads (source : Provider Context World) : Prop where
  grounded : source.grounded.Available
  snapshot : ∀ model, source.environment.services.snapshots = some model →
    ∃ provided, source.snapshots = some provided ∧ CheckedSnapshotFrames.Reader.Available provided.reader

/-- The names needed by any reachable retry must have a ticket already;
the source frontier may refer to equations no longer in the world. -/
def TicketsReady {code : Presentation Context World} (before : Cursor code) : Prop :=
  ∀ retry ∈ HEEquationTickets.retained before.focus, (HEEquationTickets.recover before.book retry.1 retry.2).isSome = true

theorem TicketsReady.active {code : Presentation Context World} {before : Cursor code} (known : TicketsReady before)
    (input : Input) (expected : Option Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (work : List Spec.Eval.Steps.EquationWork)
    (entered : before.focus.leaf = .work (Request.retained input expected work).task) :
    (HEEquationTickets.recover before.book input work).isSome = true := by
  cases work with
  | nil => rfl
  | cons first rest => exact known (input, first :: rest) (HEEquationTickets.retained_active entered)

/-- If a step uses a freshening adjustment, it leaves the world as it
was. World-changing authority comes from exact primitive replies. -/
abbrev Reaches (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (after : Focus Context World) : Prop :=
  ∃ names : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) names ∧
    (names = Equiv.refl String ∨ after.world = before.focus.world) ∧
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = renameFocus names (Equiv.refl World) after

private theorem Reaches.exact {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    {visible : List String} {before : Cursor code} {after : Focus Context World}
    (ready : ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = after) : Reaches code source p visible before after := by
  obtain ⟨command, step, ran, arrived⟩ := ready
  exact ⟨Equiv.refl String, fun _ _ => rfl, .inl rfl, command, step, ran, by simpa only [renameFocus_refl] using arrived⟩

private theorem Reaches.adjusted {code : Presentation Context World} {source : Provider Context World} {p : Policy}
    {visible : List String} {before : Cursor code} {after : Focus Context World}
    (world : after.world = before.focus.world)
    (ready : ∃ names : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) names ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus names (Equiv.refl World) after) :
    Reaches code source p visible before after := by
  obtain ⟨names, kept, command, step, ran, reached⟩ := ready
  exact ⟨names, kept, .inr world, command, step, ran, reached⟩

private theorem immediate (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (mode : Mode)
    (entered : before.focus.leaf = .work (Request.invoke input mode).task)
    {reply : Reply} {updated : World} {body : Leaf} {front : List Continuation}
    (kind : reply = .error ∨ reply = .embedded)
    (licensed : Licensed source.environment p before.focus.world before.focus.scope (.invoke input mode) reply updated)
    (scheduled : HEInvocationEntry.continuation p source.environment.dispatch (.invoke input mode) reply = some (body, front)) :
    Reaches code source p visible before
      { before.focus with world := updated, leaf := body, stack := front ++ before.focus.stack } := by
  let state := before.focus
  let env := source.environment
  let fence := nameFence state before.past visible
  let route := HEInvocationOffers.choose env.dispatch source.callable input mode
  obtain ⟨compiled, computed, listed⟩ := HEInvocationOffers.compile_immediate env source.grounded p state.world state.scope
    input fence route kind licensed
  let plan : ReplyPlan env p state.world state.scope (.invoke input mode) := ⟨reply, updated, licensed⟩
  let checked : Prepared source p visible 0 before (Request.invoke input mode).task := .enter input mode compiled
  have built : Built checked :=
    HEReachedOffers.prepare_enter source p state.world state.scope fence 0 before.book input mode computed
  obtain ⟨tickets, found⟩ := Work.enter_destination compiled (plan := plan) listed scheduled
    state.stack state.parents state.emitted
  apply Reaches.exact
  exact from_work code source p visible 0 before entered built found
    (compiled.fires code listed scheduled state.stack state.parents state.emitted before.ready (show_work before entered))

theorem invocation (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (mode : Mode)
    (entered : before.focus.leaf = .work (Request.invoke input mode).task) (ready : source.grounded.Available)
    {after : Focus Context World} (moved : Move source.environment p before.focus after) :
    Reaches code source p visible before after := by
  let state := before.focus
  let env := source.environment
  obtain ⟨reply, updated, body, front, licensed, scheduled, rfl⟩ :=
    (HEInvocationEntry.step_iff env p (.invoke input mode) state.world state.scope state.stack state.parents
      state.emitted after).mp (by rw [← task_eq state entered]; exact moved)
  cases reply with
  | error => exact immediate code source p visible before input mode entered (.inl rfl) licensed scheduled
  | embedded => exact immediate code source p visible before input mode entered (.inr rfl) licensed scheduled
  | native operator arguments plan =>
    obtain ⟨outcome, produced, _⟩ := licensed.2.2.2
    exact Reaches.exact (HEReachedRecordReplay.grounded_reply code source p visible before input mode entered
      licensed scheduled (ready produced))
  | query work =>
    have unchanged : updated = state.world := licensed.1
    subst updated
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj
      (Option.some.inj (scheduled.symm.trans (HEEquationOrbitPort.query_continuation env p input mode work)))
    refine Reaches.adjusted (before := before) ?_ ?_
    · rfl
    · obtain ⟨names, kept, command, step, ran, arrived, _⟩ :=
        HEEquationReachedReplay.replay_frontier code source p visible before input mode entered licensed
      exact ⟨names, kept, command, step, ran, arrived⟩
  | use _ _ _ | exhausted => cases licensed

private theorem remaining_application (task : Task)
    (noInvocation : Request.recognize task = none) (noAtom : HEAtomEntry.Request.recognize task = none)
    (noSnapshot : HESnapshotEntry.covered task = false) (noBody : HEBodyEntry.covered task = false)
    (noMinimal : HEMinimalEntry.covered task = false) : HEApplicationEntry.covered task = true := by
  cases task <;> simp_all [Request.recognize, HEAtomEntry.Request.recognize, HESnapshotEntry.covered,
    HEBodyEntry.covered, HEMinimalEntry.covered, HEApplicationEntry.covered]

/-- Exhaust all authored instruction classes. The hypotheses are the
primitive read contracts and the invariant of the actual reached book,
not preaccepted catalogues or a witness for a future run. -/
theorem step (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (reads : PrimitiveReads source) (tickets : TicketsReady before)
    {after : Focus Context World} (moved : Move source.environment p before.focus after) :
    Reaches code source p visible before after := by
  let state := before.focus
  cases active : state.leaf with
  | returning batch => exact Reaches.exact (HEReachedReplay.returning code source p visible before batch active moved)
  | work task =>
    cases native : NativeRequest.recognize task with
    | some request =>
      exact Reaches.exact (HEReachedReplay.native code source p visible before request
        ((NativeRequest.recognize_exact native).symm ▸ active) moved)
    | none =>
      cases context : HEContextEntry.Request.recognize task with
      | some request =>
        exact Reaches.exact (HEReachedReplay.context code source p visible before request
          ((HEContextEntry.Request.recognize_exact context).symm ▸ active) moved)
      | none =>
        cases invoke : Request.recognize task with
        | some request =>
          have entered : state.leaf = .work request.task := (Request.recognize_exact invoke).symm ▸ active
          cases request with
          | invoke input mode => exact invocation code source p visible before input mode entered reads.grounded moved
          | retained input expected work =>
            exact Reaches.exact (HEEquationReachedReplay.retry_installed code source p visible before input expected work
              entered (tickets.active input expected work entered) moved)
        | none =>
          cases atom : HEAtomEntry.Request.recognize task with
          | some request =>
            have entered : state.leaf = .work request.task := (HEAtomEntry.Request.recognize_exact atom).symm ▸ active
            obtain ⟨_, _, shape⟩ := (HEAtomEntry.step_iff source.environment p request state.world state.scope state.stack
              state.parents state.emitted after).mp (by rw [← task_eq state entered]; exact moved)
            have unchanged : after.world = state.world := by rw [shape]
            exact Reaches.adjusted (before := before) (after := after) unchanged
              (HEReachedRecordReplay.atom_move code source p visible before request entered moved)
          | none =>
            by_cases snapshot : HESnapshotEntry.covered task = true
            · obtain ⟨_, _, _, planned, _⟩ :=
                (HESnapshotEntry.step_iff source.environment p task snapshot state.world state.scope state.stack state.parents
                  state.emitted after).mp (by rw [← task_eq state active]; exact moved)
              obtain ⟨_, enabled⟩ := planned.enabled
              obtain ⟨_, selected, supplies⟩ := reads.snapshot _ enabled
              exact Reaches.exact (HEReachedRecordReplay.snapshot_move code source p visible before task active snapshot
                selected supplies moved)
            · have noSnapshot := Bool.eq_false_iff.mpr snapshot
              by_cases body : HEBodyEntry.covered task = true
              · obtain ⟨_, _, _, shape⟩ := (HEBodyEntry.step_iff source.environment p task body state.world state.scope
                  state.stack state.parents state.emitted after).mp (by rw [← task_eq state active]; exact moved)
                have unchanged : after.world = state.world := by rw [shape]
                exact Reaches.adjusted (before := before) (after := after) unchanged
                  (HEReachedPortReplay.body_move code source p visible before active body moved)
              · by_cases ordinary : HEMinimalEntry.covered task = true
                · exact Reaches.exact (HEReachedPortReplay.minimal_move code source p visible before active
                    ⟨ordinary, native, context, noSnapshot⟩ moved)
                · have application := remaining_application task invoke atom noSnapshot
                    (Bool.eq_false_iff.mpr body) (Bool.eq_false_iff.mpr ordinary)
                  exact Reaches.exact (HEReachedReplay.application code source p visible before task active application moved)

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedStepCoverage
