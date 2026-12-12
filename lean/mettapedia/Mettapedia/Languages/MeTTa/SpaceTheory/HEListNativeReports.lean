module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSequence

/-!
# Reports from an entered list-backed HE native request

The entered request may return through any number of saved parents with empty stacks.
The native reply fixes the reached world and ordered batch; returning and publishing
need no further offers. The relation below covers the actual finite provider and the
existing source steps until the caller has a complete report. A native request followed
by another computation in a saved continuation requires that computation's own offers.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEListNativeReports

open Mettapedia.GSLT.Contracts.OccurrenceExecution
  (MatchingSteps ofTerm completed readCompleted completed_iff ofTerm_functional reports reports_congr stuck_is_not_completed)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Trace)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result WorldEnvironment Policy)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Control Continuation WorldConfiguration)
open HEFocused (Focus NativeRequest Parent)
open HEExecutablePorts (Move EncodedFiring listEnvironment nativeOffers)
open HEFinitePorts (NativeList)
open HENativeOnTransform (Presentation)
open HEControlOnTransform (encodeFocus rules)
open EvaluationObservations (heView heEmit)
open MachineReports (single single_wellFormed heStoreShows)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store publish_wellFormed)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (portPoints)
open Rows (matcher answers machineSystem bagOf)

variable {Context World : Type}

def entry (request : NativeRequest) (world : World) (scope : Context)
    (parents : List (Parent Context)) (emitted : List Result) : Focus Context World :=
  ⟨world, scope, .work request.task, [], parents, emitted⟩

abbrev EmptyParents (parents : List (Parent Context)) := ∀ parent ∈ parents, parent.stack = []

/-- The provider covers the entered request and then the return and publication boundary.
The parent identity, current world and already published answers are not restricted. -/
private def Supported (origin state : Focus Context World) : Prop :=
  state = origin ∨ ∃ world scope answers parents emitted, EmptyParents parents ∧
    state = ⟨world, scope, .returning answers, [], parents, emitted⟩

private theorem enclose_unfinished (world : World) (scope : Context) (control : Control Context)
    (stack : List Continuation) (parents : List (Parent Context)) (seen : List Result)
    (active : (heView (⟨world, scope, control, stack, seen⟩ : WorldConfiguration Context World)).finished ≠ true) :
    (heView (HEFocused.enclose world scope control stack parents seen)).finished ≠ true := by
  induction parents generalizing scope control stack with
  | nil => exact active
  | cons parent outer ih =>
    exact ih parent.scope (.context scope control stack) parent.stack Bool.false_ne_true

section Reports

variable (code : Presentation Context World) (base : WorldEnvironment Context World) (fetch : NativeList Context World)
  (p : Policy) (request : NativeRequest) (world : World) (scope : Context)
  (parents : List (Parent Context)) (seen : List Result)

local notation "host" => listEnvironment base fetch
local notation "origin" => entry request world scope parents seen
local notation "available" => nativeOffers code base fetch p request world scope
local notation "program" => machineSystem (portPoints available) rules

private theorem keeps_scope (empty : EmptyParents parents) {before target : Focus Context World}
    (supported : Supported origin before) (stepped : Move host p before target) : Supported origin target := by
  rcases supported with equal | ⟨current, active, answerBatch, older, emitted, emptyOlder, equal⟩
  · rw [equal] at stepped
    obtain ⟨returned, reached, _, rfl⟩ := (HEFocused.native_step_iff request world scope [] parents seen target).mp stepped
    exact Or.inr ⟨reached, scope, returned, parents, seen, empty, rfl⟩
  · rw [equal] at stepped
    have next := (HEFocused.return_step_iff current active answerBatch older emitted target).mp stepped
    cases older with
    | nil =>
      cases answerBatch with
      | nil => cases next
      | cons first rest =>
        obtain rfl := Option.some.inj next
        have noParents : EmptyParents ([] : List (Parent Context)) := fun _ impossible => by cases impossible
        exact Or.inr ⟨current, active, rest, [], emitted ++ [first], noParents, rfl⟩
    | cons parent outer =>
      obtain rfl := Option.some.inj next
      exact Or.inr ⟨current, parent.scope, answerBatch, outer, emitted,
        fun caller inside => emptyOlder caller (List.mem_cons_of_mem _ inside),
        by rw [emptyOlder parent List.mem_cons_self]⟩

private theorem local_move (physical : Store Expr) {before target : Focus Context World}
    (supported : Supported origin before) (ready : physical.WellFormed) (shown : bagOf physical = {encodeFocus code before})
    (stepped : Move host p before target) : EncodedFiring code available physical target := by
  rcases supported with equal | ⟨current, active, answerBatch, older, emitted, _, equal⟩
  · rw [equal] at shown stepped
    exact (HEExecutablePorts.native_fires_iff code base fetch p request world scope [] parents seen ready shown target).mpr stepped
  · rw [equal] at shown stepped
    exact (HEExecutablePorts.return_fires_iff code host p available current active answerBatch older emitted ready shown target).mpr
      ((HEFocused.return_step_iff current active answerBatch older emitted target).mp stepped)

private def represented (state : WorldConfiguration Context World) (physical : Store Expr) : Prop :=
  Supported origin (HEFocused.focus state) ∧ physical.WellFormed ∧ heStoreShows code state physical

private theorem successor_ready {before next : Store Expr} (ready : before.WellFormed)
    (fired : Fires matcher (answers (portPoints available)) rules before next) : next.WellFormed := by
  obtain ⟨point, _, rfl⟩ := (fires_iff matcher (answers (portPoints available)) rules before next).mp fired
  exact publish_wellFormed ready point.2.base

private theorem actual_matching (empty : EmptyParents parents) :
    MatchingSteps (source := HEControlOnTransform.source host p) (target := program)
      (represented code request world scope parents seen) := by
  constructor
  · rintro before target physical ⟨scopeKnown, ready, shown⟩ sourceStep
    have moved := HEFocused.focus_step ((HEControlOnTransform.source_step_iff host p _ _).mp sourceStep)
    obtain ⟨next, fired, reads⟩ := local_move code base fetch p request world scope parents seen physical
      scopeKnown ready shown moved
    exact ⟨next, fired, keeps_scope base fetch p request world scope parents seen empty scopeKnown moved,
      successor_ready code base fetch p request world scope ready fired, reads⟩
  · rintro before physical next ⟨scopeKnown, ready, shown⟩ fired
    obtain ⟨target, moved, reads⟩ := HEExecutablePorts.reflects_some code host p available ready shown fired
    refine ⟨HEFocused.restore target, ?_, ?_, successor_ready code base fetch p request world scope ready fired, ?_⟩
    · have sourceStep := HEControlOnTransform.source_of_focus host p (HEControlOnTransform.all_covered _) moved
      exact (HEFocused.restore_focus before) ▸ sourceStep
    · rw [HEFocused.focus_restore]
      exact keeps_scope base fetch p request world scope parents seen empty scopeKnown moved
    · simpa only [heStoreShows, HEFocused.focus_restore] using reads

private theorem determinate_view {first second : WorldConfiguration Context World} {physical : Store Expr}
    (a : heStoreShows code first physical) (b : heStoreShows code second physical) : heView first = heView second :=
  congrArg heView (HEFocused.focusing.injective (HEControlOnTransform.encodeFocus_injective code
    (Multiset.singleton_inj.mp (a.symm.trans b))))

/-- The exact publication word of a completed execution, with existence of a path
in both directions. -/
theorem trace_iff (empty : EmptyParents parents) (trace : Trace Result) :
    completed (sys := HEControlOnTransform.source host p) heView (·.finished = true) heEmit
      (HEFocused.restore origin) trace ↔
    readCompleted (sys := program) (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit
      (single (encodeFocus code origin)) trace := by
  refine completed_iff heView (ofTerm (heStoreShows code) heView)
    (actual_matching code base fetch p request world scope parents seen empty) (fun h => ⟨_, h.2.2, rfl⟩)
    (ofTerm_functional (shows := heStoreShows code) (view := heView) (determinate_view code)) ?_ (·.finished = true) heEmit trace
  refine ⟨?_, single_wellFormed _, ?_⟩
  · rw [HEFocused.focus_restore]
    exact Or.inl rfl
  · rw [heStoreShows, HEFocused.focus_restore]
    rfl

/-- Complete-report equivalence at all demands, with a proof of every source and
machine step in this region from the executable list and the actual return rules. -/
theorem reports_iff (empty : EmptyParents parents) (demand : Demand)
    (answer : Mettapedia.GSLT.Contracts.OccurrenceObservers.Result Result demand) :
    reports (completed (sys := HEControlOnTransform.source host p) heView (·.finished = true) heEmit
      (HEFocused.restore origin)) demand answer ↔
    reports (readCompleted (sys := program) (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit
      (single (encodeFocus code origin))) demand answer :=
  reports_congr (trace_iff code base fetch p request world scope parents seen empty) demand answer

/-- The same exact source word can be witnessed by executing the specialized scheduler,
not just by listing a path of possible firings. -/
theorem scheduled_trace_iff (empty : EmptyParents parents)
    (plan : SpecializedAsks matcher (answers (portPoints available))) (trace : Trace Result) :
    completed (sys := HEControlOnTransform.source host p) heView (·.finished = true) heEmit
      (HEFocused.restore origin) trace ↔
      FiringSequence.ScheduledRead matcher (answers (portPoints available)) rules plan
        (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit (single (encodeFocus code origin)) trace :=
  (trace_iff code base fetch p request world scope parents seen empty trace).trans
    (FiringSequence.compiled_readCompleted_iff matcher (answers (portPoints available)) rules plan _ _ _ _ _)

/-- No service reply is different from a reply with zero answers. There is no completed
schedule for an unanswered native request, including one with a saved context. -/
theorem missing_reply_has_no_trace (empty : EmptyParents parents)
    (missing : fetch scope world request.name.erase request.operation.erase request.argument.erase request.frame = [])
    (plan : SpecializedAsks matcher (answers (portPoints available))) (trace : Trace Result) :
    ¬ FiringSequence.ScheduledRead matcher (answers (portPoints available)) rules plan
      (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit (single (encodeFocus code origin)) trace := by
  intro scheduled
  have original := (scheduled_trace_iff code base fetch p request world scope parents seen empty plan trace).mpr scheduled
  refine stuck_is_not_completed (sys := HEControlOnTransform.source host p) heView (·.finished = true) heEmit
    (start := HEFocused.restore origin) ?_ ?_ trace original
  · intro next step
    have moved := HEFocused.focus_step ((HEControlOnTransform.source_step_iff host p _ _).mp step)
    have atEntry : Move host p origin (HEFocused.focus next) := (HEFocused.focus_restore origin) ▸ moved
    obtain ⟨answers, reached, offered, _⟩ := (HEFocused.native_step_iff request world scope [] parents seen _).mp atEntry
    change (answers, reached) ∈ fetch scope world request.name.erase request.operation.erase request.argument.erase request.frame at offered
    rw [missing] at offered
    cases offered
  · exact enclose_unfinished world scope (.work request.task) [] parents seen Bool.false_ne_true

end Reports

#print axioms trace_iff
#print axioms reports_iff
#print axioms scheduled_trace_iff
#print axioms missing_reply_has_no_trace

end Mettapedia.Languages.MeTTa.SpaceTheory.HEListNativeReports
