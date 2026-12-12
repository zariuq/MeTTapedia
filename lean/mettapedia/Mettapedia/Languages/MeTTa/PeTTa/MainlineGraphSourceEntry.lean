module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolution
import all Init.Control.Except

@[expose] public section

/-!
# Source entries for a committed PeTTa graph call

After the registered route has committed, a saturated invocation enters
the source resolver. An undersaturated invocation instead unifies the
original output with a private `partial(Fun, Args)`. That compound holds
the reached argument-list root itself, and there is no invocation catcher
around this equality. Neither branch restarts registration.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntry

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeTerm (Addr Memory MemoryError)
open Mettapedia.Logic.LP.RuntimeQuery (QueryError QueryMaterializer)
open Mettapedia.Logic.LP.RuntimeRetainedCheckpoint (Extends allocation_extends allocation_layout)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.RuntimeControl (RuntimeGoal Session World)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open MainlineGraphReduce (Invocation)
open MainlineReachedDispatch (Callable Selects)
open MainlineReachedLength (Stop phaseAfterCommit)
open MainlineOpenApplication (Phase allowedArities)

def partialSymbol : Sigma.functionSymbols := ⟨"partial", 2⟩

def preparePartial (memory : Memory Sigma.scoped) (entered : Invocation Sigma) :
    Except MemoryError (Addr × Memory Sigma.scoped) := do
  let (base, named) ← memory.allocate (.const (.atom entered.head))
  named.allocate (.app partialSymbol #[base, entered.spine])

theorem prepared_partial_layout (memory : Memory Sigma.scoped) (entered : Invocation Sigma)
    {closure : Addr} {ready : Memory Sigma.scoped}
    (built : preparePartial memory entered = .ok (closure, ready)) :
    closure = memory.heap.size + 1 ∧
    ready.heap = (memory.heap.push (.const (.atom entered.head))).push
      (.app partialSymbol #[memory.heap.size, entered.spine]) ∧
    Extends memory ready := by
  unfold preparePartial at built
  cases named : memory.allocate (.const (.atom entered.head)) with
  | error _ => simp [named, bind, Except.bind] at built
  | ok parts =>
      obtain ⟨base, withName⟩ := parts
      simp only [named, bind, Except.bind] at built
      obtain ⟨nameAt, nameHeap, _⟩ := allocation_layout named
      obtain ⟨closureAt, closureHeap, _⟩ := allocation_layout built
      refine ⟨?_, ?_, (allocation_extends named).trans (allocation_extends built)⟩
      · simp [closureAt, nameHeap]
      · rw [closureHeap, nameHeap, nameAt]

/-- Only the name and the private compound were added. In particular the
second child is the existing list root, not a new list with the same values. -/
theorem partial_holds_original_spine (memory : Memory Sigma.scoped) (entered : Invocation Sigma)
    {closure : Addr} {ready : Memory Sigma.scoped}
    (built : preparePartial memory entered = .ok (closure, ready)) :
    ready.heap[closure]? = some (.app partialSymbol #[memory.heap.size, entered.spine]) ∧
    ready.heap[memory.heap.size]? = some (.const (.atom entered.head)) := by
  obtain ⟨atClosure, heap, _⟩ := prepared_partial_layout memory entered built
  simp [heap, atClosure, Array.getElem_push]

def partialMaterializer :
    QueryMaterializer Sigma (RuntimeGoal Sigma.scoped) (Invocation Sigma) where
  materialize memory _ entered := do
    let (closure, ready) ← preparePartial memory entered
    pure ⟨ready, [.unify entered.destination closure], []⟩

theorem partial_selects_original_output_unification (memory : Memory Sigma.scoped) (scope : Nat)
    (entered : Invocation Sigma) {closure : Addr} {ready : Memory Sigma.scoped}
    (built : preparePartial memory entered = .ok (closure, ready)) :
    partialMaterializer.materialize memory scope entered =
      .ok ⟨ready, [.unify entered.destination closure], []⟩ := by
  simp [partialMaterializer, built, bind, Except.bind, pure, Except.pure]

theorem partial_reaches_the_canonical_unifier (program : SourceSignature.Program)
    (state : RuntimeControl.State Sigma) (entered : Invocation Sigma) (closure : Addr)
    (rest : List (RuntimeGoal Sigma.scoped)) (phase : state.phase = .dispatch)
    (pending : state.control.current = .unify entered.destination closure :: rest) :
    RuntimeControl.stepWith SourceRuntime.services program state =
      RuntimeQuery.beginUnifyStep state entered.destination closure rest := by
  simp [RuntimeControl.stepWith, RuntimeQuery.stepCoreWithMeta, RuntimeQuery.dispatchActionStep,
    phase, pending, RuntimeControl.dispatchActionWith]

abbrev Boundary := Stop (World Sigma) QueryError

def openInvocation (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) : Except Boundary (Session Sigma) :=
  (MainlineGraphResolution.openOnSpine MainlineGraphResolution.materializer world retainedTop entered owns).mapError
    (fun problem => .source (.source problem))

def openPartial (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) : Except Boundary (Session Sigma) :=
  (MainlineGraphResolution.openOnSpine partialMaterializer world retainedTop entered owns).mapError
    (fun problem => .source (.source problem))

def openPhase (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) (entry : Callable) :
    Phase → Except Boundary (Session Sigma)
  | .saturated => openInvocation world retainedTop entered owns
  | .undersaturated => openPartial world retainedTop entered owns
  | .overapplied => .error (.overapplication (IntrinsicTypeFacts.named entered.head)
      (allowedArities entry.inputArities) entered.actuals.length)

/-- The caller offers the arities and native facts reached after operand
evaluation. The registration test has already selected the length route. -/
def openCommitted (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) (entry : Callable) : Except Boundary (Session Sigma) :=
  openPhase world retainedTop entered owns entry (phaseAfterCommit entry entered.actuals.length)

theorem committed_entry_executes_the_selected_source_phase
    (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) (entry : Callable) {phase : Phase}
    (selected : Selects entry entered.actuals.length phase) :
    openCommitted world retainedTop entered owns entry = openPhase world retainedTop entered owns entry phase := by
  rw [openCommitted, (MainlineReachedLength.phase_reads_live_arity _ _ _).mpr selected]

/-- From the successful live phase entry itself, recover the original
checkpoint, the unification to be run, and the private compound's original
spine edge. Layout and instruction shape are not supplied by the caller. -/
theorem opened_partial_keeps_the_spine_and_unifies_the_original_output
    (world : World Sigma) (retainedTop : Nat) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) (entry : Callable) {session : Session Sigma}
    (selected : Selects entry entered.actuals.length .undersaturated)
    (opened : openCommitted world retainedTop entered owns entry = .ok session) :
    ∃ closure,
      session.state.control.current = [.unify entered.destination closure] ∧
      session.state.memory.heap[closure]? =
        some (.app partialSymbol #[entered.memory.heap.size, entered.spine]) ∧
      Extends entered.memory session.state.memory ∧
      session.state.queryCheckpoint = entered.memory.checkpoint ∧
      session.state.persistentHeapFloor = retainedTop := by
  rw [committed_entry_executes_the_selected_source_phase world retainedTop entered owns entry selected] at opened
  unfold openPhase openPartial at opened
  cases checked : MainlineGraphResolution.openOnSpine partialMaterializer world retainedTop entered owns with
  | error _ => simp [checked, Except.mapError] at opened
  | ok accepted =>
      simp only [checked, Except.mapError, Except.ok.injEq] at opened
      subst session
      obtain ⟨_, prepared⟩ := MainlineGraphResolution.opening_prepares_on_the_original_spine
        partialMaterializer world retainedTop entered owns checked
      obtain ⟨layout, built, initial⟩ := ReachedQuery.prepared_entry_shape
        SourceRuntime.services world retainedTop partialMaterializer entered prepared
      cases shape : preparePartial world.memory entered with
      | error _ => simp [partialMaterializer, shape, bind, Except.bind] at built
      | ok pair =>
          obtain ⟨closure, ready⟩ := pair
          rw [partial_selects_original_output_unification world.memory world.nextScope entered shape] at built
          cases built
          have points := (partial_holds_original_spine world.memory entered shape).1
          have keeps := (prepared_partial_layout world.memory entered shape).2.2
          rw [initial]
          exact ⟨closure, rfl, by simpa only [owns] using points,
            by simpa only [owns] using keeps, congrArg (·.checkpoint) owns, rfl⟩

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntry

end
