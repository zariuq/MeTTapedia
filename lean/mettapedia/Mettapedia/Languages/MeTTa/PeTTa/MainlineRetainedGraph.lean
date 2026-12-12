module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearch
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntry

public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearch
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearch
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntry
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntry
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# PeTTa graph and source choices on the reached heap

An alternative supplies a saved logical snapshot, not a replacement
world. Restore the current heap using its actual retained floor, then
apply the ordinary graph transition. Source calls use the resulting
heap; their success, retry, exhaustion and faults return the reached
database, globals, and floor to the same graph scheduler.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeTerm (Addr Memory MemoryError)
open Mettapedia.Logic.LP.RuntimeQuery (QueryError)
open Mettapedia.Logic.LP.RuntimeRetainedCheckpoint (Extends rewindSaved)
open Mettapedia.Logic.LP.RuntimeListCompletion (FreeSpine)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.ReachedQuery (Cursor ReachedWorld)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open MainlineGraphReduce (Task Frontier Move Receipt Invocation Encoding moveWithMemory unifierMemory)
open MainlineGraphData (Publication)
open MainlineReachedDispatch (Registry)

abbrev HeapMemory := Memory Sigma.scoped
abbrev World := ReachedWorld Sigma
abbrev Session := MainlineClauseExecution.Session World
abbrev Fault := ReachedQuery.Fault Sigma
abbrev Stop := MainlineReachedLength.Stop World Fault
abbrev ReadRegistry := Addr → RuntimeControl.World Sigma → Registry

def atMemory (current : World) (memory : HeapMemory) : World :=
  {current with world := {current.world with memory := memory}}

def reattachUnifier (memory : HeapMemory) : RuntimeUnification.Machine Sigma.scoped →
    RuntimeUnification.Machine Sigma.scoped
  | .running active => .running {active with memory}
  | .terminal (.success _) => .terminal (.success memory)
  | .terminal (.failure _) => .terminal (.failure memory)
  | .terminal (.runtimeError error _) => .terminal (.runtimeError error memory)

def rebase (current : World) : Task Sigma → Except MemoryError (Task Sigma × HeapMemory)
  | .reduce request => do
      let saved ← rewindSaved current.world.memory request.memory current.retainedTop
      pure (.reduce {request with memory := saved.val}, saved.val)
  | .appendChoice choice length => do
      let saved ← rewindSaved current.world.memory choice.left.memory current.retainedTop
      let left := FreeSpine.inRetained (entry := choice.left) saved.property
      pure (.appendChoice {choice with left} length, saved.val)
  | .lengthChoice choice destination length => do
      let saved ← rewindSaved current.world.memory choice.arguments.memory current.retainedTop
      let arguments := FreeSpine.inRetained (entry := choice.arguments) saved.property
      pure (.lengthChoice {choice with arguments} destination length, saved.val)
  | .unifyData destination active => do
      let saved ← rewindSaved current.world.memory (unifierMemory active) current.retainedTop
      pure (.unifyData destination (reattachUnifier saved.val active), saved.val)
  | .cyclicAppend root => .ok (.cyclicAppend root, current.world.memory)

def freshNames (scope : Nat) : MainlineReachedLength.Names Sigma :=
  fun _ column => .at scope ⟨"_", column⟩

def reachedMemory (unchanged : HeapMemory) (receipt : Move Sigma Fault × Option HeapMemory) : HeapMemory :=
  match receipt.1 with
  | .invoke entered _ => entered.memory
  | _ => receipt.2.getD unchanged

def scopeAt (current : Session) (frontier : Frontier Sigma) : Nat :=
  max frontier.nextScope (max current.nextName current.world.world.nextScope)

def recordMove (entry : World) (scope : Nat) (receipt : Receipt Sigma Fault) : Move Sigma Fault × Session :=
  let reached := atMemory entry (reachedMemory entry.world.memory receipt)
  (receipt.1, ⟨{reached with world := {reached.world with nextScope := scope + 1}}, scope + 1⟩)

def step (encoding : Encoding Sigma) (registry : ReadRegistry) : MainlineGraphSearch.Scan Sigma World Fault :=
  fun current frontier =>
  match frontier.tasks with
  | [] => (.finished, current)
  | task :: rest =>
    match rebase current.world task with
    | .error problem => (.failed (.allocation problem), current)
    | .ok (ready, memory) =>
        let scope := scopeAt current frontier
        let entry := atMemory current.world memory
        let receipt := moveWithMemory (Fault := Fault) encoding (fun root => registry root entry.world)
          freshNames ⟨ready :: rest, scope⟩
        recordMove entry scope receipt

theorem invocation_owns_the_reached_heap (encoding : Encoding Sigma) (registry : ReadRegistry)
    (current reached : Session) (frontier next : Frontier Sigma) (entered : Invocation Sigma)
    (selected : step encoding registry current frontier = (.invoke entered next, reached)) :
    reached.world.world.memory = entered.memory := by
  unfold step at selected
  split at selected
  · cases selected
  · split at selected
    · cases selected
    · rename_i task rest _ _ ready restored _
      let receipt := moveWithMemory (Fault := Fault) encoding
        (fun root => registry root (atMemory current.world restored).world) freshNames
        ⟨ready :: rest, max frontier.nextScope (max current.nextName current.world.world.nextScope)⟩
      have choice : receipt.1 = .invoke entered next := congrArg Prod.fst selected
      have heap := congrArg (fun result : Move Sigma Fault × Session => result.2.world.world.memory) selected
      change reachedMemory restored receipt = reached.world.world.memory at heap
      simpa only [reachedMemory, choice] using heap.symm

theorem graph_step_leaves_the_persistent_metadata (encoding : Encoding Sigma) (registry : ReadRegistry)
    (current : Session) (frontier : Frontier Sigma) :
    let next := (step encoding registry current frontier).2.world
    next.retainedTop = current.world.retainedTop ∧
      next.world.database = current.world.world.database ∧ next.world.globals = current.world.world.globals := by
  unfold step
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

def onCursor (caller : Session) (cursor : Cursor Sigma) : Session :=
  let reached := cursor.view
  ⟨reached, max caller.nextName reached.world.nextScope⟩

/-- A yielded source continuation keeps its control and choice stack.
Undo only the consumer's logical changes since the yield, retaining the
new database, globals, and any newly protected cells. -/
def resumeSource (caller : Session) : Cursor Sigma → Except QueryError (Cursor Sigma)
  | .closed _ => .error .unsupportedInstruction
  | .active saved => do
    if saved.state.persistentHeapFloor ≤ caller.world.retainedTop then
      let restored ← (rewindSaved caller.world.world.memory saved.state.memory caller.world.retainedTop).mapError
        QueryError.memory
      pure (.active {
        saved with
        database := caller.world.world.database
        globals := caller.world.world.globals
        state := {
          saved.state with
          memory := restored.val
          nextScope := max saved.state.nextScope (max caller.nextName caller.world.world.nextScope)
          persistentHeapFloor := caller.world.retainedTop
        }
      })
    else .error (.memory (.invalidHeapMark saved.state.persistentHeapFloor caller.world.retainedTop))

theorem successful_resume_keeps_control_and_takes_the_live_world
    (caller : Session) (saved reached : RuntimeControl.Session Sigma)
    (resumed : resumeSource caller (.active saved) = .ok (.active reached)) :
    reached.state.control = saved.state.control ∧ reached.state.choices = saved.state.choices ∧
    reached.state.queryCheckpoint = saved.state.queryCheckpoint ∧ reached.state.phase = saved.state.phase ∧
    reached.transactionSnapshots = saved.transactionSnapshots ∧
    reached.database = caller.world.world.database ∧ reached.globals = caller.world.world.globals ∧
    reached.state.persistentHeapFloor = caller.world.retainedTop ∧
    caller.world.world.memory.restorePreserving caller.world.retainedTop saved.state.memory.checkpoint =
      .ok reached.state.memory ∧ Extends saved.state.memory reached.state.memory := by
  simp only [resumeSource] at resumed
  by_cases floor : saved.state.persistentHeapFloor ≤ caller.world.retainedTop
  · simp only [ite_eq_left floor] at resumed
    cases restored : rewindSaved caller.world.world.memory saved.state.memory caller.world.retainedTop with
    | error _ => simp [restored, Except.mapError, Bind.bind, Except.bind] at resumed
    | ok recovered =>
        have projection :
            (rewindSaved caller.world.world.memory saved.state.memory caller.world.retainedTop).map Subtype.val =
              .ok recovered.val := by rw [restored]; rfl
        obtain ⟨rewound, agrees⟩ := (RuntimeRetainedCheckpoint.rewindSaved_characterization (σ := Sigma.scoped)
          caller.world.world.memory saved.state.memory caller.world.retainedTop recovered.val).mp projection
        simp only [restored, Except.mapError, Bind.bind, Except.bind] at resumed
        cases resumed
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rewound, agrees⟩
  · simp [floor] at resumed

def mapIssue : MainlineReachedLength.Issue QueryError → MainlineReachedLength.Issue Fault
  | .source problem => .source (.runtime problem)
  | .listType root => .listType root
  | .spine problem => .spine problem
  | .allocation problem => .allocation problem
  | .graphCheckLimit root => .graphCheckLimit root

def mapEntryStop (floor : Nat) : MainlineGraphSourceEntry.Boundary → Stop
  | .source issue => .source (mapIssue issue)
  | .overapplication head allowed actual => .overapplication head allowed actual
  | .unfoldingLimit world expression => .unfoldingLimit ⟨world, floor⟩ expression
  | .openDeclaration world expression => .openDeclaration ⟨world, floor⟩ expression
  | .constraintDelay world reason => .constraintDelay ⟨world, floor⟩ reason

variable {Pause Result : Type}

abbrev SourceProducer (Value Pause Result : Type) :=
  Mettapedia.Machines.OrderedProtocol.Offers.Producer Value (Cursor Sigma) Fault Pause Result

/-- Run a source producer with its own logical continuation. The graph
caller can perform effects after a yield; resuming reattaches its live
world without replaying the opened source query. -/
def relaySource {Value : Type} (opened : RuntimeControl.Session Sigma)
    (source : SourceProducer Value Pause Result) : MainlineGraphSearch.Producer Value World Fault Pause Result :=
  fun success pending saved fault pause initial =>
    source
      (fun value retry reached =>
        success value (fun caller =>
          match resumeSource caller reached with
          | .ok resumed => retry resumed
          | .error problem => fault (.source (.source (.runtime problem))) caller)
          (onCursor initial reached))
      (fun reached => pending (onCursor initial reached))
      (fun reached => saved (onCursor initial reached))
      (fun problem reached => fault (.source (.source problem)) (onCursor initial reached))
      (fun reason reached => pause reason (onCursor initial reached)) (.active opened)

/-- Run the already committed source phase without wrapping selection in
another exception handler. The source engine owns all callee microsteps;
the graph recurrence owns only graph transitions. -/
def enterOpened (emit : String → Result → Result)
    (sourceWindow : ReachedQuery.Flow Sigma Pause Result) (sourceFuel : Nat) (entered : Invocation Sigma)
    (opening : (world : World) → world.world.memory = entered.memory →
      Except MainlineGraphSourceEntry.Boundary (RuntimeControl.Session Sigma)) :
    MainlineGraphSearch.Producer (Publication Sigma) World Fault Pause Result :=
  fun success pending saved fault pause initial =>
    if owns : initial.world.world.memory = entered.memory then
      match opening initial.world owns with
      | .error reason => fault (mapEntryStop initial.world.retainedTop reason) initial
      | .ok opened =>
          relaySource opened (MainlineGraphSource.offerDirect emit sourceWindow sourceFuel entered)
            success pending saved fault pause initial
    else fault (.source (.allocation .illFormedHeap)) initial

def enterSource (registry : ReadRegistry) (emit : String → Result → Result)
    (sourceWindow : ReachedQuery.Flow Sigma Pause Result) (sourceFuel : Nat) (entered : Invocation Sigma) :
    MainlineGraphSearch.Producer (Publication Sigma) World Fault Pause Result :=
  enterOpened emit sourceWindow sourceFuel entered fun current owns =>
    let live := registry entered.destination current.world entered.head
    MainlineGraphSourceEntry.openCommitted current.world current.retainedTop entered owns live

def drive (encoding : Encoding Sigma) (registry : ReadRegistry) (emit : String → Result → Result)
    (sourceWindow : ReachedQuery.Flow Sigma Pause Result) (sourceFuel : Nat)
    (graphWindow : MainlineGraphSearch.Window Sigma World (Publication Sigma) Fault Pause Result) :
    Nat → Frontier Sigma → MainlineGraphSearch.Flow Sigma World (Publication Sigma) Fault Pause Result :=
  MainlineGraphSearch.driveOn (step encoding registry) (enterSource registry emit sourceWindow sourceFuel) graphWindow

theorem drive_admin_budget_add (encoding : Encoding Sigma) (registry : ReadRegistry) (emit : String → Result → Result)
    (sourceWindow : ReachedQuery.Flow Sigma Pause Result) (sourceFuel : Nat)
    (graphWindow : MainlineGraphSearch.Window Sigma World (Publication Sigma) Fault Pause Result)
    (first more : Nat) (frontier : Frontier Sigma) :
    drive encoding registry emit sourceWindow sourceFuel graphWindow (first + more) frontier =
      drive encoding registry emit sourceWindow sourceFuel
        (drive encoding registry emit sourceWindow sourceFuel graphWindow more) first frontier :=
  MainlineGraphSearch.driveOn_window_add (step encoding registry) (enterSource registry emit sourceWindow sourceFuel)
    graphWindow first more frontier

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph

end
