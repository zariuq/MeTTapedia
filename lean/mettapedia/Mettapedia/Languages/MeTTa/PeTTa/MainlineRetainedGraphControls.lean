module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolutionControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolutionControls
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntryControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntryControls

/-! Live source calls, graph retries and consumer effects on one reached heap. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraphControls

open Mettapedia.Logic.LP.RuntimeRetainedCheckpoint (rewindSaved)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.Prolog.SourceSignature (atom var predicate call)
open MainlineGraphData (Application Publication)
open MainlineGraphReduceControls (callable encoding memory variableCell)
open MainlineGraphSourceControls (Value view sourceWorld request dbProgram)
open MainlineGraphResolutionControls (defaultHook raisedByHook)
open MainlineRetainedGraph (World Session Fault Stop ReadRegistry atMemory)

inductive Pause where
  | graph | source

inductive Ending where
  | completed | stopped | graphBudget | sourceBudget | memoryFault | sourceFault | raised
  | overapplication (allowed : List Nat) («given» : Nat)
  deriving DecidableEq

def ending : Stop → Ending
  | .overapplication _ allowed «given» => .overapplication allowed «given»
  | .source (.source (.raised _)) => .raised
  | .source (.allocation _) => .memoryFault
  | _ => .sourceFault

structure Seen where
  publication : Publication Sigma
  retainedTop : Nat
  fromSource : Bool

structure Outcome where
  answers : List Seen
  output : List String
  ending : Ending
  reached : Session

def Outcome.values (outcome : Outcome) : List Value :=
  outcome.answers.map fun answer => view answer.publication.memory.heap answer.publication.root

abbrev Observation := Nat → Outcome
abbrev Consumer := Publication Sigma → Session → Session

def preserve : Consumer := fun _ reached => reached

def finish (code : Ending) (reached : Session) : Outcome := ⟨[], [], code, reached⟩

def emit (text : String) (later : Observation) : Observation := fun remaining =>
  let rest := later remaining
  {rest with output := text :: rest.output}

def sourceWindow : ReachedQuery.Flow Sigma Pause Observation :=
  fun _ _ _ _ pause cursor => pause .source cursor

def graphWindow : MainlineGraphSearch.Window Sigma World (Publication Sigma) Fault Pause Observation :=
  fun _ _ _ _ _ pause session => pause .graph session

def observe (graph : MainlineGraphSearch.Flow Sigma World (Publication Sigma) Fault Pause Observation)
    (start : World) (demand : Nat) (consumer : Consumer := preserve) : Outcome :=
  graph
    (fun found retry reached remaining =>
      let value := found.elim id id
      let source := match found with | .inl _ => false | .inr _ => true
      let tail := if remaining ≤ 1 then finish .stopped reached
        else retry (consumer value reached) (remaining - 1)
      {tail with answers := ⟨value, reached.world.retainedTop, source⟩ :: tail.answers})
    (fun reached _ => finish .completed reached)
    (fun reached _ => finish .completed reached)
    (fun fault reached _ => finish (ending fault) reached)
    (fun reason reached _ => finish (match reason with | .graph => .graphBudget | .source => .sourceBudget) reached)
    ⟨start, start.world.nextScope⟩ demand

def run (registry : ReadRegistry) (start : World) (application : Application Sigma)
    (demand : Nat) (consumer : Consumer := preserve) : Outcome :=
  let graph := MainlineRetainedGraph.drive encoding registry emit sourceWindow 220 graphWindow
    48 ⟨[.reduce application], start.world.nextScope⟩
  observe graph start demand consumer

def initiallyOpen : Application Sigma :=
  ⟨memory #[.const (.atom "f"), variableCell "Output" 0, variableCell "Tail" 1], 0, 2, 1⟩

def writeFirst : SourceSignature.Clause :=
  let output := var "Output" 0
  ⟨predicate "f" [output],
    .conj (call "nb_setval" [atom "saved", atom "kept"]) (.unify output (atom "first")), .ordinary, none⟩

def readSecond : SourceSignature.Clause :=
  let output := var "Output" 1
  ⟨predicate "f" [var "Argument" 0, output], call "nb_getval" [atom "saved", output], .ordinary, none⟩

def changedArity : ReadRegistry := fun _ world name =>
  if name = "f" then
    if (world.globals.lookup (.atom "saved")).isSome then callable false [1] else callable true [0]
  else callable false []

def afterGlobalWrite : Outcome :=
  run changedArity ⟨sourceWorld [defaultHook, writeFirst, readSecond] initiallyOpen.memory, 3⟩ initiallyOpen 2

def aGraphRetryUsesTheGlobalAndTheNewArity : Bool :=
  let result := afterGlobalWrite
  decide (result.values = [.symbol "first", .symbol "kept"] ∧ result.ending = .stopped ∧
    3 < result.reached.world.retainedTop)
#guard aGraphRetryUsesTheGlobalAndTheNewArity

def aRewindKeepsTheActualFloorNotTheWholeChildHeap : Bool := Id.run do
  let result := afterGlobalWrite
  let reached := result.reached.world
  let .ok retained := rewindSaved reached.world.memory initiallyOpen.memory reached.retainedTop | return false
  let some root := reached.world.globals.lookup (.atom "saved") | return false
  return decide (retained.val.heap.size = reached.retainedTop ∧
    retained.val.heap.size < reached.world.memory.heap.size ∧
    view retained.val.heap root = .symbol "kept" ∧
    result.answers.map Seen.retainedTop = [reached.retainedTop, reached.retainedTop])
#guard aRewindKeepsTheActualFloorNotTheWholeChildHeap

def initiallyCaptured : Application Sigma :=
  ⟨memory #[.const (.atom "f"), variableCell "Output" 0, variableCell "Bound" 1,
    .const .nil, .app encoding.privatePartial #[0, 2]], 4, 3, 1⟩

/-- Unlike a length retry, a new append alternative re-enters reduction.
The same global write now makes the next branch return raw data. -/
def anAppendRetryReentersRegistrationInTheReachedWorld : Bool :=
  let result := run changedArity ⟨sourceWorld [defaultHook, writeFirst, readSecond] initiallyCaptured.memory, 5⟩
    initiallyCaptured 2
  match result.answers with
  | [first, later] =>
    match Mettapedia.Logic.LP.RuntimeQuery.decodeAddressList encoding.list later.publication.memory.heap later.publication.root with
    | .ok [head, _] =>
        decide (first.fromSource = true ∧ later.fromSource = false ∧
          view first.publication.memory.heap first.publication.root = .symbol "first" ∧
          view later.publication.memory.heap head = .symbol "f" ∧
          result.reached.world.world.globals.lookup (.atom "saved") ≠ none ∧
          result.ending = .stopped)
    | _ => false
  | _ => false
#guard anAppendRetryReentersRegistrationInTheReachedWorld

def fixedArity : ReadRegistry := fun _ _ name => callable (name == "p") [1]

def markerClause : SourceSignature.Clause :=
  ⟨predicate "marker" [], .succeed, .ordinary, none⟩

/-- The consumer both edits the live database and temporarily binds the
old input cell. The entered source continuation keeps its frozen clauses,
but a new call inside the second clause consults the reached database. -/
def editAfterFirst : Consumer := fun answer reached => Id.run do
  if view answer.memory.heap answer.root ≠ .symbol "first" then return reached
  let current := reached.world
  let inserted := (current.world.database.assertz markerClause).2
  let some (_, changed) := inserted.eraseRef 2 | return reached
  let .ok (root, withScratch) := current.world.memory.allocate (.const (.atom "consumer")) | return reached
  let operand : Option (Mettapedia.Logic.LP.RuntimeTerm.Cell Sigma.scoped) := withScratch.heap[1]?
  let some (.var identity none) := operand | return reached
  let .ok bound := withScratch.write 1 (.var identity (some root)) | return reached
  return {reached with world := {current with world := {current.world with memory := bound, database := changed}}}

def consumerEditDoesNotReopenThePredicate : Bool :=
  let entered := request false
  let world := sourceWorld (defaultHook :: dbProgram) entered.memory
  let result := run fixedArity ⟨world, entered.memory.heap.size⟩ entered 10 editAfterFirst
  let visible := result.reached.world.world.database.visibleClauses.map (fun stored => stored.2.head.symbol.name)
  decide (result.values = [.symbol "first", .symbol "second"] ∧ result.ending = .completed ∧
    result.reached.world.world.memory = entered.memory ∧ visible = ["metta_memoized_dispatch_call", "p", "marker"])
#guard consumerEditDoesNotReopenThePredicate

def preInvocationRaiseIsNotRecaughtByTheGraph : Bool :=
  let entered := request false
  let world := sourceWorld [defaultHook, raisedByHook] entered.memory
  let result := run fixedArity ⟨world, entered.memory.heap.size⟩ entered 10
  decide (result.values = [] ∧ result.output = ["selecting"] ∧ result.ending = .raised)
#guard preInvocationRaiseIsNotRecaughtByTheGraph

def anInconsistentSameSizeSnapshotIsNotAnEmptyChoice : Bool :=
  let saved := request false
  let changed := initiallyOpen.memory.heap[0]?
  match changed with
  | none => false
  | some cell =>
      let wrong := {saved.memory with heap := saved.memory.heap.set! 0 cell}
      let result := run fixedArity ⟨sourceWorld [] wrong, wrong.heap.size⟩ saved 10
      decide (result.values = [] ∧ result.ending = .memoryFault ∧
        result.reached.world.world.memory = wrong)
#guard anInconsistentSameSizeSnapshotIsNotAnEmptyChoice

def completedChildReturnsItsFloorNotItsHeapSize : Bool :=
  let entered := MainlineGraphSourceEntryControls.capturedCall
  let application : Application Sigma := ⟨entered.memory, 0, entered.spine, entered.destination⟩
  let result := run (fun _ _ name => callable (name == "p") [2])
    ⟨sourceWorld [] entered.memory, 4⟩ application 2
  decide (result.ending = .completed ∧ result.answers.map Seen.retainedTop = [4] ∧
    result.reached.world.retainedTop = 4 ∧ result.reached.world.world.memory = entered.memory ∧
    4 < result.reached.world.world.memory.heap.size)
#guard completedChildReturnsItsFloorNotItsHeapSize

end Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraphControls
