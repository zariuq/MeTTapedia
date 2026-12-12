module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntry
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolutionControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphResolutionControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntry

/-! Source partial construction, expansion, and scoped rollback. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntryControls

open Mettapedia.Logic.LP.RuntimeTerm (Memory)
open Mettapedia.Logic.LP.RuntimeQuery (decodeAddressList)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.RuntimeControl (Session World)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma collectionEncoding)
open MainlineGraphReduce (Invocation Frontier move readHead)
open MainlineGraphData (Publication)
open MainlineGraphReduceControls (callable cons encoding memory variableCell)
open MainlineGraphSourceControls (Outcome Stop collect passive sourceWorld endsOn)
open MainlineGraphResolutionControls (defaultHook reachedP)
open MainlineGraphSourceEntry (openCommitted)

def first (entered : Invocation Sigma) (session : Session Sigma) : Option (Publication Sigma × Session Sigma) :=
  match SourceRuntime.pullSession 80 session with
  | .answer answer next => some (MainlineGraphSource.publish entered answer, next)
  | _ => none

def returnedSpine (entered : Invocation Sigma) (answer : Publication Sigma) : Bool :=
  match readHead encoding answer.memory.heap answer.root with
  | .ok (.captured base bound) =>
    bound == entered.spine &&
      (match readHead encoding answer.memory.heap base with
       | .ok (.symbol name) => name == entered.head
       | _ => false) &&
      (match decodeAddressList collectionEncoding answer.memory.heap bound with
       | .ok arguments => arguments == entered.actuals
       | .error _ => false)
  | _ => false

def unknownAritySharesTheSpine : Bool := Id.run do
  let entered := reachedP false
  let world := sourceWorld [] entered.memory
  let .ok session := openCommitted world 0 entered rfl (callable true []) | return false
  let some (value, _) := first entered session | return false
  return returnedSpine entered value
#guard unknownAritySharesTheSpine

/-- Here the output is one of the elements of its own captured list.
The source unifier can bind it to the partial. The raw-data acyclicity
check does not belong to this registered, undersaturated route. -/
def aliasedPartialIsRational : Bool := Id.run do
  let entered := reachedP true
  let world := sourceWorld [] entered.memory
  let .ok session := openCommitted world 0 entered rfl (callable true [2]) | return false
  let some (value, _) := first entered session | return false
  let cyclic := match Mettapedia.Logic.LP.RuntimeTermAcyclic.check value.memory.heap value.root with
    | .cycle _ => true
    | _ => false
  return value.root == entered.destination && returnedSpine entered value && cyclic
#guard aliasedPartialIsRational

def incompatibleOutputIsNotPublished : Bool := Id.run do
  let accepted := reachedP false
  let entered := {accepted with destination := accepted.spine}
  let world := sourceWorld [] entered.memory
  let .ok session := openCommitted world 0 entered rfl (callable true [2]) | return false
  let outcome := collect 80 entered session passive false false
  return outcome.observed.answers.isEmpty && outcome.observed.terminalFault.isNone && endsOn outcome entered.memory
#guard incompatibleOutputIsNotPublished

def noNewCellCanMakeAnOldOutputValid : Bool := Id.run do
  let original := reachedP false
  let entered := {original with destination := original.memory.heap.size}
  let world := sourceWorld [] entered.memory
  let refused := fun arities =>
    match openCommitted world 0 entered rfl (callable true arities) with
    | .error (.source (.source (.memory .illFormedHeap))) => true
    | _ => false
  return refused [1] && refused [2]
#guard noNewCellCanMakeAnOldOutputValid

def completedPredicate : SourceSignature.Clause :=
  let a := SourceSignature.atom
  ⟨SourceSignature.predicate "p" [a "kept", a "next", a "complete"], .succeed, .ordinary, none⟩

def capturedCall : Invocation Sigma :=
  ⟨2, "p", memory #[.const (.atom "p"), .const (.atom "kept"), variableCell "Partial" 0,
    .const .nil, cons 1 3, .const (.atom "next"), cons 5 3, variableCell "Result" 1], [1], 4⟩

def graphMove (next : Frontier Sigma) :=
  move (Fault := Empty) encoding (fun _ name => callable (name == "p") [2])
    (fun scope _ slot => .at scope ⟨"_", slot⟩) next

/-- Form a partial, enter its raw head through the actual graph expansion,
then run the saturated source call. The two operand addresses must still
be exactly the original captured and supplied addresses. -/
def partialResumesTheSameSourceCall : Bool := Id.run do
  let world := sourceWorld [defaultHook, completedPredicate] capturedCall.memory
  let .ok session := openCommitted world 4 capturedCall rfl (callable true [2]) | return false
  let some (value, owner) := first capturedCall session | return false
  if !returnedSpine capturedCall value then return false
  let .advance joined := graphMove ⟨[.reduce ⟨value.memory, value.root, 6, 7⟩], owner.state.nextScope⟩
    | return false
  let .invoke reached _ := graphMove joined | return false
  let current := owner.worldWithMemory reached.memory
  let .ok next := openCommitted current 4 reached rfl (callable false [2]) | return false
  let observed := (collect 160 reached next passive false false).observed
  return decide (reached.actuals = [1, 5] ∧ observed.answers = [.symbol "complete"] ∧
    observed.terminalFault.isNone = true)
#guard partialResumesTheSameSourceCall

def parent : Memory Sigma.scoped :=
  ⟨capturedCall.memory.heap.extract 0 4, capturedCall.memory.trail⟩

def rewindFromAnswer (retainedTop : Nat) : Option (Memory Sigma.scoped × Nat) := do
  let world := sourceWorld [] capturedCall.memory
  let .ok opened := openCommitted world retainedTop capturedCall rfl (callable true [2]) | none
  let (_, reached) ← first capturedCall opened
  let .ok restored := reached.state.memory.restorePreserving reached.state.persistentHeapFloor parent.checkpoint
    | none
  return (restored, opened.state.queryCheckpoint.heapSize)

def nestedRewindDoesNotPinLocalSpines : Bool :=
  match rewindFromAnswer 4, rewindFromAnswer capturedCall.memory.heap.size with
  | some (small, childMark), some (pinned, _) =>
      decide (small = parent ∧ childMark = capturedCall.memory.heap.size ∧
        pinned.heap.size = capturedCall.memory.heap.size ∧ parent.heap.size < pinned.heap.size)
  | _, _ => false
#guard nestedRewindDoesNotPinLocalSpines

def aGlobalRootCannotBeOutsideTheBorrowedFloor : Bool :=
  let world : World Sigma :=
    {sourceWorld [] capturedCall.memory with globals := [(.atom "outside", 5)]}
  match openCommitted world 4 capturedCall rfl (callable true [2]) with
  | .error (.source (.source (.memory .illFormedHeap))) => true
  | _ => false
#guard aGlobalRootCannotBeOutsideTheBorrowedFloor

def overapplicationIsOutsideTheSourceInvocation : Bool :=
  let entered := reachedP false
  let world := sourceWorld [] entered.memory
  match openCommitted world 0 entered rfl (callable true [0]) with
  | .error (.overapplication _ allowed «given») => allowed == [0] && «given» == 1
  | _ => false
#guard overapplicationIsOutsideTheSourceInvocation

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceEntryControls
