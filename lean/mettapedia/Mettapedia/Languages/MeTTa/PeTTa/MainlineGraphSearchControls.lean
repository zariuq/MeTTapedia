module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearch
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduceControls

public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearch
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearch
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduceControls
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduceControls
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

/-! Controls for an effectful consumer between successive predicate answers. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearchControls

open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeListCompletion (FreeSpine)
open Mettapedia.Logic.LP.RuntimeListSpine (inspect)
open Mettapedia.Machines.OrderedProtocol.Offers
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma collectionEncoding)
open MainlineClauseExecution (Session)
open MainlineGraphData (Application Publication)
open MainlineGraphReduce (Frontier Invocation)
open MainlineGraphReduceControls (encoding callable memory variableCell cons openWithdrawal invalidCaptured sharesBase)
open MainlineGraphSearch (Flow Services drive pauseAt)
open MainlineReachedLength (Stop)

inductive Fault where
  | raised

inductive Wait where
  | callee
  | frontier (saved : Frontier Sigma)

inductive Reply where
  | called (inputs : Nat)
  | afterConsumer
  | staleWorld
  | partialAnswer (inputs : Nat)
  | errorAsData
  | rationalOperand
  | pruned
  deriving DecidableEq

inductive View where
  | returned (value : Reply)
  | data (head : String) (inputs : Nat)
  | other
  deriving DecidableEq

abbrev Reports := Trace View (Stop Bool Fault ⊕ (Wait × Session Bool)) String
abbrev Body := MainlineGraphSearch.Producer Reply Bool Fault Wait Reports
abbrev Graph := Flow Sigma Bool Reply Fault Wait Reports

def note (event : String) (body : Body) : Body := fun success pending saved fault pause session =>
  .effect event (body success pending saved fault pause session)

def afterConsumer (world : Bool) : Body :=
  if world then yieldOne .staleWorld else note "saw-withdrawal" (yieldOne .afterConsumer)

def withdraw : Body :=
  alternative (note "enter" (yieldOne (.called 0))) (readWorld fun reached => afterConsumer reached.world)

/-- This substitution is correct for a passive observer but not for an
effectful consumer: it fixes the body's later read before the first yield. -/
def snapshotWithdraw : Body := readWorld fun entered =>
  alternative (note "enter" (yieldOne (.called 0))) (afterConsumer entered.world)

def raising : Body := alternative (yieldOne .errorAsData) (alternative
  (fun _ _ _ fault _ session => .effect "withdraw-and-raise"
    (fault (.source (.source .raised)) {session with world := false}))
  (yieldOne .pruned))

def awaiting : Body := alternative (yieldOne (.called 0))
  (fun _ _ _ _ pause session => pause .callee session)

def predicate (entered : Invocation Sigma) : Body :=
  match entered.head with
  | "withdraw" => withdraw
  | "throws" => raising
  | "awaits" => awaiting
  | _ => yieldOne (.called entered.actuals.length)

def services : Services Sigma Bool Reply Fault Wait Reports where
  registry := fun _ world name =>
    match name with
    | "withdraw" | "throws" => callable world (if world then [0] else [])
    | "awaits" => callable true [0]
    | "one" => callable true [1]
    | _ => callable false []
  freshNames := fun scope _ slot => .at (scope + 1) ⟨"_", slot⟩
  predicate := predicate
  partialResult := fun entered => yieldOne (.partialAnswer entered.actuals.length)
  languageRaise := fun _ => true

def snapshotServices : Services Sigma Bool Reply Fault Wait Reports :=
  {services with predicate := fun entered =>
    if entered.head = "withdraw" then snapshotWithdraw else predicate entered}

def project : Publication Sigma ⊕ Reply → View
  | .inr answer => .returned answer
  | .inl data =>
    match inspect collectionEncoding data.memory.heap data.root with
    | .ok ⟨head :: rest, .nil⟩ =>
      match MainlineGraphReduce.readHead encoding data.memory.heap head with
      | .ok (.symbol name) => .data name rest.length
      | _ => .other
    | _ => .other

/-- Store the answer, optionally write the registry, and only then ask
the offered continuation for another answer. -/
def observe (writeOnFirst stopAfterFirst : Bool) (offer : Graph) : Reports :=
  offer (fun answer pending session =>
    let view := project answer
    .answer view (if stopAfterFirst then .done
      else if writeOnFirst && session.world && decide (view = .returned (.called 0)) then
        .effect "consumer-withdraws" (pending {session with world := false})
      else pending session))
    (fun _ => .done) (fun _ => .done) (fun reason _ => .fault (.inl reason))
    (fun waiting reached => .fault (.inr (waiting, reached))) ⟨true, 0⟩

def entry (application : Application Sigma) : Frontier Sigma := ⟨[.reduce application], 0⟩
def openOperands (head : String) : Application Sigma :=
  ⟨memory #[.const (.atom head), variableCell "Tail" 0, variableCell "Output" 1], 0, 1, 2⟩

def atLimit := pauseAt (σ := Sigma) (World := Bool) (Answer := Reply)
  (Fault := Fault) (Result := Reports) Wait.frontier

def runAt (fuel : Nat) (application : Application Sigma) (writes : Bool := false) : Reports :=
  observe writes false (drive encoding services atLimit fuel (entry application))

def isLengthWindow (reports : Reports) (name : String) (next : Nat) : Bool :=
  match reports.terminalFault with
  | some (.inr (.frontier frontier, session)) =>
    match frontier.tasks with
    | .lengthChoice choice _ index :: _ => !session.world && (choice.head == name) && (index == next)
    | _ => false
  | _ => false

theorem length_keeps_the_committed_head_after_the_consumer_withdraws_it :
    let word := runAt 4 (openOperands "withdraw") true
    word.answers = [.returned (.called 0), .returned .afterConsumer,
      .returned (.partialAnswer 1), .returned (.partialAnswer 2)] ∧
      word.effects = ["enter", "consumer-withdraws", "saw-withdrawal"] ∧
      isLengthWindow word "withdraw" 3 = true := by
  decide +kernel

theorem append_rechecks_registration_for_the_next_recursive_reduce :
    let word := runAt 22 openWithdrawal true
    word.answers.take 4 = [.returned (.called 0), .returned .afterConsumer, .data "withdraw" 1, .data "withdraw" 2] ∧
      word.effects = ["enter", "consumer-withdraws", "saw-withdrawal"] := by
  decide +kernel

theorem fixing_the_predicates_later_read_loses_the_reached_answer :
    let saved := drive encoding snapshotServices atLimit 4 (entry (openOperands "withdraw"))
    let current := drive encoding services atLimit 4 (entry (openOperands "withdraw"))
    (observe false false saved).answers = (observe false false current).answers ∧
      (observe true false saved).answers =
        [.returned (.called 0), .returned .staleWorld, .returned (.partialAnswer 1), .returned (.partialAnswer 2)] ∧
      (observe true false saved).answers ≠ (observe true false current).answers := by
  decide +kernel

theorem one_answer_does_not_drain_the_predicate_or_graph :
    let word := observe true true (drive encoding services atLimit 4 (entry (openOperands "withdraw")))
    word.answers = [.returned (.called 0)] ∧ word.effects = ["enter"] ∧ word.terminalFault.isNone = true := by
  decide +kernel

theorem caught_raise_keeps_the_answer_and_effect_but_discards_body_alternatives :
    let word := runAt 4 (openOperands "throws")
    word.answers = [.returned .errorAsData, .returned (.partialAnswer 1), .returned (.partialAnswer 2)] ∧
      word.effects = ["withdraw-and-raise"] ∧ isLengthWindow word "throws" 3 = true := by
  decide +kernel

def isInnerPause (word : Reports) : Bool :=
  match word.terminalFault with | some (.inr (.callee, _)) => true | _ => false

theorem a_paused_invocation_cannot_advance_the_graph_choice :
    let word := runAt 6 (openOperands "awaits")
    word.answers = [.returned (.called 0)] ∧ isInnerPause word = true := by
  decide +kernel

def isExcess (word : Reports) : Bool :=
  match word.terminalFault with
  | some (.inl (.overapplication _ allowed actual)) => decide (allowed = [1] ∧ actual = 2)
  | _ => false

theorem dispatch_arity_error_is_not_caught_by_the_preceding_predicate :
    let word := runAt 6 (openOperands "one")
    word.answers = [.returned (.partialAnswer 0), .returned (.called 1)] ∧ isExcess word = true := by
  decide +kernel

theorem split_at_an_active_length_has_the_same_effectful_observation :
    observe true false (drive encoding services (drive encoding services atLimit 2) 2
      (entry (openOperands "withdraw"))) = runAt 4 (openOperands "withdraw") true := by
  rw [← MainlineGraphSearch.drive_window_add encoding services atLimit 2 2 (entry (openOperands "withdraw"))]
  rfl

def isCyclicWindow (word : Reports) : Bool :=
  match word.terminalFault with
  | some (.inr (.frontier frontier, _)) =>
    match frontier.tasks with | .cyclicAppend _ :: _ => true | _ => false
  | _ => false

theorem a_cyclic_append_does_not_let_a_later_graph_choice_run :
    let frontier : Frontier Sigma :=
      ⟨[.reduce (invalidCaptured true), .reduce (openOperands "one")], 0⟩
    let word := observe false false (drive encoding services atLimit 15 frontier)
    word.answers = [] ∧ word.effects = [] ∧ isCyclicWindow word = true := by
  decide +kernel

def capturedBase : FreeSpine Sigma :=
  ⟨sharesBase.memory, [], 0, .at 0 ⟨"Base", 0⟩, rfl⟩

/-- Here the base is the same free cell as the captured prefix.
The recursive call can read the binding, but the sibling must not. -/
theorem an_append_retry_undoes_the_binding_visible_to_its_recursive_call :
    let fields := MainlineReachedLength.fields (services.freshNames 0) 1
    ∃ joined : RuntimeListAppend.Joined Sigma,
      RuntimeListAppend.extendLeft collectionEncoding capturedBase fields sharesBase.arguments = .ok joined ∧
      joined.memory.restore capturedBase.memory.checkpoint = .ok capturedBase.memory ∧
      joined.memory.heap[capturedBase.tail]? ≠ capturedBase.memory.heap[capturedBase.tail]? := by
  dsimp only
  obtain ⟨joined, built⟩ := RuntimeListAppend.each_extension_exists collectionEncoding capturedBase
    (MainlineReachedLength.fields (services.freshNames 0) 1) sharesBase.arguments (by decide +kernel)
    (by simp [capturedBase])
  obtain ⟨_, _, _, _, _, bound⟩ := RuntimeListAppend.extendLeft_exact built
  refine ⟨joined, built, RuntimeListAppend.backtrack_after_extension built (by decide +kernel) (by decide +kernel), ?_⟩
  rw [bound, capturedBase.free]
  simp

def rationalRequest : Application Sigma :=
  ⟨memory #[.const (.atom "one"), .app ⟨"f", 1⟩ #[1], .const .nil, cons 1 2,
    variableCell "Output" 0], 0, 3, 4⟩

def readsRational : Services Sigma Bool Reply Fault Wait Reports :=
  {services with predicate := fun invoked =>
    match invoked.actuals with
    | [argument] =>
      match Mettapedia.Logic.LP.RuntimeTermAcyclic.check invoked.memory.heap argument with
      | .cycle _ => yieldOne .rationalOperand
      | _ => refuse
    | _ => refuse}

theorem a_proper_spine_passes_a_rational_operand_without_reifying_it :
    let word := observe false false (drive encoding readsRational atLimit 5 (entry rationalRequest))
    word.answers = [.returned .rationalOperand] ∧ word.terminalFault.isNone = true := by
  decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSearchControls

end
