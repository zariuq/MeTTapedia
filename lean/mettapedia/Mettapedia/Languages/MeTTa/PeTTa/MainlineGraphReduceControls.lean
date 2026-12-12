module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduce
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduce
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplication
import all Mettapedia.Logic.LP.RuntimeListCompletion
import all Mettapedia.Logic.Prolog.SourceRuntime
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Init.Data.List.Basic
import all Init.Data.List.Erase
import all Init.Data.List.Find
import all Init.Data.Nat.Basic
import all Init.Data.Array.Basic
import all Init.WF
import all Init.SizeOf
public import Mettapedia.Logic.Prolog.SourceRuntime
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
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
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphData
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedLength
import all Mettapedia.Logic.Prolog.ClauseReflection
import all Mettapedia.Logic.Prolog.ReaderNumber
import all Mettapedia.Logic.Prolog.RuntimeClauseDecode
import all Mettapedia.Logic.Prolog.RuntimeControl
import all Mettapedia.Logic.Prolog.SourceSignature
import all Mettapedia.Logic.Prolog.SourceTermOrder
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveApplication
import all Mettapedia.Logic.ConstraintTypes.TraceEnumeration
import all Mettapedia.Logic.LP.RuntimeDatabase
import all Mettapedia.Logic.LP.RuntimeListAppend
import all Mettapedia.Logic.LP.RuntimeMaterializeSoundness
import all Mettapedia.Logic.LP.RuntimeQuery
import all Mettapedia.Logic.LP.RuntimeTermAcyclic
import all Mettapedia.Logic.Prolog.ReaderLexer
import all Mettapedia.Logic.Prolog.ReaderSource
import all Mettapedia.Logic.Prolog.Syntax
@[expose] public section

/-! Executed controls for the composed graph reducer. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduceControls

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeTerm (Addr Heap Memory Cell)
open Mettapedia.Logic.LP.RuntimeListSpine (inspect)
open Mettapedia.Logic.LP.RuntimeTermAcyclic (check)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma collectionEncoding)
open MainlineGraphReduce (Encoding Services Cursor Search Task enter readHead run resume)
open MainlineGraphData (Application)
open MainlineReachedDispatch (Registry Callable)

abbrev World := Bool
abbrev Fault := Empty
abbrev Effect := String

inductive Answer where
  | called (inputs : Nat)
  | partialAnswer (inputs : Nat)
  deriving DecidableEq

def encoding : Encoding Sigma where
  list := collectionEncoding
  privatePartial := ⟨"partial", 2⟩
  partial_arity_two := rfl
  atomName := fun value => match value with | .atom name => some name | _ => none

def callable (registered : Bool) (arities : List Nat) : Callable :=
  ⟨registered, arities, false, fun _ => false, fun _ => false, false⟩

def registry (world : World) : Registry
  | "one" => callable true [1]
  | "withdraw" => callable world (if world then [0] else [])
  | _ => callable false []

def services : Services Sigma World Answer Fault Effect where
  freshNames := fun serial _ field => .at (serial + 1) ⟨"_", field⟩
  call := fun _ => {
    registry := registry
    languageRaise := fun reason => nomatch reason
    predicate := fun world head _ actuals => ⟨.effect "body" (.answer (.called actuals.length) .done),
      if head = "withdraw" then false else world⟩
    partialResult := fun world _ _ actuals => ⟨.answer (.partialAnswer actuals.length) .done, world⟩ }

abbrev Observed := Search Sigma World Answer Fault Effect

inductive Shape where
  | data (name : String) (inputs : Nat) (closed : Bool)
  | listHead (headLength inputs : Nat) (sharedPrefix : Bool)
  | application (answer : Answer)
  | other
  deriving DecidableEq

def shapes (trace : Observed) : List Shape := trace.answers.map fun answer =>
  match answer with
  | .inr actual => .application actual
  | .inl data =>
    match inspect collectionEncoding data.memory.heap data.root with
    | .ok ⟨head :: args, ending⟩ =>
      let closed := match ending with | .nil => true | _ => false
      match readHead encoding data.memory.heap head with
      | .ok (.symbol name) => .data name args.length closed
      | .ok .other =>
        match inspect collectionEncoding data.memory.heap head with
        | .ok ⟨items, .nil⟩ => .listHead items.length args.length (decide (args.take items.length = items))
        | _ => .other
      | _ => .other
    | _ => .other

def runAt (fuel : Nat) (request : Application Sigma) : Observed := run encoding services fuel (enter request true 0)
def memory (cells : Array (Cell Sigma.scoped)) : Memory Sigma.scoped := ⟨cells, #[]⟩
def variableCell (name : String) (identity : Nat) : Cell Sigma.scoped := .var (.at 0 ⟨name, identity⟩) none
def cons (head tail : Addr) : Cell Sigma.scoped := .app collectionEncoding.cons #[head, tail]
def closure (head bound : Addr) : Cell Sigma.scoped := .app encoding.privatePartial #[head, bound]

def sharesBase : Application Sigma := ⟨memory #[variableCell "Base" 0, .const .nil, .const (.atom "x"),
  cons 2 1, closure 0 0, variableCell "Output" 1], 4, 3, 5⟩

theorem append_can_bind_the_base_and_keep_the_same_operand :
    (shapes (runAt 24 sharesBase)).take 2 = [.listHead 0 1 true, .listHead 1 2 true] := by
  decide +kernel

def openWithdrawal : Application Sigma := ⟨memory #[.const (.atom "withdraw"), variableCell "Bound" 0,
  closure 0 1, .const .nil, variableCell "Output" 1], 2, 3, 4⟩

theorem successive_append_alternatives_reenter_the_guard :
    (shapes (runAt 24 openWithdrawal)).take 3 = [.application (.called 0), .data "withdraw" 1 true,
      .data "withdraw" 2 true] ∧ (runAt 24 openWithdrawal).effects = ["body"] := by
  decide +kernel

theorem resuming_an_append_search_does_not_replay_its_first_effect :
    let later := resume encoding services 20 (runAt 4 openWithdrawal)
    shapes later = shapes (runAt 24 openWithdrawal) ∧ later.effects = ["body"] := by
  decide +kernel

def capturedFixed : Application Sigma := ⟨memory #[.const (.atom "one"), .const (.atom "x"), .const .nil,
  cons 1 2, closure 0 3, variableCell "Output" 0], 4, 2, 5⟩

theorem finite_partial_calls_its_base_at_the_joined_arity :
    shapes (runAt 8 capturedFixed) = [.application (.called 1)] ∧ (runAt 8 capturedFixed).terminalFault.isNone = true := by
  decide +kernel

def twoOpenSpines : Application Sigma := ⟨memory #[.const (.atom "one"), variableCell "Bound" 0,
  variableCell "Supplied" 1, closure 0 1, variableCell "Output" 2], 3, 2, 4⟩

def excessAtTwo (trace : Observed) : Bool := match trace.terminalFault with
  | some (.stopped (.overapplication _ allowed count)) => decide (allowed = [1] ∧ count = 2)
  | _ => false

/-- At append length zero the supplied operands are still open. Length's
excess application is outside the invoked predicate and stops the enclosing
append search rather than letting it reach the next captured length. -/
theorem an_inner_length_raise_cuts_the_enclosing_append_siblings :
    let trace := runAt 25 twoOpenSpines
    shapes trace = [.application (.partialAnswer 0), .application (.called 1)] ∧
    trace.effects = ["body"] ∧ excessAtTwo trace = true := by decide +kernel

def dataImproper (name : String) : Application Sigma := ⟨memory #[.const (.atom name), .const (.atom "tail"),
  variableCell "Output" 0], 0, 1, 2⟩

def isListError (trace : Observed) : Bool := match trace.terminalFault with
  | some (.stopped (.source (.listType _))) => true
  | _ => false

theorem an_improper_tail_is_data_but_not_a_registered_operand_vector :
    shapes (runAt 8 (dataImproper "ghost")) = [.data "ghost" 0 false] ∧
    isListError (runAt 8 (dataImproper "one")) = true := by decide +kernel

def wouldCreateCycle : Application Sigma := ⟨memory #[variableCell "Output" 0,
  .const (.atom "ghost"), .const .nil, cons 0 2], 1, 3, 0⟩

theorem the_post_unification_guard_rejects_a_new_cycle :
    check wouldCreateCycle.memory.heap wouldCreateCycle.arguments = .clear ∧
    shapes (runAt 12 wouldCreateCycle) = [] ∧ (runAt 12 wouldCreateCycle).terminalFault.isNone = true := by
  decide +kernel

def afterRefusal : Cursor Sigma World := ⟨true, [.reduce wouldCreateCycle,
  .reduce {wouldCreateCycle with arguments := 2}], 0⟩

theorem a_cyclic_output_does_not_bind_the_siblings_destination :
    shapes (run encoding services 22 afterRefusal) = [.data "ghost" 0 true] ∧
    (run encoding services 22 afterRefusal).terminalFault.isNone = true := by decide +kernel

def sharedDag : Application Sigma := ⟨memory #[.const (.atom "ghost"), .const .nil, .const (.atom "a"),
  .app ⟨"f", 1⟩ #[2], cons 3 1, cons 3 4, variableCell "Output" 0], 0, 5, 6⟩

theorem sharing_is_not_a_back_edge :
    check sharedDag.memory.heap sharedDag.arguments = .clear ∧
    shapes (runAt 10 sharedDag) = [.data "ghost" 2 true] := by decide +kernel

def invalidCaptured (cyclic : Bool) : Application Sigma := ⟨memory #[.const (.atom "ghost"),
  if cyclic then cons 0 1 else .const (.atom "tail"), closure 0 1, .const .nil, variableCell "Output" 0], 2, 3, 4⟩

def waitingOnCycle (trace : Observed) : Bool := match trace.terminalFault with
  | some (.window cursor) => match cursor.tasks with | .cyclicAppend _ :: _ => true | _ => false
  | _ => false

theorem cyclic_captured_lists_remain_pending_but_improper_captured_lists_fail :
    waitingOnCycle (runAt 12 (invalidCaptured true)) = true ∧
    shapes (runAt 12 (invalidCaptured false)) = [] ∧
    (runAt 12 (invalidCaptured false)).terminalFault.isNone = true := by decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduceControls

end
