module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedLength
public import Mettapedia.Logic.Prolog.SourceRuntime
-- Kernel decide/cbv reduction needs List.mergeSort and Array.all bodies from Init.
import all Init.Data.List.Sort.Basic
import all Init.Data.Array.Basic

/-! Executed open-length, alias, rollback and rational-spine controls. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedLengthControls

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeTerm (Addr Heap Memory)
open Mettapedia.Logic.LP.RuntimeListSpine (inspect)
open Mettapedia.Logic.LP.RuntimeListCompletion (FreeSpine complete)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma collectionEncoding)
open MainlineReachedLength (OpenCall Plan Service Names Stop prepare run visit)
open MainlineReachedDispatch (Callable Registry)

abbrev World := Bool
abbrev Fault := Empty
abbrev Effect := String

inductive Reply where
  | partialValue (arity : Nat)
  | fromBody (arity : Nat)
  deriving DecidableEq

def identity : ScopedVar Sigma.vars := .at 0 ⟨"Tail", 0⟩
def aliasName : ScopedVar Sigma.vars := .at 0 ⟨"Alias", 1⟩

def names : Names Sigma := fun attempt field => .at (attempt + 1) ⟨"_", field⟩

def freeMemory : Memory Sigma.scoped := ⟨#[.var identity none], #[]⟩

def initialTail : FreeSpine Sigma :=
  FreeSpine.ofInspection collectionEncoding freeMemory 0 [] 0 identity rfl

def openCall (name : String) : OpenCall Sigma := ⟨name, initialTail, 0⟩

def entry (registered : Bool) (arities : List Nat) : Callable :=
  ⟨registered, arities, false, fun _ => false, fun _ => false, false⟩

def table (world : World) : Registry
  | "one" => entry true [1]
  | "withdraw" => entry world (if world then [0] else [])
  | "unbounded" => entry true []
  | _ => entry false []

def fixture : Service Sigma World Reply Fault Effect where
  registry := table
  languageRaise := fun reason => nomatch reason
  predicate := fun world head _ args =>
    ⟨.effect "body" (.answer (.fromBody args.length) .done), if head = "withdraw" then false else world⟩
  partialResult := fun world _ _ args => ⟨.answer (.partialValue args.length) .done, world⟩

def started (name : String) (window : Nat) := run collectionEncoding fixture (openCall name) names true window

inductive Boundary where
  | pending (world : World) (next : Nat)
  | excess (allowed : List Nat) («given» : Nat)
  | other
  deriving DecidableEq

def boundary : Option (Trace.Enumeration.Stop World (Stop World Fault)) → Boundary
  | some (.pending world next) => .pending world next
  | some (.branch (.overapplication _ allowed «given»)) => .excess allowed «given»
  | _ => .other

theorem the_free_tail_is_selected_before_lengths :
    prepare collectionEncoding (table true) "one" freeMemory 0 = .free (openCall "one") := rfl

theorem length_order_partial_then_predicate_then_excess :
    (started "one" 8).answers = [.partialValue 0, .fromBody 1] ∧
    (started "one" 8).effects = ["body"] ∧
    boundary (started "one" 8).terminalFault = .excess [1] 2 := by
  decide +kernel

theorem resumption_keeps_the_prefix_without_repeating_the_body :
    let first := started "one" 2
    let later := Trace.Enumeration.resume (visit collectionEncoding fixture (openCall "one") names) 5 first
    boundary first.terminalFault = .pending true 2 ∧ later.answers = first.answers ∧
      later.effects = ["body"] ∧ boundary later.terminalFault = .excess [1] 2 := by
  decide +kernel

theorem withdrawal_keeps_the_committed_head_but_changes_arity :
    prepare collectionEncoding (table false) "withdraw" freeMemory 0 = .ordinary ∧
    (started "withdraw" 3).answers = [.fromBody 0, .partialValue 1, .partialValue 2] ∧
    (started "withdraw" 3).effects = ["body"] ∧
    boundary (started "withdraw" 3).terminalFault = .pending false 3 := by
  refine ⟨rfl, ?_⟩
  decide +kernel

def noAnswers : Service Sigma World Reply Fault Effect := {fixture with
  partialResult := fun world _ _ _ => ⟨.done, world⟩}

theorem a_silent_open_tail_is_not_exhaustion :
    let noOutputs := run collectionEncoding noAnswers (openCall "unbounded") names true 3
    noOutputs.answers = [] ∧ boundary noOutputs.terminalFault = .pending true 3 := by
  decide +kernel

/-- The first operand is an alias of the list's tail, like `[H, T | T]`.
The reached root of the tail is `0`, not the separate alias cell `1`. -/
def aliasMemory : Memory Sigma.scoped := ⟨#[.var identity none, .var aliasName (some 0),
  .app collectionEncoding.cons #[1, 0]], #[]⟩

def aliasTail : FreeSpine Sigma :=
  FreeSpine.ofInspection collectionEncoding aliasMemory 2 [1] 0 identity rfl

theorem closing_the_tail_updates_the_existing_operand_alias :
    match complete collectionEncoding aliasTail [] with
    | .error _ => False
    | .ok reached =>
      reached.operands = [1] ∧ reached.memory.heap.deref 1 = .ok (.root reached.tailValue) ∧
      inspect collectionEncoding reached.memory.heap 2 = .ok ⟨[1], .nil⟩ ∧
      reached.memory.restore aliasMemory.checkpoint = .ok aliasMemory := by
  cbv

theorem the_next_alternative_restores_before_extending :
    match complete collectionEncoding aliasTail (MainlineReachedLength.fields names 1) with
    | .error _ => False
    | .ok reached =>
      reached.operands = [1, 3] ∧ reached.memory.heap.deref 1 = .ok (.root reached.tailValue) ∧
      inspect collectionEncoding reached.memory.heap 2 = .ok ⟨[1, 3], .nil⟩ ∧
      reached.memory.restore aliasMemory.checkpoint = .ok aliasMemory := by
  cbv

def copiedTailMemory : Memory Sigma.scoped := {aliasMemory with heap := aliasMemory.heap.push (.var (names 0 0) none)}

def copiedTail : FreeSpine Sigma :=
  FreeSpine.ofInspection collectionEncoding copiedTailMemory 3 [] 3 (names 0 0) rfl

/-- Closing a fresh copy is observable through the original operand alias:
the original still dereferences to an unbound cell. -/
theorem binding_a_copy_is_not_completion_of_the_input :
    match complete collectionEncoding copiedTail [] with
    | .error _ => False
    | .ok reached =>
      reached.memory.heap.deref 1 = .ok (.root 0) ∧
      inspect collectionEncoding reached.memory.heap 2 = .ok ⟨[1], .free 0 identity⟩ := by
  exact ⟨rfl, rfl⟩

def cyclic : Memory Sigma.scoped := ⟨#[.app collectionEncoding.cons #[1, 0], .const (.atom "z")], #[]⟩
def rationalElement : Memory Sigma.scoped := ⟨#[.app collectionEncoding.cons #[0, 0], .const .nil,
  .app collectionEncoding.cons #[0, 1]], #[]⟩
def improper : Memory Sigma.scoped := ⟨#[.app collectionEncoding.cons #[1, 1], .const (.atom "z")], #[]⟩

theorem rational_payload_is_not_a_cyclic_spine :
    inspect collectionEncoding cyclic.heap 0 = .ok ⟨[1], .cycle 0⟩ ∧
    prepare collectionEncoding (table true) "one" cyclic 0 = .listType 0 ∧
    prepare collectionEncoding (table true) "one" rationalElement 2 = .sized "one" rationalElement [0] ∧
    prepare collectionEncoding (table true) "one" improper 0 = .listType 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem an_unregistered_head_does_not_try_to_count_cyclic_data :
    prepare collectionEncoding (table true) "unknown" cyclic 0 = .ordinary := rfl

end Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedLengthControls
