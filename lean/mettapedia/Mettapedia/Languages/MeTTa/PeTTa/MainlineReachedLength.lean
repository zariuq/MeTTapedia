module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveApplication
public import Mettapedia.Logic.LP.RuntimeListCompletion
public import Mettapedia.Logic.ConstraintTypes.TraceEnumeration

/-!
# Length alternatives of a reached PeTTa call

The registered-symbol guard commits before the variable-length goal.
Each length alternative starts with the original binding checkpoint,
then consults the current arities. Non-backtrackable state is threaded
separately, so deleting registration cannot send an already entered
length choice to the data route.

This boundary starts after recognition of the symbol and any private
partial expansion. The unregistered route is handed back without counting
the spine; its graph-wide acyclicity check is a different operation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedLength

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeTerm (Addr Heap Memory MemoryError)
open Mettapedia.Logic.LP.RuntimeQuery (CollectionEncoding QueryError)
open Mettapedia.Logic.LP.RuntimeListSpine (inspect)
open Mettapedia.Logic.LP.RuntimeListCompletion (FreeSpine complete)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Logic.ConstraintTypes.Trace.Enumeration (Round Visit Search)
open MainlineReachedDispatch (Callable Registry exact Selects)
open MainlineOpenApplication (Exit Phase classifyWith allowedArities)
open IntrinsicTypeFacts (named)
open DispatchErrorScope (caught)

variable {σ : LPSignature} {World Answer Fault Effect : Type}

inductive Issue (Fault : Type) where
  | source (reason : Fault)
  | listType (root : Addr)
  | spine (reason : QueryError)
  | allocation (reason : MemoryError)
  | graphCheckLimit (root : Addr)

abbrev Stop (World Fault : Type) := Exit World (Issue Fault)

def actualException (raised : Fault → Bool) : Issue Fault → Bool
  | .source reason => raised reason
  | .listType _ => true
  | .spine _ | .allocation _ | .graphCheckLimit _ => false

structure OpenCall (σ : LPSignature) where
  head : String
  arguments : FreeSpine σ
  /-- Original list root, which can differ from its free tail. -/
  spine : Addr

inductive Plan (σ : LPSignature) where
  | ordinary
  | sized (head : String) (memory : Memory σ.scoped) (arguments : List Addr)
  | free (call : OpenCall σ)
  | listType (root : Addr)
  | spine (reason : QueryError)

def prepareAfterRegistration [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (registered : Bool) (head : String)
    (memory : Memory σ.scoped) (args : Addr) : Plan σ :=
  if registered then
    match found : inspect encoding memory.heap args with
    | .error reason => .spine reason
    | .ok ⟨known, .nil⟩ => .sized head memory known
    | .ok ⟨known, .free root identity⟩ => .free ⟨head,
      FreeSpine.ofInspection encoding memory args known root identity found, args⟩
    | .ok ⟨_, .improper _⟩ | .ok ⟨_, .cycle _⟩ => .listType args
  else .ordinary

def prepare [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (registry : Registry) (head : String)
    (memory : Memory σ.scoped) (args : Addr) : Plan σ :=
  prepareAfterRegistration encoding (registry head).registered head memory args

theorem unregistered_does_not_count [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (registry : Registry) (head : String)
    (memory : Memory σ.scoped) (args : Addr) (unknown : (registry head).registered = false) :
    prepare encoding registry head memory args = .ordinary := by simp [prepare, prepareAfterRegistration, unknown]

abbrev Body (σ : LPSignature) (World Answer Fault Effect : Type) :=
  World → String → Memory σ.scoped → List Addr → Round World Answer (Stop World Fault) Effect

structure Service (σ : LPSignature) (World Answer Fault Effect : Type) where
  registry : World → Registry
  predicate : Body σ World Answer Fault Effect
  partialResult : Body σ World Answer Fault Effect
  languageRaise : Fault → Bool

def phaseAfterCommit (entry : Callable) (count : Nat) : Phase :=
  classifyWith (exact entry count) entry.inputArities count

theorem phase_reads_live_arity (entry : Callable) (count : Nat) (phase : Phase) :
    phaseAfterCommit entry count = phase ↔ Selects entry count phase :=
  MainlineReachedDispatch.select_iff entry count phase

theorem agrees_with_finite_dispatch (registry : Registry) (head : String)
    (arguments : List IntrinsicTypeFacts.TypeTerm) (registered : (registry head).registered = true) :
    MainlineReachedDispatch.reduce registry (.term (named head)) arguments =
      MainlineReachedDispatch.atPhase (registry head) head arguments (phaseAfterCommit (registry head) arguments.length) := by
  simp [MainlineReachedDispatch.reduce, MainlineReachedDispatch.symbol?, named, registered, phaseAfterCommit]

def dispatchAfterCommit (service : Service σ World Answer Fault Effect)
    (world : World) (head : String) (memory : Memory σ.scoped) (args : List Addr) :
    Round World Answer (Stop World Fault) Effect :=
  let entry := service.registry world head
  match phaseAfterCommit entry args.length with
  | .saturated =>
    let body := service.predicate world head memory args
    { body with observed := caught (MainlineLiveApplication.isRaise (actualException service.languageRaise)) body.observed }
  | .undersaturated => service.partialResult world head memory args
  | .overapplied => ⟨.fault (.overapplication (named head) (allowedArities entry.inputArities) args.length), world⟩

theorem released_registration_does_not_reopen_entry (service : Service σ World Answer Fault Effect)
    (another : World → Registry) (world : World) (head : String) (memory : Memory σ.scoped) (args : List Addr)
    (registration : Bool) (sameFields : another world head = {service.registry world head with registered := registration}) :
    dispatchAfterCommit {service with registry := another} world head memory args =
      dispatchAfterCommit service world head memory args := by
  simp only [dispatchAfterCommit, phaseAfterCommit, sameFields, exact]

/-- Fresh identifiers for the additional operand slots are supplied by the
language's name scope. There is no dependence on their spelling in length
selection; actual variable cells keep their graph identities. -/
abbrev Names (σ : LPSignature) := Nat → Nat → ScopedVar σ.vars

def fields (names : Names σ) (extra : Nat) : List (ScopedVar σ.vars) :=
  (List.range extra).map (names extra)

def completeLength (encoding : CollectionEncoding σ) (call : OpenCall σ) (names : Names σ) (extra : Nat) :
    Except MemoryError (RuntimeListCompletion.Completion σ) :=
  complete encoding call.arguments (fields names extra)

def visit (encoding : CollectionEncoding σ) (service : Service σ World Answer Fault Effect)
    (call : OpenCall σ) (names : Names σ) : Visit World Answer (Stop World Fault) Effect := fun world extra =>
  match completeLength encoding call names extra with
  | .error reason => ⟨.fault (.source (.allocation reason)), world⟩
  | .ok completed => dispatchAfterCommit service world call.head completed.memory completed.operands

def run (encoding : CollectionEncoding σ) (service : Service σ World Answer Fault Effect)
    (call : OpenCall σ) (names : Names σ) (world : World) (window : Nat) : Search World Answer (Stop World Fault) Effect :=
  Trace.Enumeration.run (visit encoding service call names) window world 0

theorem visit_count {encoding : CollectionEncoding σ} {call : OpenCall σ} {names : Names σ} {extra : Nat}
    {result : RuntimeListCompletion.Completion σ}
    (completed : complete encoding call.arguments (fields names extra) = .ok result) :
    result.operands.length = call.arguments.known.length + extra := by
  simpa only [fields, List.length_map, List.length_range] using (RuntimeListCompletion.complete_size completed).2.1

theorem each_length_has_a_reached_vector (encoding : CollectionEncoding σ) (call : OpenCall σ)
    (names : Names σ) (extra : Nat) :
    ∃ result, complete encoding call.arguments (fields names extra) = .ok result ∧
      result.operands.length = call.arguments.known.length + extra := by
  obtain ⟨result, reached⟩ := RuntimeListCompletion.completion_exists encoding call.arguments (fields names extra)
  exact ⟨result, reached, visit_count reached⟩

theorem resumes_at_the_next_length (encoding : CollectionEncoding σ) (service : Service σ World Answer Fault Effect)
    (call : OpenCall σ) (names : Names σ) (world : World) (window more : Nat) :
    Trace.Enumeration.resume (visit encoding service call names) more (run encoding service call names world window) =
      run encoding service call names world (window + more) :=
  Trace.Enumeration.resume_exact _ _ _ _ _

end Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedLength
