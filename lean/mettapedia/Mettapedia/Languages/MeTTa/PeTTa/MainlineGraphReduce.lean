import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphData
import Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedLength

/-!
# The reached PeTTa reducer over graph operands

The administrative frontier keeps one stack of alternatives for private
partial expansion and registered length search. A retry retains the
enclosing non-backtrackable world but starts from its own saved logical
graph. Predicate execution and partial-result binding use the call service;
returned data uses the canonical unifier followed by the graph-wide test.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduce

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeTerm (Addr Memory Heap)
open Mettapedia.Logic.LP.RuntimeQuery (CollectionEncoding QueryError dereferencedRootCell)
open Mettapedia.Logic.LP.RuntimeListCompletion (FreeSpine)
open Mettapedia.Logic.ConstraintTypes (Trace)
open MainlineGraphData (Application Publication)
open MainlineReachedLength (OpenCall Names Stop)

variable {σ : LPSignature} {World Answer Fault Effect : Type}

structure Encoding (σ : LPSignature) where
  list : CollectionEncoding σ
  privatePartial : σ.functionSymbols
  partial_arity_two : σ.functionArity privatePartial = 2
  atomName : σ.constants → Option String

inductive Head where
  | symbol (name : String)
  | captured (base bound : Addr)
  | other

def readHead [DecidableEq σ.functionSymbols] (encoding : Encoding σ) (heap : Heap σ.scoped) (head : Addr) :
    Except QueryError Head :=
  match dereferencedRootCell heap head with
  | .error reason => .error reason
  | .ok (_, .const constant) => .ok ((encoding.atomName constant).elim .other .symbol)
  | .ok (_, .app symbol children) =>
    if shape : symbol = encoding.privatePartial ∧ children.size = 2 then
      .ok (.captured (children[0]'(by rw [shape.2]; decide)) (children[1]'(by rw [shape.2]; decide)))
    else .ok .other
  | .ok (_, .var _ _) => .ok .other

structure AppendChoice (σ : LPSignature) where
  base : Addr
  left : FreeSpine σ
  right : Addr
  destination : Addr

def afterAppend (base destination : Addr) (result : RuntimeListAppend.Joined σ) : Application σ :=
  ⟨result.memory, base, result.root, destination⟩

inductive Task (σ : LPSignature) where
  | reduce (reached : Application σ)
  | appendChoice (choice : AppendChoice σ) (nextLength : Nat)
  | lengthChoice (choice : OpenCall σ) (destination : Addr) (nextLength : Nat)
  | unifyData (destination : Addr) (active : RuntimeUnification.Machine σ.scoped)
  | cyclicAppend (backEdge : Addr)

structure Cursor (σ : LPSignature) (World : Type) where
  world : World
  tasks : List (Task σ)
  nextScope : Nat

def enter (entered : Application σ) (world : World) (scope : Nat) : Cursor σ World :=
  ⟨world, [.reduce entered], scope⟩

structure Services (σ : LPSignature) (World Answer Fault Effect : Type) where
  call : Addr → MainlineReachedLength.Service σ World Answer Fault Effect
  freshNames : Nat → Names σ

abbrev Reports (σ : LPSignature) (World Answer Fault Effect : Type) :=
  Trace (Publication σ ⊕ Answer) (Stop World Fault) Effect

inductive Step (σ : LPSignature) (World Answer Fault Effect : Type) where
  | finished
  | next (reports : Reports σ World Answer Fault Effect) (cursor : Cursor σ World)

def step [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Effect) (cursor : Cursor σ World) :
    Step σ World Answer Fault Effect :=
  match cursor.tasks with
  | [] => .finished
  | task :: rest =>
    let next := fun outputs world tasks => Step.next outputs ⟨world, tasks, cursor.nextScope + 1⟩
    let advance := fun tasks => next .done cursor.world tasks
    let failed := fun reason => next (.fault (.source reason)) cursor.world []
    let fallback := fun reached => match MainlineGraphData.begin encoding.list reached with
      | .error memory => failed (.allocation memory)
      | .ok unifying => advance (.unifyData reached.destination unifying :: rest)
    match task with
    | .reduce reached =>
      match readHead encoding reached.memory.heap reached.head with
      | .error reason => failed (.spine reason)
      | .ok .other => fallback reached
      | .ok (.symbol name) =>
        let calls := services.call reached.destination
        match MainlineReachedLength.prepare encoding.list (calls.registry cursor.world) name reached.memory reached.arguments with
        | .ordinary => fallback reached
        | .listType root => failed (.listType root)
        | .spine reason => failed (.spine reason)
        | .free choice => advance (.lengthChoice choice reached.destination 0 :: rest)
        | .sized head memory args =>
          let called := MainlineReachedLength.dispatchAfterCommit calls cursor.world head memory args
          next (called.observed.map Sum.inr) called.after rest
      | .ok (.captured base bound) =>
        match RuntimeListAppend.prepare encoding.list reached.memory bound with
        | .refused => advance rest
        | .cyclicLeft root => advance (.cyclicAppend root :: rest)
        | .spineError reason => failed (.spine reason)
        | .openLeft left => advance (.appendChoice ⟨base, left, reached.arguments, reached.destination⟩ 0 :: rest)
        | .fixed items =>
          match RuntimeListAppend.join encoding.list reached.memory items reached.arguments with
          | .error memory => failed (.allocation memory)
          | .ok joined => advance (.reduce (afterAppend base reached.destination joined) :: rest)
    | .appendChoice choice length =>
      let fields := MainlineReachedLength.fields (services.freshNames cursor.nextScope) length
      match RuntimeListAppend.extendLeft encoding.list choice.left fields choice.right with
      | .error reason => failed (.allocation reason)
      | .ok joined => advance (.reduce (afterAppend choice.base choice.destination joined) :: .appendChoice choice (length + 1) :: rest)
    | .lengthChoice choice destination length =>
      let round := MainlineReachedLength.visit encoding.list (services.call destination) choice
        (services.freshNames cursor.nextScope) cursor.world length
      next (round.observed.map Sum.inr) round.after (.lengthChoice choice destination (length + 1) :: rest)
    | .unifyData output (.running pending) =>
      let resumed := RuntimeUnification.runSteps 1 (.running pending)
      advance (.unifyData output resumed :: rest)
    | .unifyData output (.terminal reached) =>
      match MainlineGraphData.finish output reached with
      | .publish result => next (.answer (.inl result) .done) cursor.world rest
      | .refuse _ => advance rest
      | .memoryError reason => failed (.allocation reason)
      | .invalidAddress address => failed (.allocation (.invalidAddress address))
      | .depthLimit => failed (.graphCheckLimit output)
    | .cyclicAppend _ => .next .done cursor

theorem open_append_passes_the_reached_base_and_keeps_the_choice
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Effect) (world : World)
    (choice : AppendChoice σ) (length scope : Nat) (rest : List (Task σ)) (joined : RuntimeListAppend.Joined σ)
    (built : RuntimeListAppend.extendLeft encoding.list choice.left
      (MainlineReachedLength.fields (services.freshNames scope) length) choice.right = .ok joined) :
    step encoding services ⟨world, .appendChoice choice length :: rest, scope⟩ =
      .next .done ⟨world, .reduce (afterAppend choice.base choice.destination joined) :: .appendChoice choice (length + 1) :: rest, scope + 1⟩ := by
  simp [step, built]

inductive Interrupt (σ : LPSignature) (World Fault : Type) where
  | stopped (reason : Stop World Fault)
  | window (continuation : Cursor σ World)

abbrev Search (σ : LPSignature) (World Answer Fault Effect : Type) :=
  Trace (Publication σ ⊕ Answer) (Interrupt σ World Fault) Effect

def run [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Effect) : Nat → Cursor σ World → Search σ World Answer Fault Effect
  | 0, cursor => if cursor.tasks.isEmpty then .done else .fault (.window cursor)
  | fuel + 1, cursor =>
    match step encoding services cursor with
    | .finished => .done
    | .next observed next => (observed.mapFault Interrupt.stopped).append (run encoding services fuel next)

def resume [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Effect) (more : Nat) :
    Search σ World Answer Fault Effect → Search σ World Answer Fault Effect :=
  Trace.continueFault fun
  | .stopped reason => .fault (.stopped reason)
  | .window cursor => run encoding services more cursor

private theorem resume_append [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Effect) (more : Nat)
    (first : Reports σ World Answer Fault Effect) (tail : Search σ World Answer Fault Effect) :
    resume encoding services more ((first.mapFault Interrupt.stopped).append tail) =
      (first.mapFault Interrupt.stopped).append (resume encoding services more tail) :=
  Trace.continueFault_append_mapFault _ _ _ _ (fun _ => rfl)

theorem resume_exact [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Effect)
    (prior more : Nat) (cursor : Cursor σ World) :
    resume encoding services more (run encoding services prior cursor) = run encoding services (prior + more) cursor := by
  induction prior generalizing cursor with
  | zero =>
    obtain ⟨world, tasks, scope⟩ := cursor
    cases tasks with
    | nil => cases more <;> rfl
    | cons first rest => simp only [run, List.isEmpty_cons, Bool.false_eq_true, if_false, resume, Trace.continueFault, Nat.zero_add]
  | succ fuel ih =>
    rw [Nat.succ_add, run, run]
    cases moved : step encoding services cursor with
    | finished => rfl
    | next observed new => simp only [resume_append, ih]

theorem cyclic_left_keeps_the_later_tasks_waiting [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Effect) (fuel : Nat) (world : World)
    (root scope : Addr) (rest : List (Task σ)) :
    run encoding services fuel ⟨world, .cyclicAppend root :: rest, scope⟩ =
      .fault (.window ⟨world, .cyclicAppend root :: rest, scope⟩) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => exact ih

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduce
