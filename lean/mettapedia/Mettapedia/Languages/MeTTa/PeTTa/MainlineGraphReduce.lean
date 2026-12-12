module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphData
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedLength

/-!
# The reached PeTTa reducer over graph operands

The administrative frontier keeps one stack of alternatives for private
partial expansion and registered length search. It retains the saved
logical graphs, independently of the current non-backtrackable world.
An invocation is a frontier action, separate from the service that runs
it. Returned data uses the canonical unifier and the graph-wide test.
-/


@[expose] public section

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

structure Frontier (σ : LPSignature) where
  tasks : List (Task σ)
  nextScope : Nat

def Cursor.frontier (cursor : Cursor σ World) : Frontier σ :=
  ⟨cursor.tasks, cursor.nextScope⟩

def Frontier.inWorld (frontier : Frontier σ) (world : World) : Cursor σ World :=
  ⟨world, frontier.tasks, frontier.nextScope⟩

def enter (entered : Application σ) (world : World) (scope : Nat) : Cursor σ World :=
  ⟨world, [.reduce entered], scope⟩

/-- Registration has already committed. This vector belongs to this
length alternative, with the original destination and its reached heap. -/
structure Invocation (σ : LPSignature) where
  destination : Addr
  head : String
  memory : Memory σ.scoped
  actuals : List Addr
  /-- The hook receives this very list, not a reconstruction of it. -/
  spine : Addr

inductive Move (σ : LPSignature) (Fault : Type) where
  | finished
  | advance (next : Frontier σ)
  | publish (result : Publication σ) (next : Frontier σ)
  | invoke (invocation : Invocation σ) (next : Frontier σ)
  | failed (reason : MainlineReachedLength.Issue Fault)

def unifierMemory : RuntimeUnification.Machine σ.scoped → Memory σ.scoped
  | .running active => active.memory
  | .terminal (.success memory) | .terminal (.failure memory) | .terminal (.runtimeError _ memory) => memory

abbrev Receipt (σ : LPSignature) (Fault : Type) := Move σ Fault × Option (Memory σ.scoped)

def dataMove (encoding : CollectionEncoding σ) (reached : Application σ)
    (rest : List (Task σ)) (scope : Nat) : Receipt σ Fault :=
  match MainlineGraphData.begin encoding reached with
  | .error memory => (.failed (.allocation memory), none)
  | .ok unifying =>
      (.advance ⟨.unifyData reached.destination unifying :: rest, scope + 1⟩, some (unifierMemory unifying))

/-- This is the continuation of the registration test. In particular the
free-spine alternative saves only the committed length route, not a request
to test registration on its next retry. -/
def afterRegistration [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : CollectionEncoding σ) (registered : Bool) (name : String)
    (reached : Application σ) (rest : List (Task σ)) (scope : Nat) : Receipt σ Fault :=
  match MainlineReachedLength.prepareAfterRegistration encoding registered name reached.memory reached.arguments with
  | .ordinary => dataMove encoding reached rest scope
  | .listType root => (.failed (.listType root), none)
  | .spine reason => (.failed (.spine reason), none)
  | .free choice => (.advance ⟨.lengthChoice choice reached.destination 0 :: rest, scope + 1⟩, none)
  | .sized head memory args =>
      (.invoke ⟨reached.destination, head, memory, args, reached.arguments⟩ ⟨rest, scope + 1⟩, some memory)

inductive PendingMove (σ : LPSignature) (Fault : Type) where
  | ready (receipt : Receipt σ Fault)
  | readRegistration (name : String) (application : Application σ) (rest : List (Task σ))

/-- On only a reached symbol, suspend before the registration test.
On all other cases the move already has its reached heap. -/
def nextMove [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (freshNames : Nat → Names σ) (frontier : Frontier σ) : PendingMove σ Fault :=
  match frontier.tasks with
  | [] => .ready (.finished, none)
  | task :: rest =>
    let next := fun tasks => Frontier.mk tasks (frontier.nextScope + 1)
    let failed := fun problem => PendingMove.ready (Move.failed problem, none)
    let advance := fun tasks memory => PendingMove.ready (Move.advance (next tasks), memory)
    match task with
    | .reduce reached =>
      match readHead encoding reached.memory.heap reached.head with
      | .error reason => failed (.spine reason)
      | .ok .other => .ready (dataMove encoding.list reached rest frontier.nextScope)
      | .ok (.symbol name) => .readRegistration name reached rest
      | .ok (.captured base bound) =>
        match RuntimeListAppend.prepare encoding.list reached.memory bound with
        | .refused => advance rest none
        | .cyclicLeft root => advance (.cyclicAppend root :: rest) none
        | .spineError reason => failed (.spine reason)
        | .openLeft left => advance (.appendChoice ⟨base, left, reached.arguments, reached.destination⟩ 0 :: rest) none
        | .fixed items =>
          match RuntimeListAppend.join encoding.list reached.memory items reached.arguments with
          | .error memory => failed (.allocation memory)
          | .ok joined => advance (.reduce (afterAppend base reached.destination joined) :: rest) (some joined.memory)
    | .appendChoice choice length =>
      let fields := MainlineReachedLength.fields (freshNames frontier.nextScope) length
      match RuntimeListAppend.extendLeft encoding.list choice.left fields choice.right with
      | .error reason => failed (.allocation reason)
      | .ok joined => advance
          (.reduce (afterAppend choice.base choice.destination joined) :: .appendChoice choice (length + 1) :: rest)
          (some joined.memory)
    | .lengthChoice choice destination length =>
      match MainlineReachedLength.completeLength encoding.list choice (freshNames frontier.nextScope) length with
      | .error reason => failed (.allocation reason)
      | .ok completed => .ready (.invoke ⟨destination, choice.head, completed.memory, completed.operands, choice.spine⟩
          (next (.lengthChoice choice destination (length + 1) :: rest)), some completed.memory)
    | .unifyData output (.running pending) =>
      let resumed := RuntimeUnification.runSteps 1 (.running pending)
      advance (.unifyData output resumed :: rest) (some (unifierMemory resumed))
    | .unifyData output (.terminal reached) =>
      match MainlineGraphData.finish output reached with
      | .publish result => .ready (.publish result (next rest), some result.memory)
      | .refuse _ => advance rest none
      | .memoryError reason => failed (.allocation reason)
      | .invalidAddress address => failed (.allocation (.invalidAddress address))
      | .depthLimit => failed (.graphCheckLimit output)
    | .cyclicAppend _ => .ready (.advance frontier, none)

theorem next_move_asks_only_for_a_reached_symbol [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (freshNames : Nat → Names σ) (application : Application σ)
    (rest : List (Task σ)) (scope : Nat) (name : String)
    (read : readHead encoding application.memory.heap application.head = .ok (.symbol name)) :
    nextMove (Fault := Fault) encoding freshNames ⟨.reduce application :: rest, scope⟩ =
      .readRegistration name application rest := by simp [nextMove, read]

/-- Emit the heap reached by the current move, not the saved heap of the
next alternative. A pure registry is one way to discharge the read. -/
def moveWithMemory [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → MainlineReachedDispatch.Registry)
    (freshNames : Nat → Names σ) (frontier : Frontier σ) : Receipt σ Fault :=
  match nextMove encoding freshNames frontier with
  | .ready receipt => receipt
  | .readRegistration name reached rest =>
      afterRegistration encoding.list ((registry reached.destination) name).registered
        name reached rest frontier.nextScope

def move [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → MainlineReachedDispatch.Registry)
    (freshNames : Nat → Names σ) (frontier : Frontier σ) : Move σ Fault :=
  (moveWithMemory encoding registry freshNames frontier).1

theorem completing_length_needs_no_registration_read
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (freshNames : Nat → Names σ)
    (choice : OpenCall σ) (destination : Addr) (length scope : Nat) (rest : List (Task σ))
    (completed : RuntimeListCompletion.Completion σ)
    (built : MainlineReachedLength.completeLength encoding.list choice (freshNames scope) length = .ok completed) :
    nextMove (Fault := Fault) encoding freshNames ⟨.lengthChoice choice destination length :: rest, scope⟩ =
      .ready (.invoke ⟨destination, choice.head, completed.memory, completed.operands, choice.spine⟩
        ⟨.lengthChoice choice destination (length + 1) :: rest, scope + 1⟩, some completed.memory) := by
  simp [nextMove, built]

theorem length_alternative_uses_the_original_choice
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → MainlineReachedDispatch.Registry) (freshNames : Nat → Names σ)
    (choice : OpenCall σ) (destination : Addr) (length scope : Nat) (rest : List (Task σ))
    (completed : RuntimeListCompletion.Completion σ)
    (built : MainlineReachedLength.completeLength encoding.list choice (freshNames scope) length = .ok completed) :
    move (Fault := Fault) encoding registry freshNames ⟨.lengthChoice choice destination length :: rest, scope⟩ =
      .invoke ⟨destination, choice.head, completed.memory, completed.operands, choice.spine⟩
        ⟨.lengthChoice choice destination (length + 1) :: rest, scope + 1⟩ := by
  simp only [move, moveWithMemory, completing_length_needs_no_registration_read encoding freshNames
    choice destination length scope rest completed built]

/-- Every requested length exists, and its trailed graph completion has
exactly the checkpoint saved by the next choice. Neither property
requires the committed head still to be registered. -/
theorem length_alternative_exists_and_restores
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → MainlineReachedDispatch.Registry) (freshNames : Nat → Names σ)
    (choice : OpenCall σ) (destination : Addr) (length scope : Nat) (rest : List (Task σ))
    (formed : choice.arguments.memory.heap.checkWellFormed = true)
    (shaped : choice.arguments.memory.heap.checkWellShaped = true) :
    ∃ completed : RuntimeListCompletion.Completion σ,
      move (Fault := Fault) encoding registry freshNames ⟨.lengthChoice choice destination length :: rest, scope⟩ =
        .invoke ⟨destination, choice.head, completed.memory, completed.operands, choice.spine⟩
          ⟨.lengthChoice choice destination (length + 1) :: rest, scope + 1⟩ ∧
      completed.operands.length = choice.arguments.known.length + length ∧
      completed.memory.restore choice.arguments.memory.checkpoint = .ok choice.arguments.memory := by
  obtain ⟨completed, built⟩ := RuntimeListCompletion.completion_exists encoding.list choice.arguments
    (MainlineReachedLength.fields (freshNames scope) length)
  exact ⟨completed, length_alternative_uses_the_original_choice encoding registry freshNames choice
    destination length scope rest completed built, MainlineReachedLength.visit_count built,
    RuntimeListCompletion.backtrack_after_completion built formed shaped⟩

theorem append_alternative_reenters_reduce_and_keeps_the_original_choice
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → MainlineReachedDispatch.Registry) (freshNames : Nat → Names σ)
    (choice : AppendChoice σ) (length scope : Nat) (rest : List (Task σ)) (joined : RuntimeListAppend.Joined σ)
    (built : RuntimeListAppend.extendLeft encoding.list choice.left
      (MainlineReachedLength.fields (freshNames scope) length) choice.right = .ok joined) :
    move (Fault := Fault) encoding registry freshNames ⟨.appendChoice choice length :: rest, scope⟩ =
      .advance ⟨.reduce (afterAppend choice.base choice.destination joined) ::
        .appendChoice choice (length + 1) :: rest, scope + 1⟩ := by
  simp [move, moveWithMemory, nextMove, built]

theorem append_alternative_exists_and_restores
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (registry : Addr → MainlineReachedDispatch.Registry) (freshNames : Nat → Names σ)
    (choice : AppendChoice σ) (length scope : Nat) (rest : List (Task σ))
    (rightLive : choice.right < choice.left.memory.heap.size)
    (leftLive : ∀ address ∈ choice.left.known, address < choice.left.memory.heap.size)
    (formed : choice.left.memory.heap.checkWellFormed = true)
    (shaped : choice.left.memory.heap.checkWellShaped = true) :
    ∃ joined : RuntimeListAppend.Joined σ,
      move (Fault := Fault) encoding registry freshNames ⟨.appendChoice choice length :: rest, scope⟩ =
        .advance ⟨.reduce (afterAppend choice.base choice.destination joined) ::
          .appendChoice choice (length + 1) :: rest, scope + 1⟩ ∧
      joined.memory.restore choice.left.memory.checkpoint = .ok choice.left.memory := by
  obtain ⟨joined, built⟩ := RuntimeListAppend.each_extension_exists encoding.list choice.left
    (MainlineReachedLength.fields (freshNames scope) length) choice.right rightLive leftLive
  exact ⟨joined, append_alternative_reenters_reduce_and_keeps_the_original_choice encoding registry freshNames
    choice length scope rest joined built, RuntimeListAppend.backtrack_after_extension built formed shaped⟩

structure Services (σ : LPSignature) (World Answer Fault Effect : Type) where
  call : Addr → MainlineReachedLength.Service σ World Answer Fault Effect
  freshNames : Nat → Names σ

abbrev Reports (σ : LPSignature) (World Answer Fault Effect : Type) :=
  Trace (Publication σ ⊕ Answer) (Stop World Fault) Effect

inductive Step (σ : LPSignature) (World Answer Fault Effect : Type) where
  | finished
  | next (reports : Reports σ World Answer Fault Effect) (cursor : Cursor σ World)

/-- Observe each complete invocation as a word. The invocation-independent
graph transitions are the same as in the producer interpretation. -/
def step [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Effect) (cursor : Cursor σ World) :
    Step σ World Answer Fault Effect :=
  match move encoding (fun dst => (services.call dst).registry cursor.world) services.freshNames cursor.frontier with
  | .finished => .finished
  | .advance next => .next .done (next.inWorld cursor.world)
  | .publish result next => .next (.answer (.inl result) .done) (next.inWorld cursor.world)
  | .invoke entered next =>
    let called := MainlineReachedLength.dispatchAfterCommit (services.call entered.destination) cursor.world
      entered.head entered.memory entered.actuals
    .next (called.observed.map Sum.inr) (next.inWorld called.after)
  | .failed reason => .next (.fault (.source reason)) ⟨cursor.world, [], cursor.nextScope + 1⟩

theorem open_append_passes_the_reached_base_and_keeps_the_choice
    [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (encoding : Encoding σ) (services : Services σ World Answer Fault Effect) (world : World)
    (choice : AppendChoice σ) (length scope : Nat) (rest : List (Task σ)) (joined : RuntimeListAppend.Joined σ)
    (built : RuntimeListAppend.extendLeft encoding.list choice.left
      (MainlineReachedLength.fields (services.freshNames scope) length) choice.right = .ok joined) :
    step encoding services ⟨world, .appendChoice choice length :: rest, scope⟩ =
      .next .done ⟨world, .reduce (afterAppend choice.base choice.destination joined) :: .appendChoice choice (length + 1) :: rest, scope + 1⟩ := by
  simp [step, Cursor.frontier, Frontier.inWorld, append_alternative_reenters_reduce_and_keeps_the_original_choice, built]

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
    | cons first rest => simp only [run, List.isEmpty_cons, Bool.false_eq_true, ite_false, resume, Trace.continueFault, Nat.zero_add]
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
