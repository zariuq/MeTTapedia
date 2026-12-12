module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSource
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduceControls
public import Mettapedia.Machines.OrderedProtocol.PredicateScope

public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSource
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSource
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduceControls
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduceControls
public meta import Mettapedia.Machines.OrderedProtocol.PredicateScope
import all Mettapedia.Machines.OrderedProtocol.PredicateScope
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
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduce
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedLength
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphData
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveApplication
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplication
import all Mettapedia.Logic.LP.RuntimeQuery
import all Mettapedia.Logic.Prolog.ClauseReflection
import all Mettapedia.Logic.Prolog.ReachedQuery
import all Mettapedia.Logic.Prolog.RuntimeControl
import all Mettapedia.Logic.Prolog.SourceRuntime
import all Mettapedia.Logic.Prolog.SourceSignature
import all Mettapedia.Logic.ConstraintTypes.TraceEnumeration
import all Mettapedia.Logic.LP.RuntimeDatabase
import all Mettapedia.Logic.LP.RuntimeListAppend
import all Mettapedia.Logic.LP.RuntimeListCompletion
import all Mettapedia.Logic.LP.RuntimeMaterializeSoundness
import all Mettapedia.Logic.LP.RuntimeTermAcyclic
import all Mettapedia.Logic.Prolog.ReaderLexer
import all Mettapedia.Logic.Prolog.ReaderNumber
import all Mettapedia.Logic.Prolog.ReaderSource
import all Mettapedia.Logic.Prolog.RuntimeClauseDecode
import all Mettapedia.Logic.Prolog.SourceTermOrder
import all Mettapedia.Logic.Prolog.Syntax
import all Mettapedia.Machines.OrderedProtocol.Offers
@[expose] public section

/-! Source predicates reached through the graph reducer, with no operand readback. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceControls

open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Logic.LP.RuntimeTerm (Addr Memory Heap)
open Mettapedia.Logic.LP.RuntimeDatabase (Database)
open Mettapedia.Logic.LP.RuntimeListCompletion (FreeSpine)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.Prolog.RuntimeControl (World Session applyDatabaseRequest)
open Mettapedia.Machines.OrderedProtocol.Offers (withinPredicate)
open MainlineGraphData (Application)
open MainlineGraphReduce (Invocation move)
open MainlineGraphReduceControls (encoding callable cons memory variableCell)

inductive Value where
  | symbol (name : String)
  | free (root : Addr)
  | rational (root : Addr)
  | other
  deriving DecidableEq

inductive Stop where
  | languageRaise | runtimeFault | outsideProfile | window | callerFault
  deriving DecidableEq

structure Outcome where
  observed : Trace Value Stop String
  cursor : ReachedQuery.Cursor Sigma

def view (heap : Heap Sigma.scoped) (address : Addr) : Value :=
  match heap.deref address with
  | .ok (.root root) =>
    match heap[root]? with
    | some (.const (.atom name)) => .symbol name
    | some (.var _ none) => .free root
    | some (.app ..) =>
      match Mettapedia.Logic.LP.RuntimeTermAcyclic.check heap root with
      | .cycle _ => .rational root
      | _ => .other
    | _ => .other
  | _ => .other

abbrev Consumer := Value → ReachedQuery.Cursor Sigma → Option (ReachedQuery.Cursor Sigma)

def passive : Consumer := fun _ cursor => some cursor

def addOutput (text : String) (later : Outcome) : Outcome :=
  {later with observed := .effect text later.observed}

def atWindow : ReachedQuery.Flow Sigma Unit Outcome :=
  fun _ _ _ _ pause cursor => pause () cursor

def collect (fuel : Nat) (entered : Invocation Sigma) (session : Session Sigma)
    (consumer : Consumer) (localCatch once : Bool) : Outcome :=
  let source := MainlineGraphSource.offerDirect addOutput atWindow fuel entered
  let calls := if localCatch then withinPredicate ReachedQuery.Fault.isRaise source else source
  calls (fun result retry reached =>
    let seen := view result.memory.heap result.root
    let later : Outcome := if once then ⟨.done, reached⟩
      else match consumer seen reached with
      | none => ⟨.fault .callerFault, reached⟩
      | some next => retry next
    {later with observed := .answer seen later.observed})
    (fun cursor => ⟨.done, cursor⟩) (fun cursor => ⟨.done, cursor⟩)
    (fun fault cursor => ⟨.fault (if fault.isRaise then .languageRaise else .runtimeFault), cursor⟩)
    (fun _ cursor => ⟨.fault .window, cursor⟩) (.active session)

@[expose] def sourceWorld (program : SourceSignature.Program) (graph : Memory Sigma.scoped) : World Sigma :=
  ⟨Database.ofProgram program, graph, 1, []⟩

def execute (program : SourceSignature.Program) (request : Application Sigma) (consumer : Consumer := passive)
    (localCatch : Bool := true) (once : Bool := false) (fuel : Nat := 512) : Outcome :=
  let fallback := Outcome.mk (.fault .outsideProfile) (.closed ⟨sourceWorld program request.memory, request.memory.heap.size⟩)
  match move (Fault := Empty) encoding (fun _ name => callable (name == "p") [1])
    (fun scope _ slot => .at (scope + 1) ⟨"_", slot⟩) ⟨[.reduce request], 0⟩ with
  | .invoke entered _ =>
    match MainlineGraphSource.openDirect (sourceWorld program entered.memory) entered rfl with
    | .error _ => fallback
    | .ok session => collect fuel entered session consumer localCatch once
  | _ => fallback

def request (shared : Bool) : Application Sigma :=
  ⟨memory #[.const (.atom "p"), variableCell "X" 0,
    if shared then .var (.at 0 ⟨"Y", 1⟩) (some 1) else variableCell "Y" 1,
    .const .nil, cons 1 3, .const (.atom "marker")], 0, 4, 2⟩

def fact (input output : SourceSignature.Term) : SourceSignature.Clause :=
  ⟨SourceSignature.predicate "p" [input, output], .succeed, .ordinary, none⟩

def clause (input output : SourceSignature.Term) (body : SourceSignature.Goal) : SourceSignature.Clause :=
  {fact input output with body}

def aliasedProgram : SourceSignature.Program :=
  let a := SourceSignature.atom "a"
  let b := SourceSignature.atom "b"
  let c := SourceSignature.atom "c"
  [fact a b, fact c c, fact c c]

def endsOn (outcome : Outcome) (before : Memory Sigma.scoped) : Bool :=
  match outcome.cursor with
  | .closed reached => decide (reached.world.memory = before)
  | .active _ => false

theorem aliases_reject_conflicting_heads_but_keep_duplicate_occurrences :
    let original := request true
    let run := execute aliasedProgram original
    run.observed.answers = [.symbol "c", .symbol "c"] ∧ run.observed.terminalFault.isNone = true ∧
    endsOn run original.memory = true := by
  decide_cbv

theorem replacing_the_destination_with_a_free_copy_creates_a_wrong_answer :
    (execute aliasedProgram (request false)).observed.answers = [.symbol "b", .symbol "c", .symbol "c"] := by
  decide_cbv

def rationalRequest : Application Sigma :=
  ⟨memory #[.const (.atom "p"), .app ⟨"f", 1⟩ #[1], variableCell "Y" 0,
    .const .nil, cons 1 3], 0, 4, 2⟩

theorem a_source_clause_can_bind_the_output_to_the_original_rational_root :
    let x := SourceSignature.var "X" 0
    let run := execute [fact x x] rationalRequest
    run.observed.answers = [.rational 1] ∧ endsOn run rationalRequest.memory = true := by
  decide_cbv

def dbProgram : SourceSignature.Program :=
  let x := SourceSignature.var "X" 0
  [fact x (SourceSignature.atom "first"),
   clause x (SourceSignature.atom "second") (SourceSignature.call "marker" [])]

/-- Entering the continuation uses the actual registered source database
operations. The added marker is visible to a later nested call, but the
current predicate already owns its ordered word of clauses. -/
def markAndErase : Consumer := fun answer cursor =>
  if answer = .symbol "first" then
    match cursor with
    | .closed _ => none
    | .active session =>
      match applyDatabaseRequest session session.state (.assertz 5) with
      | .next inserted none =>
        match applyDatabaseRequest inserted inserted.state (.eraseRef 1) with
        | .next erased none => some (.active erased)
        | _ => none
      | _ => none
  else some cursor

def visible (outcome : Outcome) : List String :=
  match outcome.cursor with
  | .closed reached => reached.world.database.visibleClauses.map (fun entry => entry.2.head.symbol.name)
  | .active _ => []

set_option maxHeartbeats 650000 in
theorem a_retry_keeps_the_entered_clauses_and_reads_a_newer_database_in_its_body :
    let run := execute dbProgram (request false) markAndErase
    run.observed.answers = [.symbol "first", .symbol "second"] ∧
    run.observed.terminalFault.isNone = true ∧ visible run = ["p", "marker"] ∧
    (execute dbProgram (request false)).observed.answers = [.symbol "first"] := by
  decide_cbv

def globalProgram : SourceSignature.Program :=
  let x := SourceSignature.var "X" 0
  let y := SourceSignature.var "Y" 1
  let name := SourceSignature.atom "saved"
  [clause x y (.conj (SourceSignature.call "nb_setval" [name, SourceSignature.atom "kept"]) .fail),
   clause x y (SourceSignature.call "nb_getval" [name, y])]

def savedGlobal (outcome : Outcome) : Option Value :=
  match outcome.cursor with
  | .closed reached => (reached.world.globals.lookup (.atom "saved")).map (view reached.world.memory.heap)
  | .active _ => none

theorem an_effect_in_a_failing_clause_reaches_the_next_source_clause :
    let run := execute globalProgram (request false)
    run.observed.answers = [.symbol "kept"] ∧ run.observed.terminalFault.isNone = true ∧
    savedGlobal run = some (.symbol "kept") := by
  decide_cbv

def snapshotTail : FreeSpine Sigma :=
  ⟨memory #[variableCell "Tail" 0, variableCell "Output" 1, .const (.atom "saved"), .const (.atom "kept"),
      .const .nil, cons 2 4],
    [], 0, .at 0 ⟨"Tail", 0⟩, rfl⟩

def readsSaved : SourceSignature.Clause :=
  let y := SourceSignature.var "Out" 1
  ⟨SourceSignature.predicate "read_saved" [SourceSignature.var "In" 0, y],
    SourceSignature.call "nb_getval" [SourceSignature.atom "saved", y], .ordinary, none⟩

/-- The old tail resumes in the protected heap. The caller closes the
write's logical frame, then asks for a new length on the restored tail
and calls a different source predicate. -/
def retainedLength : Option (List Value × Bool) := do
  let writer : Invocation Sigma := ⟨3, "nb_setval", snapshotTail.memory, [2], 5⟩
  let .ok starting :=
    MainlineGraphSource.openDirect (sourceWorld [readsSaved] snapshotTail.memory) writer rfl | none
  let first := collect 10 writer starting passive false false
  let .closed closed := first.cursor | none
  let retained := closed.world
  let serial := retained.nextScope
  let stored := retained.globals.lookup (.atom "saved")
  let absentFromOld := stored.any (fun root => snapshotTail.memory.heap[root]?.isNone)
  let samePrefix := decide (retained.memory.heap.extract 0 snapshotTail.memory.heap.size = snapshotTail.memory.heap ∧
    retained.memory.trail = snapshotTail.memory.trail)
  let registry := fun name => callable (name == "read_saved") [1]
  let .free choice := MainlineReachedLength.prepare encoding.list registry "read_saved"
    retained.memory snapshotTail.tail | none
  let .invoke entered _ := move (Fault := Empty) encoding (fun _ => registry)
    (fun scope _ slot => .at scope ⟨"_", slot⟩) ⟨[.lengthChoice choice 1 1], serial⟩ | none
  let world := {retained with memory := entered.memory, nextScope := serial + 1}
  let .ok session := MainlineGraphSource.openDirect world entered rfl | none
  let next := collect 64 entered session passive true false
  return (next.observed.answers, absentFromOld && samePrefix && first.observed.terminalFault.isNone &&
    next.observed.terminalFault.isNone)

set_option maxHeartbeats 750000 in
theorem a_length_alternative_can_resume_beside_a_newly_retained_global :
    retainedLength = some ([.symbol "kept"], true) := by
  decide_cbv

def raisingProgram : SourceSignature.Program :=
  let x := SourceSignature.var "X" 0
  [fact x (SourceSignature.atom "first"),
   clause x (SourceSignature.atom "not-an-answer")
    (.conj (SourceSignature.call "format" [SourceSignature.atom "before raise", .const .nil])
      (.throw (SourceSignature.atom "failure"))),
   fact x (SourceSignature.atom "never")]

theorem an_earned_answer_and_output_survive_the_local_catch :
    let caught := execute raisingProgram (request false)
    let uncaught := execute raisingProgram (request false) passive false
    caught.observed.answers = [.symbol "first"] ∧ caught.observed.effects = ["before raise"] ∧
    caught.observed.terminalFault.isNone = true ∧ uncaught.observed.terminalFault = some .languageRaise := by
  decide_cbv

theorem first_answer_does_not_run_the_rest_of_the_source_predicate :
    let run := execute raisingProgram (request false) passive true true
    run.observed.answers = [.symbol "first"] ∧ run.observed.effects = [] ∧
    (match run.cursor with | .active _ => true | .closed _ => false) = true := by
  decide_cbv

theorem a_budget_stop_is_not_a_caught_source_exception :
    (execute raisingProgram (request false) passive true false 1).observed.terminalFault = some .window := by
  decide +kernel

def controlInvocation : Invocation Sigma :=
  ⟨0, "once", memory #[.const (.atom "true"), .app ⟨"once", 1⟩ #[0], .const .nil], [], 2⟩

/-- The ordinary root entry is not the general meta-call decoder. A
resolved control goal must use its decoded instruction instead. -/
theorem a_control_goal_is_not_its_ordinary_predicate_word :
    SourceRuntime.decodeCallable controlInvocation.memory.heap 1 [] =
      .ok [RuntimeControl.RuntimeGoal.once []] ∧
    SourceRuntime.decodeCallable controlInvocation.memory.heap 1 [] ≠
      .ok [.call (MainlineGraphSource.directCall controlInvocation)] := by
  have decoded : SourceRuntime.decodeCallable controlInvocation.memory.heap 1 [] =
      .ok [RuntimeControl.RuntimeGoal.once []] := by cbv
  refine ⟨decoded, ?_⟩
  rw [decoded]
  simp

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSourceControls

end
