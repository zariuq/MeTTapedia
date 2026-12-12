module

public import Mettapedia.Validation.GSLT.ScopedEvaluation.CallScheduleJournal
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Invariants
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.Publication
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.Publication

/-! Tie a replayed native call schedule to an ordered evaluation query. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Journal

open Lean (Json)
open PrivateCalls.Schedule
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control.AuthoredEvaluation (AnswerDemand)
open PrivateCalls.Queries.Ordered.Publication (Observation nextDepth readReport)
open EvaluationLocalWords (Program)

/-- Remove the immediate guest allowance from a compiled evaluation key.
The scoped form also supplies the initial binder depth. -/
protected def sameSubject (key : Key) (depth : Nat) : Option Key := do
  let integer := 2 ^ 31 + depth
  match key.arguments with
  | [fuel,sort,subject] =>
    if fuel = integer then some {key with arguments := [sort,subject]} else none
  | [scope,fuel,sort,subject] =>
    if scope = 2 ^ 31 ∧ fuel = integer then some {key with arguments := [scope,sort,subject]} else none
  | _ => none
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Journal (sameSubject)

structure Depths {p mode start demand limit}
    (answer : PrivateCalls.Queries.Ordered.Publication.Checked p mode start demand limit) (top : List Finished) : Prop where
  count : top.length = nextDepth answer.checkpoint + (if answer.interrupted.isSome then 1 else 0)
  outcomes : top.map (·.closed) =
    List.replicate (nextDepth answer.checkpoint) true ++ (if answer.interrupted.isSome then [false] else [])

protected def checkDepths {p mode start demand limit}
    (answer : PrivateCalls.Queries.Ordered.Publication.Checked p mode start demand limit)
    (top : List Finished) (observed : Observation) : Except String (PLift (Depths answer top)) := do
  let count := nextDepth answer.checkpoint
  let extra := if answer.interrupted.isSome then 1 else 0
  if length : top.length = count + extra then
    if outcomes : top.map (·.closed) = List.replicate count true ++
        (if answer.interrupted.isSome then [false] else []) then
      let subject := top.head?.bind fun run => sameSubject run.root.key 0
      for (run,index) in top.zipIdx do
        unless subject.isSome && sameSubject run.root.key index == subject do
          throw "outer table does not match the subject and disposition of its guest depth"
      if let some saved := answer.checkpoint then
        let some run := top[saved.1]? | throw "missing last completed activation table"
        let some completed := observed.completed | throw "missing last completed depth"
        unless run.work == completed.work && run.root.answers.length == completed.replies.length do
          throw "last completed depth does not match its scheduler checkpoint"
      if answer.interrupted.isSome then
        let some run := top[count]? | throw "missing interrupted activation table"
        let some interrupted := observed.interrupted | throw "missing interrupted depth"
        unless run.work == answer.work && run.root.answers.length == interrupted.replies.length do
          throw "interrupted depth does not match its scheduler checkpoint"
      return ⟨⟨length,outcomes⟩⟩
    else throw "outer table has the wrong completion status for its guest depth"
  else throw "outer tables disagree with the ordered query depths"
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Journal (checkDepths)

protected theorem initialJournal {limit work : Nat} {raw : Json} {journal : Journal limit work}
    (read : readJournal limit work raw = .ok journal) : journal.prior = 0 ∧ journal.inheritedCut = false := by
  unfold readJournal at read
  cases decoded : readEvents raw with
  | error reason => simp [decoded, bind, Except.bind] at read
  | ok trace =>
      simp only [decoded, bind, Except.bind] at read
      unfold checkJournal at read
      split at read
      · split at read
        · cases read
        · split at read
          · cases read
            exact ⟨rfl,rfl⟩
          · cases read
      · cases read
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Journal (initialJournal)

structure Checked (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) where
  answer : PrivateCalls.Queries.Ordered.Publication.Checked p mode start demand limit
  schedule : Journal limit answer.work
  startsAtZero : schedule.prior = 0
  startsUncut : schedule.inheritedCut = false
  depths : Depths answer (State.outermostReceipts schedule.state)

@[expose] def Checked.state {p mode start demand limit} (checked : Checked p mode start demand limit) : State :=
  checked.schedule.state

theorem Checked.interrupted_table {p mode start demand limit} (checked : Checked p mode start demand limit)
    (cut : checked.answer.interrupted.isSome = true) :
    ∃ run ∈ checked.state.finished, run.closed = false := by
  have observed : false ∈ (State.outermostReceipts checked.schedule.state).map (·.closed) := by
    rw [checked.depths.outcomes]
    simp [cut]
  obtain ⟨run,outer,closed⟩ := List.mem_map.mp observed
  exact ⟨run,List.mem_reverse.mp (List.mem_filter.mp outer).1,closed⟩

def verify (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) (wire : Json) :
    Except String (Checked p mode start demand limit) := do
  let [report,rawEvents] := (← wire.getArr?).toList | throw "expected an ordered report and its scheduler journal"
  let observed ← readReport p report
  let answer ← PrivateCalls.Queries.Ordered.Publication.check p mode start demand limit observed
  match resolved : readJournal limit answer.work rawEvents with
  | .error reason => throw reason
  | .ok schedule =>
    let ⟨depths⟩ ← checkDepths answer (State.outermostReceipts schedule.state) observed
    have initial := initialJournal resolved
    return ⟨answer,schedule,initial.1,initial.2,depths⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.Journal
