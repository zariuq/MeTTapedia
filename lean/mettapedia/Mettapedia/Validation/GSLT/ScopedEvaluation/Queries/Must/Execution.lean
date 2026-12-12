module

public import Mettapedia.Machines.IndexedWorklist
import Mettapedia.Validation.GSLT.ScopedEvaluation.ClauseSchedule
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.TableRunner
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Must.Certificate
public import Mettapedia.Tools.Formats.GSLT.CallKeyScope

import all Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.TableRunner

/-! # Execute the emitted all-path graph queries

The compiled seed supplies the first key. Each compiled link query adds a
row and queues newly seen keys in publication order. Every query uses the
same charged interpreter, including isolated closed-miss probes. Compare
native packets by their structural keys after reading out native handles.
-/
@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Execution

open Mettapedia.Machines.IndexedWorklist (extend)
open Lean (Json)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open PrivateCalls.Execution.TableRunner (Program Run Stored LiveM)
open PrivateCalls.Queries.Must.Certificate (Graph GraphRow Packet Report)
open PrivateCalls.Execution.Operands (Operand)
open PrivateCalls.Execution.ClauseSchedule (Verified)
open PrivateCalls.Execution.Clauses (modeName)
open PrivateCalls.Schedule (Event Finished State)
open PrivateCalls.Execution.TableRunner (makeKey query probe execute)

variable {limit : Nat}

def request (program : Program) (mode : Nat) (args : List Operand) :
    LiveM limit {} (Option (List (List Operand))) := do
  let key ← makeKey mode args.length args
  let handles ← query program (probe program) key
  if (← get).tape.schedule.denied then return none
  return some (← handles.mapM PrivateCalls.Execution.TableRunner.reply)

def readLinks (key : Pattern) (replies : List (List Operand)) : Except String GraphRow := do
  let mut value := false
  let mut links := []
  for answer in replies do
    match answer with
    | [.term (.apply "PcAccept" []), .term _] => value := true
    | [.term (.apply "PcNeed" []), .term target] =>
      links := PrivateCalls.Queries.Must.ScopeStrengthening.dropVacuousScopes target :: links
    | _ => throw "compiled link query returned an invalid answer"
  if value && !links.isEmpty then throw "compiled call has both a value and a dependency"
  return ⟨key,value,links.reverse⟩

def visit (program : Program) (linksMode : Nat) (withDepth : Bool) (start : Pattern) :
    Nat → Array Pattern → Array GraphRow → LiveM limit {} Packet
  | 0,_,_ => throw "call graph exceeded the number of possible charged queries"
  | fuel+1,known,rows => do
    let some key := known[rows.size]? | return .closed ⟨start,rows,(← get).tape.work⟩
    let args : List Operand := if withDepth then [.natural 0,.term key] else [.term key]
    let some answers ← request program linksMode args | return .pending (← get).tape.work
    let row ← readLinks key answers
    visit program linksMode withDepth start fuel (extend known row.links) (rows.push row)

/-- Read the compiled seed and link modes from the verified artifact.
The finite interpreter uses the same work allowance across all tables. -/
def run {schedule : String} (p : EvaluationLocalWords.Program) (paper : PrivateCalls.Compile.Artifact)
    (artifact : Verified paper.paper schedule) (sort : String) (subject : Pattern) (limit : Nat) :
    Except String (Packet × Run limit {}) := do
  let program ← Program.fromVerified artifact
  let (ordinal,raw) ← PrivateCalls.Compile.inputWire p.presentation paper sort subject
  if limit == 0 then execute program (pure (.pending 0))
  else
    let seed ← Program.mode program "must-seed"
    let links ← Program.mode program "must-links"
    let some seedSpec := program.modes[seed]? | throw "compiled graph has no seed mode"
    let some linksSpec := program.modes[links]? | throw "compiled graph has no link mode"
    unless seedSpec.inputs == 2 && seedSpec.outputs == 1 && linksSpec.outputs == 2 &&
        (linksSpec.inputs == 1 || linksSpec.inputs == 2) do
      throw "compiled call graph has an invalid mode layout"
    let drive : LiveM limit {} Packet := do
      let some answers ← request program seed [.term (.apply s!"PcSort{ordinal}" []),.term raw]
        | return .pending (← get).tape.work
      let [[.term start]] := answers | throw "compiled graph seed must return one call key"
      visit program links (linksSpec.inputs == 2) start (limit+1) #[start] #[]
    execute program drive

structure Matched (p : EvaluationLocalWords.Program) (mode sort : String) (subject : Pattern) (limit : Nat)
    (paper : PrivateCalls.Compile.Artifact) {schedule : String} (artifact : Verified paper.paper schedule)
    (native : Packet) where
  execution : Run limit {}
  executed : run p paper artifact sort subject limit = .ok (native,execution)
  sameWork : native.work = execution.machine.tape.work
  closedClock : native.isClosed = true → execution.machine.tape.schedule.denied = false
  source : Report p mode subject limit
  checked : PrivateCalls.Queries.Must.Certificate.checkPacket p mode subject limit native = .ok source

/-- Recompute the native packet from the certified compiled bodies and
check its source meaning. The packet comparison includes charged work. -/
def check {schedule : String} (p : EvaluationLocalWords.Program) (mode : String)
    (paper : PrivateCalls.Compile.Artifact) (artifact : Verified paper.paper schedule)
    (sort : String) (subject : Pattern) (limit : Nat) (wire : Json) :
    Except String (Σ native : Packet, Matched p mode sort subject limit paper artifact native) := do
  let native ← PrivateCalls.Queries.Must.Certificate.readPacket wire
  match executed : run p paper artifact sort subject limit with
  | .error reason => throw reason
  | .ok (computed,execution) =>
    if same : computed = native then
      if clock : native.work = execution.machine.tape.work then
        if clear : native.isClosed = true → execution.machine.tape.schedule.denied = false then
          match checked : PrivateCalls.Queries.Must.Certificate.checkPacket p mode subject limit native with
          | .error reason => throw reason
          | .ok report => return ⟨native,⟨execution,by simpa only [same] using executed,clock,clear,report,checked⟩⟩
        else throw "closed call graph has a denied tick in its replay"
      else throw "native graph work differs from the compiled-body clock"
    else throw "native graph differs from its compiled-body replay"

/-- A completed graph's verified transcript has an exact replay budget.
Draining the last table is already part of that transcript. -/
theorem Matched.replay_budget_iff {p : EvaluationLocalWords.Program} {mode sort : String}
    {subject : Pattern} {limit : Nat} {paper : PrivateCalls.Compile.Artifact} {schedule : String}
    {artifact : Verified paper.paper schedule} {native : Packet}
    (matched : Matched p mode sort subject limit paper artifact native) (closed : native.isClosed = true)
    (budget : Nat) :
    PrivateCalls.Schedule.replay budget matched.execution.machine.tape.events.toList =
      .ok matched.execution.machine.tape.schedule ↔ native.work ≤ budget := by
  let tape := matched.execution.machine.tape
  have charged : Event.work tape.events.toList = native.work :=
    tape.exactWork.trans matched.sameWork.symm
  constructor
  · intro replayed
    have within := PrivateCalls.Schedule.replayFrom_work_le (Nat.zero_le budget) replayed
    change 0 + Event.work tape.events.toList ≤ budget at within
    simpa only [Nat.zero_add,charged] using within
  · intro enough
    have paid := PrivateCalls.Schedule.replayFrom_no_denied_tick
      (Nat.zero_le limit) tape.replayed (matched.closedClock closed)
    have room : 0 + Event.work tape.events.toList ≤ budget := by
      rw [Nat.zero_add,charged]
      exact enough
    exact PrivateCalls.Schedule.replayFrom_with_work paid room tape.replayed

def queryCharge (table : Finished) : Nat := table.work - table.table.prior

def checkMode (execution : Run limit {}) (table : Finished) (expected : String) : Except String Unit := do
  let some mode := execution.program.modes[table.root.key.mode]? | throw "outer receipt has an unknown mode"
  unless modeName mode.name == modeName expected do throw "outer receipt has a different mode"

def seedResult (execution : Run limit {}) (table : Finished) : Except String Pattern := do
  checkMode execution table "must-seed"
  let [handle] := table.root.answers | throw "seed receipt did not return one key"
  let some (.reply [.term key]) := execution.machine.pool.lookup handle | throw "seed receipt has no key payload"
  return key

def menuKey (execution : Run limit {}) (table : Finished) : Except String Pattern := do
  checkMode execution table "must-links"
  let args ← table.root.key.arguments.mapM fun handle => do
    let some (.operand operand) := execution.machine.pool.lookup handle | throw "menu receipt has an unreadable argument"
    return operand
  match args with
  | [.term key] | [.natural 0,.term key] => return key
  | _ => throw "menu receipt has a different argument layout"

/-- The successful seed and each visited row have their own outer-table
receipt. The charge of a receipt includes nested probes on its clock. -/
structure ClosedWork (graph : Graph) (execution : Run limit {}) where
  seed : Finished
  menus : List Finished
  receipts : State.outermostReceipts execution.machine.tape.schedule = seed :: menus
  closed : ∀ table ∈ seed :: menus, table.closed = true
  origin : seedResult execution seed = .ok graph.origin
  visited : menus.mapM (menuKey execution) = .ok (graph.rows.toList.map GraphRow.key)
  count : menus.length = graph.rows.size
  total : graph.work = queryCharge seed + (menus.map queryCharge).sum

def Matched.closedWork {p : EvaluationLocalWords.Program} {mode sort : String}
    {subject : Pattern} {limit : Nat} {paper : PrivateCalls.Compile.Artifact} {schedule : String}
    {artifact : Verified paper.paper schedule} {graph : Graph}
    (matched : Matched p mode sort subject limit paper artifact (.closed graph)) :
    Except String (ClosedWork graph matched.execution) := do
  let tape := matched.execution.machine.tape
  match receipts : State.outermostReceipts tape.schedule with
  | [] => throw "closed graph has no seed receipt"
  | seed :: menus =>
    if count : menus.length = graph.rows.size then
      if total : graph.work = queryCharge seed + (menus.map queryCharge).sum then
        if origin : seedResult matched.execution seed = .ok graph.origin then
          if visited : menus.mapM (menuKey matched.execution) = .ok (graph.rows.toList.map GraphRow.key) then
            have closed (table : Finished) (appears : table ∈ seed :: menus) : table.closed = true := by
              rw [← receipts,State.outermostReceipts,List.mem_filter,List.mem_reverse] at appears
              exact PrivateCalls.Schedule.replay_closed_tables tape.replayed (matched.closedClock rfl) table appears.1
            return ⟨seed,menus,receipts,closed,origin,visited,count,total⟩
          else throw "menu receipts have different call keys or order from the graph rows"
        else throw "seed receipt has a different graph origin"
      else throw "outer-table work does not sum to the closed graph's charge"
    else throw "closed graph must have one menu receipt per row"

theorem ClosedWork.work_le {graph : Graph} {execution : Run limit {}} (charge : ClosedWork graph execution)
    {seedCap menuCap : Nat} (seed : queryCharge charge.seed ≤ seedCap)
    (menus : ∀ table ∈ charge.menus, queryCharge table ≤ menuCap) :
    graph.work ≤ seedCap + graph.rows.size * menuCap := by
  have sum_le (tables : List Finished) (bounded : ∀ table ∈ tables, queryCharge table ≤ menuCap) :
      (tables.map queryCharge).sum ≤ tables.length * menuCap := by
    induction tables with
    | nil => simp
    | cons table rest ih =>
      have head := bounded table List.mem_cons_self
      have tail := ih fun row inRest => bounded row (List.mem_cons_of_mem _ inRest)
      simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add head tail
  rw [charge.total,← charge.count]
  exact Nat.add_le_add seed (sum_le charge.menus menus)

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Execution
