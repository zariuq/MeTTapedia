module

public import Mettapedia.Tools.Formats.GSLT.CallGraphReport
public import Mettapedia.GSLT.Compilation.EvaluationLocalCallMust

/-! # Check the emitted all-path call graph

Wire identifiers and closed lexical keys identify native table entries.
Check their source readings against the finite return table and every
outgoing obligation. A decisive verdict then concerns the authored
entry and its refocused machine.
-/
@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Certificate

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy.Must
open EvaluationLocalWords (Program)
open Mettapedia.Machines.Refocusing
open InevitableObservation (Inevitable)
open PrefixVerdicts (Verdict)

def ReturnsOnAllRuns (p : Program) (mode : String) (start : Pattern) : Prop :=
  Inevitable (move p.interface) (returned fun _ => True)
    (.search (.eval start.eraseBinderMetadata
      (.nil : Control.LocalStrategy.Stack Pattern String String Witness mode mode)))

inductive Report (p : Program) (mode : String) (start : Pattern) (allowance : Nat) where
  | pending (work : Nat) (within : work ≤ allowance)
  | decided (work : Nat) (within : work ≤ allowance) (returns : Bool)
      (correct : returns = true ↔ ReturnsOnAllRuns p mode start)

def Report.verdict {p mode start allowance} : Report p mode start allowance → Verdict
  | .pending .. => .pending
  | .decided _ _ returns _ => if returns then .yes else .no

theorem Report.yes_sound {p mode start allowance} (report : Report p mode start allowance)
    (yes : report.verdict = .yes) : ReturnsOnAllRuns p mode start := by
  cases report with
  | pending => contradiction
  | decided _ _ returns correct =>
    cases returns with
    | false => contradiction
    | true => exact correct.mp rfl

theorem Report.no_sound {p mode start allowance} (report : Report p mode start allowance)
    (no : report.verdict = .no) : ¬ ReturnsOnAllRuns p mode start := by
  cases report with
  | pending => contradiction
  | decided _ _ returns correct =>
    cases returns with
    | false => exact fun run => Bool.false_ne_true (correct.mpr run)
    | true => contradiction

protected def checkClosed (p : Program) (mode : String) (start : Pattern) (allowance : Nat)
    (graph : Graph) : Except String (Report p mode start allowance) := do
  if within : graph.work ≤ allowance then
    unless (graph.rows.toList.map GraphRow.key).Nodup do throw "call graph repeats a wire key"
    let rows ← graph.rows.mapM fun row => return (row,← readKey p .outer 0 row.key)
    let find := fun key => do
      let some i := rows.findFinIdx? (fun row => row.1.key == key) | throw "call graph key has no row"
      return i
    let root ← find graph.origin
    let source := fun (i : Fin rows.size) => rows[i].2.1
    unless rows[root].2.2 == 0 do throw "call graph origin is inside a binder"
    if input : source root = Call.entry p.interface mode start.eraseBinderMetadata then
      let links ← rows.mapM fun row => return (← row.1.links.mapM find).toFinset
      let edges := fun (i : Fin rows.size) => links[i.val]?.getD ∅
      let marked := Finset.univ.filter fun (i : Fin rows.size) => rows[i].1.value
      let checked ← EvaluationLocalCallMust.checkGraph p.interface source edges marked
      let returns := decide (root ∈ FiniteMustQuery.winning edges marked)
      have correct : returns = true ↔ ReturnsOnAllRuns p mode start := by
        change decide (root ∈ FiniteMustQuery.winning edges marked) = true ↔ _
        rw [decide_eq_true_eq,checked.down.winning_iff p.interface source,input,call_entry_iff]
        rfl
      return .decided graph.work within returns correct
    else throw "call graph answers a different authored entry"
  else throw "call graph exceeds the native work allowance"
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Certificate (checkClosed)

def checkPacket (p : Program) (mode : String) (start : Pattern) (allowance : Nat) (packet : Packet) :
    Except String (Report p mode start allowance) := do
  unless (p.catalogue.lookup mode).isSome do throw "unknown selected strategy"
  match packet with
  | .closed graph => checkClosed p mode start allowance graph
  | .pending work =>
    if within : work ≤ allowance then return .pending work within
    else throw "pending query exceeds the native work allowance"

/-- Certify a graph packet against the selected source. Pending carries
the charged work and no terminal decision. -/
def check (p : Program) (mode : String) (start : Pattern) (allowance : Nat) (packet : Json) :
    Except String (Report p mode start allowance) := do
  checkPacket p mode start allowance (← readPacket packet)

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Certificate
