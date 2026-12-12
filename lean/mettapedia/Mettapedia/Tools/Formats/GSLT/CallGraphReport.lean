module

public import Mettapedia.Tools.Formats.GSLT.GuestReplies
public import Mettapedia.GSLT.Control.LocalStrategyMust

/-! # Call graph reports and scoped call keys -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Certificate

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Tools.Formats.GSLT
open Control.LocalStrategy.Must
open EvaluationLocalWords (Program)
open PrivateCalls.Queries.Ordered.GuestDepth
  (ScopeView readNativeGraph subjectIn betaNames modeAt suffixAt verifyCallSort closeAt subjectIn_close)

abbrev Request := Call Pattern String String

def readEntry (p : Program) (scope : ScopeView) (depth : Nat) (mode sort : String) (raw : Pattern) :
    Except String Request := do
  let some index := TermGraph.taggedOrdinal "PcMode" mode | throw "call entry has no strategy ordinal"
  let name ← modeAt p index
  let subject ← subjectIn p scope depth raw
  verifyCallSort p sort subject
  return Call.entry p.interface name subject

/-- Decode a native call and its enclosing wire binder depth. -/
@[expose] def readKey (p : Program) (scope : ScopeView) (depth : Nat) (raw : Pattern) : Except String (Request × Nat) := do
  match raw with
  | .apply "PcCallEntry" [.apply mode [],.apply sort [],subject] =>
    return (← readEntry p scope depth mode sort subject,depth)
  | .apply "PcCallSuffix" [.apply slot [],rawSubject] =>
    let subject ← subjectIn p scope depth rawSubject
    let (mode,start) ← suffixAt p slot subject
    return (⟨mode,subject,(p.interface.word mode subject).drop start⟩,depth)
  | .apply "PcCallOpen" [.apply mode [],.apply sort [],.apply "PcBinder" [body]] =>
    unless (betaNames p).isSome do throw "binder entry in a first-order call graph"
    return (← readEntry p scope (depth+1) mode sort body,depth+1)
  | .apply "PcCallScope" [.apply "PcBinder" [body]] =>
    unless (betaNames p).isSome do throw "scoped key in a first-order call graph"
    readKey p scope (depth+1) body
  | _ => throw "expected a compiled call key"
termination_by sizeOf raw
decreasing_by simp_wf; omega

private theorem entry_close {p : Program} {outer depth : Nat} {mode sort : String} {raw : Pattern}
    {call : Request} (qualified : (betaNames p).isSome = true)
    (read : readEntry p (.indices (outer+1)) depth mode sort raw = .ok call) :
    readEntry p (.indices outer) (depth+1) mode sort (closeAt outer depth raw) = .ok call := by
  cases key : TermGraph.taggedOrdinal "PcMode" mode with
  | none => simp [readEntry,key] at read
  | some id =>
    cases chosen : modeAt p id with
    | error reason => simp [readEntry,key,chosen,bind,Except.bind] at read
    | ok resolved =>
      cases decoded : subjectIn p (.indices (outer+1)) depth raw with
      | error reason => simp [readEntry,key,chosen,decoded,bind,Except.bind] at read
      | ok subject =>
        have closed := subjectIn_close qualified decoded
        simpa only [readEntry,key,chosen,closed,decoded,bind,Except.bind] using read

/-- Moving an opened name into an enclosing binder preserves the decoded
call. The wire binder count increases exactly once. -/
theorem readKey_close {p : Program} (outer depth : Nat) (raw : Pattern) {call : Request} {atDepth : Nat}
    (qualified : (betaNames p).isSome = true)
    (read : readKey p (.indices (outer+1)) depth raw = .ok (call,atDepth)) :
    readKey p (.indices outer) (depth+1) (closeAt outer depth raw) = .ok (call,atDepth+1) := by
  generalize raw_eq : raw = key at read ⊢
  rw [readKey.eq_def] at read
  split at read
  next mode sort subject =>
    cases found : readEntry p (.indices (outer+1)) depth mode sort subject with
    | error reason => simp [found,bind,Except.bind] at read
    | ok req =>
      have closed := entry_close qualified found
      obtain ⟨rfl,rfl⟩ : req = call ∧ depth = atDepth := by
        simpa [found,bind,Except.bind,pure,Except.pure] using read
      simp [closeAt.eq_2,readKey.eq_def,closed,bind,Except.bind,pure,Except.pure]
  next register subject =>
    cases found : subjectIn p (.indices (outer+1)) depth subject with
    | error reason => simp [found,bind,Except.bind] at read
    | ok term =>
      have closed := subjectIn_close qualified found
      cases resumed : suffixAt p register term with
      | error reason => simp [found,resumed,bind,Except.bind] at read
      | ok pair =>
        obtain ⟨mode,phase⟩ := pair
        obtain ⟨rfl,rfl⟩ : (⟨mode,term,(p.interface.word mode term).drop phase⟩ : Request) = call ∧
            depth = atDepth := by simpa [found,resumed,bind,Except.bind,pure,Except.pure] using read
        simp [closeAt.eq_2,readKey.eq_def,closed,resumed,bind,Except.bind,pure,Except.pure]
  next mode sort body =>
    cases found : readEntry p (.indices (outer+1)) (depth+1) mode sort body with
    | error reason => simp [qualified,found,bind,Except.bind] at read
    | ok req =>
      have closed := entry_close qualified found
      obtain ⟨rfl,rfl⟩ : req = call ∧ depth+1 = atDepth := by
        simpa [qualified,found,bind,Except.bind,pure,Except.pure] using read
      simp [closeAt.eq_2,readKey.eq_def,qualified,closed,bind,Except.bind,pure,Except.pure]
  next body =>
    have inner : readKey p (.indices (outer+1)) (depth+1) body = .ok (call,atDepth) := by
      simpa [qualified,bind,Except.bind,pure,Except.pure] using read
    have closed := readKey_close outer (depth+1) body qualified inner
    have shape : closeAt outer depth (.apply "PcCallScope" [.apply "PcBinder" [body]]) =
        .apply "PcCallScope" [.apply "PcBinder" [closeAt outer (depth+1) body]] := by
      simp [closeAt.eq_2]
    rw [shape,readKey.eq_def]
    simpa [qualified,bind,Except.bind,pure,Except.pure] using closed
  next => contradiction
termination_by sizeOf raw
decreasing_by
  rw [raw_eq]
  simp_wf
  omega

/-- The envelope emitted for a dependency of an opened call preserves
the call observed inside the fresh scope. -/
theorem readKey_reabstract {p : Program} {outer atDepth : Nat} {raw : Pattern} {call : Request}
    (qualified : (betaNames p).isSome = true)
    (read : readKey p (.indices (outer+1)) 0 raw = .ok (call,atDepth)) :
    readKey p (.indices outer) 0 (.apply "PcCallScope" [.apply "PcBinder" [closeAt outer 0 raw]]) =
      .ok (call,atDepth+1) := by
  rw [readKey.eq_def]
  simpa [qualified,bind,Except.bind,pure,Except.pure] using readKey_close outer 0 raw qualified read

structure GraphRow where
  key : Pattern
  value : Bool
  links : List Pattern
  deriving DecidableEq, Repr

structure Graph where
  origin : Pattern
  rows : Array GraphRow
  work : Nat
  deriving DecidableEq, Repr

inductive Packet where
  | pending (work : Nat)
  | closed (graph : Graph)
  deriving DecidableEq, Repr

@[expose] def Packet.work : Packet → Nat
  | .pending work => work
  | .closed graph => graph.work

@[expose] def Packet.isClosed : Packet → Bool
  | .pending _ => false
  | .closed _ => true

protected structure WireRow where
  id : Nat
  key : Pattern
  value : Bool
  links : List Nat
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Certificate (WireRow)

protected def readRow (read : Json → Except String Pattern) (raw : Json) : Except String WireRow := do
  let [identifier,ref,mark,links] := (← raw.getArr?).toList | throw "expected a native call row"
  let id ← identifier.getNat?
  unless ref.getNat?.toOption == some id do throw "native call row has a different term identity"
  return ⟨id,← read ref,← mark.getBool?,← (← links.getArr?).toList.mapM Json.getNat?⟩
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Certificate (readRow)

protected def readClosed (origin rawRows dag : Json) (work : Nat) : Except String Graph := do
  let read ← readNativeGraph dag
  let raw ← (← rawRows.getArr?).mapM (readRow read)
  unless (raw.toList.map WireRow.id).Nodup do throw "call graph repeats a wire identifier"
  let find := fun id => do
    let some row := raw.find? (fun row => row.id == id) | throw s!"call graph refers to an absent row {id}"
    return row.key
  let start ← find (← origin.getNat?)
  let rows ← raw.mapM fun row => return ⟨row.key,row.value,← row.links.mapM find⟩
  return ⟨start,rows,work⟩
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Certificate (readClosed)

inductive NativeReply where
  | packet (observation : Packet)
  | storageUnavailable (work : Nat)
  | sourceUnavailable (work : Nat)
  | stale (work : Nat)

/-- Decode handles in graph order, or read the work at a storage failure.
Only a completed graph supplies evidence for a decisive verdict. -/
def readReply (packet : Json) : Except String NativeReply := do
  match (← packet.getArr?).toList with
  | [.str "closed",origin,rows,dag,work] => return .packet (.closed (← readClosed origin rows dag (← work.getNat?)))
  | [.str "pending",spent] => return .packet (.pending (← spent.getNat?))
  | [.str "unavailable",spent,.str "call graph storage"] => return .storageUnavailable (← spent.getNat?)
  | [.str "unavailable",spent,.str "call graph source"] => return .sourceUnavailable (← spent.getNat?)
  | [.str "stale",spent,.str "call graph source"] => return .stale (← spent.getNat?)
  | _ => throw "expected a closed, pending, stale or unavailable call graph reply"

def readPacket (packet : Json) : Except String Packet := do
  match ← readReply packet with
  | .packet observation => return observation
  | .storageUnavailable work => throw s!"call graph storage unavailable after {work} units"
  | .sourceUnavailable work => throw s!"call graph source unavailable after {work} units"
  | .stale work => throw s!"call graph source is stale after {work} units"

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Must.Certificate
