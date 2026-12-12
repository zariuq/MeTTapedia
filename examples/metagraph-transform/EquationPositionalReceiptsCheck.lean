import Lean.Data.Json
import Mettapedia.GSLT.Dynamics.PositionalRemovalTransport

/-! # Check ordered equation origins through actual positional publications

Input is the native probe's transcript, not authority to write a space.
Only a completely recorded edit path supports historical transport.
Fresh lookup and retained historical values are checked separately. -/

set_option autoImplicit false

namespace EquationPositionalReceiptsCheck

open Lean
open Mettapedia.GSLT.Dynamics.PositionalRemovalTransport

structure Publication where
  kind : String
  «instance» : Nat
  before : Nat
  after : Nat
  positions : List (Option Nat)
  values : List Nat
  inventory : List Nat
  deriving FromJson

structure Trace where
  «case» : String
  wide : Bool
  exact : Bool
  «instance» : Nat
  entryRevision : Nat
  rank : Nat
  equation : Nat
  entry : List Nat
  edits : List Publication
  fresh : List Nat
  pinned : Nat
  reachedRevision : Nat
  deriving FromJson

inductive Verdict where
  | retained (rank : Nat)
  | retired
  | uncovered
  deriving DecidableEq, Repr

private def require (condition : Bool) (detail : String) : Except String Unit :=
  if condition then .ok () else .error detail

private def publication (before : List Nat) (r : Publication) : Except String (Option (Edit Nat)) := do
  require (r.positions.length == r.values.length && !r.values.isEmpty) "receipt arity"
  let event ← match r.kind with
    | "remove" =>
      match r.positions.mapM id with
      | none => pure none
      | some positions => do
          require (positions.mapM (before[·]?) == some r.values) "positions do not name taken atoms"
          pure (some (.remove positions))
    | "append" =>
      if r.positions.all Option.isNone then pure (some (.append r.values))
      else throw "append receipt has take coordinates"
    | _ => throw "unknown publication kind"
  if let some applied := event then
    require (applied.apply before == some r.inventory) "record does not realize the observed publication"
  return event

private def certified (t : Trace) : Except String Verdict := do
  let mut stamp := t.entryRevision
  let mut atoms := t.entry
  let mut edits : List (Edit Nat) := []
  for r in t.edits do
    unless r.instance == t.instance && r.before == stamp && r.before < r.after do
      return .uncovered
    let some event ← publication atoms r | return .uncovered
    atoms := r.inventory
    stamp := r.after
    edits := event :: edits
  unless stamp == t.reachedRevision do return .uncovered
  match follow edits.reverse t.rank with
  | some rank =>
      require (atoms[rank]? == some t.equation && t.fresh.contains rank) "transported source is not live"
      return .retained rank
  | none => return .retired

private def check (t : Trace) : Except String (List Nat × Verdict) := do
  require (t.entry[t.rank]? == some t.equation && t.pinned == t.rank) "wrong selected or pinned rank"
  let last := (t.edits.getLast?.map (·.inventory)).getD t.entry
  let visible := last.zipIdx.filterMap fun (v,i) => if v == t.equation then some i else none
  require (t.fresh == visible && t.fresh.length == 2) "fresh lookup lost a duplicate or changed order"
  let expected ← match t.case with
    | "keep" => pure (.retained 1)
    | "recreate" => pure .retired
    | "unknown" | "gap" => pure .uncovered
    | _ => throw "unexpected fixture case"
  let seen ← certified t
  require (seen == expected) s!"expected {repr expected}, saw {repr seen}"
  return (last,seen)

private def decode (line : String) : Except String Trace := do
  fromJson? (← Json.parse line)

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut seen : List (Trace × List Nat) := []
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let t ← IO.ofExcept (decode line)
    let (endAtoms,_) ← IO.ofExcept (check t)
    seen := (t,endAtoms) :: seen
  IO.ofExcept (require (seen.length == 16) "must exercise four histories on all four layouts")
  for wide in [false,true] do
    for exact in [false,true] do
      let group := seen.filter fun (t,_) => t.wide == wide && t.exact == exact
      let [keep] := group.filter (fun (t,_) => t.case == "keep")
        | throw (IO.userError "missing unique keep history")
      let [recreate] := group.filter (fun (t,_) => t.case == "recreate")
        | throw (IO.userError "missing unique recreation history")
      let [gap] := group.filter (fun (t,_) => t.case == "gap")
        | throw (IO.userError "missing unique gap history")
      IO.ofExcept (require ((group.filter fun (t,_) => t.case == "unknown").length == 1 &&
        keep.1.entry == recreate.1.entry && keep.2 == recreate.2 && keep.2 == gap.2)
        "not an equal-endpoint control")
  IO.println "16 native histories: retained, retired, opaque and unrecorded edits; fresh and pinned views agree with their own scopes"

end EquationPositionalReceiptsCheck

def main : IO Unit := EquationPositionalReceiptsCheck.main
