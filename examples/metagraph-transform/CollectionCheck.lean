import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SetMemberEdits
import Mettapedia.Languages.ProcessCalculi.RhoCalculus.DirectBagControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRoundFiring
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundBagConfluence

/-! Run the occurrence and schedule vectors. The order of *members* in
a residual bag is ignored; the number of copies of each residual is not. -/
namespace CollectionVectors
open Lean
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Languages.ProcessCalculi.RhoCalculus

structure Selection where
  name : String
  input : List String
  take : List String
  residuals : List (List String)
  deriving FromJson
structure Lookup where
  name : String
  kind : String
  input : List String
  member : Option String
  index : Option Nat
  found : List String
  deriving FromJson
structure SetEdit where
  name : String
  input : List String
  old : String
  newMember : String
  physicalSites : Nat
  expected : Option (List String)
  deriving FromJson
structure Comm where
  name : String
  input : List String
  outputs : List (List String)
  deriving FromJson
structure Rule where
  take : List String
  make : List String
  deriving FromJson
structure Rank where
  atom : String
  cost : Nat
  deriving FromJson
structure Program where
  name : String
  rules : List Rule
  ranks : List Rank := []
  decreasing : Bool
  accepted : Bool
  deriving FromJson
structure Schedule where
  name : String
  live : List Nat
  order : List Nat
  final : Option (List Nat)
  allOrders : Bool
  deriving FromJson
structure Suite where
  version : Nat
  selections : List Selection
  lookups : List Lookup
  setEdits : List SetEdit
  comms : List Comm
  programs : List Program
  schedules : List Schedule
  deriving FromJson

def sameBags [DecidableEq α] (actual expected : List (List α)) : Bool :=
  decide (actual.map Multiset.ofList |>.Perm (expected.map Multiset.ofList))

def selected (v : Selection) : Bool :=
  let hits := (CollectionMembers.search v.take.length v.input).filterMap fun (vs,r) =>
    if vs = v.take then some r else none
  sameBags hits v.residuals

def lookup (v : Lookup) : Except String Bool := do
  let k ← match v.kind with
    | "bag" => pure CollType.hashBag | "set" => pure .hashSet | "sequence" => pure .vec
    | _ => throw s!"unknown collection kind {v.kind}"
  let sym (s : String) := Pattern.apply s []
  let sel ← match v.member,v.index with
    | some a,none => pure (CollectionRoutes.Selector.member (sym a))
    | none,some i => pure (.field i)
    | _,_ => throw "specify a member or an index, not both"
  let root := canon (.apply "host" [.collection k (v.input.map sym) none])
  let hits := CollectionRoutes.scan root [.field 0,sel]
  let values ← hits.mapM fun path => do
    let some (.apply s []) := subtermAt root path | throw "lookup did not reach a symbol"
    pure s
  return decide (values.Perm v.found)

def setEdit (v : SetEdit) : Bool :=
  let sym (s : String) := Pattern.apply s []
  let raw := v.input.map sym
  let root : Pattern := .collection .hashSet raw none
  let addresses := CollectionRoutes.scan root [.member (sym v.old)]
  let actual := (SetMemberEdits.edit raw (sym v.old) (sym v.newMember)).map List.toFinset
  addresses.length == v.physicalSites && actual == v.expected.map (fun xs => (xs.map sym).toFinset)

def process : String → Except String Pattern
  | "send" => pure DirectBagControls.send_
  | "receive" => pure DirectBagControls.receive
  | "foreign" => pure DirectBagControls.waiting
  | "payload" => pure DirectBagControls.payload
  | s => throw s!"unknown process {s}"

def communication (v : Comm) : Except String Bool := do
  let xs ← v.input.mapM process
  let ys ← v.outputs.mapM (List.mapM process)
  return sameBags (BagMemberCommunication.outcomes xs) ys

def critical (v : Program) : Except String Bool := do
  unless (v.ranks.map Rank.atom).Nodup do throw "ambiguous atom rank"
  let w (a : String) := ((v.ranks.find? fun r => r.atom == a).map Rank.cost).getD 1
  let rs := v.rules.map fun r => (r.take,r.make)
  return GroundBagConfluence.decreasesBy w rs == v.decreasing && GroundBagConfluence.checkBy w rs == v.accepted

def scheduling (v : Schedule) : Except String Bool := do
  if !(v.live ++ v.order).all (· < 3) || !v.order.Nodup || !v.live.Nodup then
    throw "expected distinct event identities in 0..2"
  if v.final.any (fun xs => !xs.Nodup || !xs.all (· < 3)) then throw "invalid final occurrence identities"
  let start := v.live.toFinset
  return JointRound.run JointRound.exampleStep start v.order == v.final.map List.toFinset &&
    JointRound.check JointRound.exampleStep start v.order.toFinset == v.allOrders

def check (s : Suite) : Except String Nat := do
  if s.version != 1 || [s.selections.length,s.lookups.length,s.setEdits.length,s.comms.length,s.programs.length,s.schedules.length].contains 0 then
    throw "unsupported or incomplete collection suite"
  for v in s.selections do unless selected v do throw s!"selection: {v.name}"
  for v in s.lookups do unless ← lookup v do throw s!"lookup: {v.name}"
  for v in s.setEdits do unless setEdit v do throw s!"set edit: {v.name}"
  for v in s.comms do unless ← communication v do throw s!"COMM: {v.name}"
  for v in s.programs do unless ← critical v do throw s!"critical pairs: {v.name}"
  for v in s.schedules do unless ← scheduling v do throw s!"schedule: {v.name}"
  return s.selections.length+s.lookups.length+s.setEdits.length+s.comms.length+s.programs.length+s.schedules.length
end CollectionVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one collection vector file")
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let suite ← IO.ofExcept (Lean.fromJson? (α := CollectionVectors.Suite) data)
  let n ← IO.ofExcept (CollectionVectors.check suite)
  IO.println s!"{n} collection and firing vectors passed"
