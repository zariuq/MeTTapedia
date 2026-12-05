import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionCostControls

/-! Price compact moves without enumerating their copies. Where a unit
script is supplied, independently execute that script and compare its
endpoints, including the cost of any cancelling work. -/
namespace MoveCostVectors
open Lean
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open ProjectionMoveCost (Op run cost)
open Mettapedia.Algorithms.Compression.CompactDag
open NativeProviderContracts.ProjectionMove (Projection bagHash readSyncedRows)

abbrev Form := ProjectionMerge.Form Nat
structure Writer where
  kind : String
  atom : Nat
  deriving FromJson
structure Detour where
  writes : List Writer
  legal : Bool
  total : Nat
  deriving FromJson
structure Move where
  name : String
  old : Form
  target : Form
  visits : Nat
  adds : Nat
  removes : Nat
  insPrice : List (Nat × Nat)
  delPrice : List (Nat × Nat)
  total : Nat
  competitor : Option Detour
  deriving FromJson
structure Refusal where
  name : String
  old : List Nat
  logical : List Nat
  writes : List Writer
  deny : Writer
  corrupt : List Nat
  usable : Bool
  backing : List Nat
  ledger : Nat
  deriving FromJson
structure Copy where
  name : String
  nodes : List (Option (List Nat))
  root : Nat
  dest : Nat
  path : List Nat
  ancestors : Option (List Nat)
  appended : Option (List Nat)
  attempts : Option Nat
  deriving FromJson
structure Demand where
  key : Option Nat
  scanOverhead : Nat
  indexOverhead : Nat
  deriving FromJson
structure Stage where
  atoms : List Nat
  form : Form
  demands : List Demand
  prepareCost : Nat
  visitCost : Nat
  deriving FromJson
structure Choice where
  name : String
  initial : Form
  stages : List Stage
  direct : Nat
  prepared : Nat
  selectedSavings : Nat
  setupAndMoves : Nat
  deriving FromJson
structure Suite where
  version : Nat
  moves : List Move
  refusals : List Refusal
  copies : List Copy
  choices : List Choice
  deriving FromJson

def parse (w : Writer) : Except String (Op Nat) := match w.kind with
  | "add" => pure (.add w.atom) | "remove" => pure (.remove w.atom) | _ => throw "unrecognized write"

def weights (xs : List (Nat × Nat)) : Except String (Nat → Nat) := do
  unless (xs.map Prod.fst).Nodup do throw "duplicate tariff key"
  return fun a => (xs.lookup a).getD 1

def formOK (xs : Form) := decide (xs.Pairwise fun a b => a.1 < b.1) && xs.all (fun r => r.2 > 0)

def move (m : Move) : Except String Bool := do
  unless formOK m.old && formOK m.target do throw "expected sorted positive populations"
  let add ← weights m.insPrice
  let remove ← weights m.delPrice
  let rows := ProjectionMerge.align m.old m.target
  let nadd := ProjectionVisitCost.price (fun _ => 1) (fun _ => 0) rows
  let ndel := ProjectionVisitCost.price (fun _ => 0) (fun _ => 1) rows
  unless (rows.length,nadd,ndel,ProjectionVisitCost.price add remove rows) ==
      (m.visits,m.adds,m.removes,m.total) do return false
  if let some d := m.competitor then
    let ops ← d.writes.mapM parse
    let actual := run (ProjectionMerge.contents m.old) ops
    let desired := ProjectionMerge.contents m.target
    unless decide (actual = some desired) == d.legal && cost add remove ops == d.total do return false
    unless run (ProjectionMerge.contents m.old) (ProjectionMergeOptimal.expand rows) == some desired do return false
  return true

def refusal (v : Refusal) : Except String Bool := do
  let ops ← v.writes.mapM parse
  let deny ← parse v.deny
  unless run (v.old : Multiset Nat) ops == some (v.logical : Multiset Nat) do throw "requested transition is not the stated logical target"
  let writer : CheckedProjectionVisit.Writer Nat := fun xs op =>
    if op == deny then (false,v.corrupt) else ProjectionCostControls.yes xs op
  let p : Projection Nat := ⟨v.old,bagHash id v.old,true⟩
  let final := CheckedProjectionVisit.applyMany id writer p ops
  return final.valid == v.usable && final.ledgerHash == v.ledger && final.published == v.backing &&
    decide ((readSyncedRows final v.logical).Perm v.logical)

def copy (v : Copy) : Except String Bool := do
  let h : Heap := v.nodes.map (fun | none => Record.leaf [] | some kids => Record.node [] kids)
  unless (unfoldRecords h []).isSome do throw "not a chronological heap"
  unless AddressedCopyTariff.ancestors h v.root v.path == v.ancestors do return false
  match copy? h v.root v.path v.dest,v.appended,v.attempts with
  | none,none,none => return true
  | some (out,_),some want,some n =>
    let extra := out.drop h.length
    let (tab,k) := Containment.appendAll (Containment.build h) extra
    return (out.take h.length == h) && (extra.map (fun r => (Containment.ports r).length)) == want && k == n && tab == Containment.build out
  | _,_,_ => return false

def stage (v : Stage) : Except String (ProjectionProbeTradeoff.Batch Nat Nat 2) := do
  unless formOK v.form do throw "bad target form"
  let base := v.atoms.zipIdx.map Prod.swap
  if eq : (base.map Prod.snd : Multiset Nat) = ProjectionMerge.contents v.form then
    let ps ← v.demands.mapM fun q => do
      let k ← q.key.mapM fun x => do
        if h : x < 2 then return (⟨x,h⟩ : Fin 2) else throw "bad bucket"
      return (⟨RoundPrefixView.empty,k,fun _ => 5,fun _ => 5,q.scanOverhead,q.indexOverhead⟩ : RoundPrefixCost.Probe Nat Nat 2)
    return ⟨base,v.form,eq,ps,v.prepareCost,v.visitCost⟩
  else throw "entry occurrences disagree with counted form"

def choice (v : Choice) : Except String Bool := do
  unless formOK v.initial do throw "bad input form"
  let bs ← v.stages.mapM stage
  let key := fun a : Nat => some (⟨a%2,Nat.mod_lt _ (by decide)⟩ : Fin 2)
  let w := fun _ : Nat => 1
  return ProjectionProbeTradeoff.direct bs == v.direct &&
    ProjectionProbeTradeoff.projectionCost key w w v.initial bs == v.prepared &&
    ProjectionProbeTradeoff.preparation w w v.initial bs == v.setupAndMoves &&
    (bs.map (ProjectionProbeTradeoff.saved key)).sum == v.selectedSavings

end MoveCostVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a projection-cost fixture")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let s ← IO.ofExcept (Lean.fromJson? (α := MoveCostVectors.Suite) json)
  if s.version != 1 || s.moves.isEmpty || s.refusals.isEmpty || s.copies.isEmpty || s.choices.isEmpty then
    throw (IO.userError "unsupported or empty projection-cost fixture")
  for m in s.moves do unless ← IO.ofExcept (MoveCostVectors.move m) do throw (IO.userError s!"move: {m.name}")
  for v in s.refusals do unless ← IO.ofExcept (MoveCostVectors.refusal v) do throw (IO.userError s!"refusal: {v.name}")
  for v in s.copies do unless ← IO.ofExcept (MoveCostVectors.copy v) do throw (IO.userError s!"copy: {v.name}")
  for v in s.choices do unless ← IO.ofExcept (MoveCostVectors.choice v) do throw (IO.userError s!"workload: {v.name}")
  IO.println s!"{s.moves.length+s.refusals.length+s.copies.length+s.choices.length} projection-cost vectors passed"
