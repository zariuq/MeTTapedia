import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEditFrontier
import Lean.Data.Json

/-! Exercise the real fact-store stage, scalar-cache repair and forward
postings against independent per-depth answers. -/
open Lean
open Mettapedia.GSLT.Causality.ResourceInteraction
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits

structure Parts where
  kept : Nat
  lost : Nat
  gained : Nat
  deriving FromJson, Inhabited
def Parts.change (p : Parts) : Change Nat := ⟨p.kept,p.lost,p.gained⟩

structure Clause where
  reads : List Nat
  makes : List Nat
  weight : Parts
  deriving FromJson
structure Cell where
  parts : Parts
  marked : Bool
  deriving FromJson
structure Sample where
  name : String
  seeds : Array Parts
  rules : List Clause
  stages : List (List Cell)
  deriving FromJson

private def sys : System Nat where
  Site := Unit
  Instance := fun _ => Clause
  consume _ := 0
  read c := c.reads
  produce c := c.makes

def check (q : Sample) : IO Unit := do
  let keys := List.range q.seeds.size
  unless !keys.isEmpty && !q.stages.isEmpty && q.rules.all
      (fun c => (c.makes++c.reads).all (· < q.seeds.size)) do
    throw (IO.userError s!"{q.name}: invalid atom universe or empty test")
  let bag := q.rules.map (fun c => (⟨(),c⟩ : sys.Entry))
  let seed := fun key => q.seeds[key]!.change
  let weight := fun (e : sys.Entry) => e.2.weight.change
  let edits := (keys.filter (fun k => Repair.changed (seed k))).toFinset
  let edges := Repair.Frontier.arcs sys bag weight
  let base := edits ∪ Repair.Frontier.changedHeads sys bag weight
  let cache := sys.kStage bag (Change.total false ∘ seed) (Change.total false ∘ weight)
  for (n,expected) in q.stages.zipIdx.map Prod.swap do
    unless expected.length == keys.length do throw (IO.userError s!"{q.name}: incomplete stage")
    let m1 := fun _ : Nat => (0 : Fin 1)
    let m7 := fun a : Nat => (⟨a%7,Nat.mod_lt _ (by decide)⟩ : Fin 7)
    let f1 := Repair.Frontier.propagate m1 (Repair.Frontier.prepare m1 edges) base n
    let f7 := Repair.Frontier.propagate m7 (Repair.Frontier.prepare m7 edges) base n
    for (r,cell) in keys.zip expected do
      let actual := Repair.repair sys bag seed weight cache n r
      unless actual == cell.parts.change && actual == sys.kStage bag seed weight n r &&
          Repair.dirty sys bag seed weight n r == cell.marked &&
          decide (r ∈ f1) == cell.marked && decide (r ∈ f7) == cell.marked do
        throw (IO.userError s!"{q.name}: disagreement at stage {n}, atom {r}")

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected finite edit histories")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let cases ← IO.ofExcept (fromJson? (α := List Sample) json)
  for c in cases do check c
  IO.println s!"{cases.length} programs agree at every supplied cell and depth"
