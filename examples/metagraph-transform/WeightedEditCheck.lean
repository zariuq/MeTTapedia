import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEditStages
import Lean.Data.Json

/-! Read an occurrence inventory and compare its classified witnesses with
fresh selection in each of the two bags and in their common part. -/
open Lean
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedMembers

structure Occ where
  label : String
  weight : Nat
  old : Bool
  new : Bool
  deriving FromJson, Inhabited

structure Query where
  name : String
  atoms : Array Occ
  takes : List String
  reads : List String
  expected : List Nat
  deriving FromJson

def checkQuery (q : Query) : IO Unit := do
  let s : Multiset Nat := (List.range q.atoms.size : List Nat)
  let atId := fun i : Nat => q.atoms[i]!
  let label := fun i => (atId i).label
  let w := fun i => (atId i).weight
  let tagged := fun i => tag (atId i).old (atId i).new (w i)
  let c := contribution label tagged s q.takes q.reads
  let result := [c.kept,c.lost,c.gained]
  let fresh := fun (allow : Occ → Bool) =>
    takeFold label w (fun r => (q.reads.map (supply label w r)).prod) q.takes
      (s.filter (fun i => allow (atId i) = true))
  unless result == q.expected && c.kept == fresh (fun x => x.old && x.new) &&
      Change.total false c == fresh Occ.old && Change.total true c == fresh Occ.new do
    throw (IO.userError s!"{q.name}: expected {q.expected}, got {result}")

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a weighted edits fixture")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let cases ← IO.ofExcept (fromJson? (α := List Query) json)
  for q in cases do checkQuery q
  IO.println s!"{cases.length} weighted edits agree with fresh selection"
