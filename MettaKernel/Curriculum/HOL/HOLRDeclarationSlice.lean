import Mettapedia.Logic.TierZero.DeclarationSlice
import Lean.Data.Json.FromToJson.Basic

open Mettapedia.Logic.TierZero.DeclarationSlice

structure MarkTrace where
  edges : List (List Nat)
  retain : List Nat
  root : List Nat
  kept : List Nat
  supported : List Nat
deriving Lean.FromJson

private def checkTrace (t : MarkTrace) : Bool := Id.run do
  let mut rows : Array Row := #[]
  for edges in t.edges do
    let logical := (edges.filter (fun e => e % 2 == 1)).map (· / 2)
    let context := (edges.filter (fun e => e % 2 == 0)).map (· / 2)
    rows := rows.push ⟨logical, context⟩
  let retain := t.retain.toFinset
  let root := t.root.toFinset
  if t.root.length != 1 || t.retain.any (· ≥ rows.size) then return false
  return check rows.toList retain root t.kept.toFinset t.supported.toFinset &&
    decide (t.kept.Pairwise (· < ·)) && decide (t.supported.Pairwise (· < ·))

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected dependency traces")
  for path in paths do
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let trace ← IO.ofExcept (Lean.fromJson? (α := MarkTrace) json)
    IO.println (if checkTrace trace then "accept" else "refuse")
