import Mettapedia.Languages.Lean.ModuleManifest.BuildFrontier
import Lean.Data.Json

/-! Check the invalidated set for an indexed dependency graph. The producer
identifies each input mismatch using the selected artifact observer. -/

open Lean
open Mettapedia.Languages.Lean.ModuleManifest.BuildFrontier

private structure Packet where
  inputs : Array (Array Nat)
  mismatches : Array Bool
  ranks : Array (Option Nat)
  deriving FromJson

private def validate (packet : Packet) : Except String Nat := do
  let n := packet.inputs.size
  unless packet.inputs.all (fun inputs => inputs.all fun input => decide (input < n)) do
    throw "dependency index outside the graph"
  if mismatchSize : packet.mismatches.size = n then
    if rankSize : packet.ranks.size = n then
      let inputs (target : Fin n) := packet.inputs[target.val]'target.isLt |>.toList |>.filterMap fun index =>
        if valid : index < n then some (⟨index, valid⟩ : Fin n) else none
      let mismatches (target : Fin n) := packet.mismatches[target.val]'(by
        rw [mismatchSize]; exact target.isLt)
      let ranks (target : Fin n) := packet.ranks[target.val]'(by
        rw [rankSize]; exact target.isLt)
      unless RankedCut.check inputs mismatches ranks do
        throw "invalid dependency cut"
      return packet.ranks.foldl (fun count rank => count + (if rank.isSome then 1 else 0)) 0
    else throw "rank vector has the wrong length"
  else throw "mismatch vector has the wrong length"

def main : List String → IO Unit
  | [file] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let packet : Packet ← IO.ofExcept (fromJson? json)
    let invalidated ← IO.ofExcept (validate packet)
    IO.println s!"Checked {packet.inputs.size} targets, {invalidated} invalidated"
  | _ => throw (IO.userError "expected a dependency cut JSON file")
