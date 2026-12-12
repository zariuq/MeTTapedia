import Mettapedia.Languages.Lean.ModuleManifest.BuildFrontier
import Mettapedia.Languages.Lean.ModuleManifest.BuildSchedule
import Lean.Data.Json

/-! Check an invalidation cut or an earliest reader schedule for an indexed
dependency graph. The producer supplies the edges observed in the build. -/

open Lean
open Mettapedia.Languages.Lean.ModuleManifest
open Mettapedia.Languages.Lean.ModuleManifest.BuildFrontier

private structure Packet where
  inputs : Array (Array Nat)
  mismatches : Array Bool
  ranks : Array (Option Nat)
  deriving FromJson

private structure SchedulePacket where
  readers : Array String
  inputs : Array (Array Nat)
  waves : Array Nat
  deriving FromJson

private def parseInputs (raw : Array (Array Nat)) : Except String (Fin raw.size → List (Fin raw.size)) := do
  unless raw.all (fun inputs => inputs.all fun input => decide (input < raw.size)) do
    throw "dependency index outside the graph"
  return fun target => raw[target.val]'target.isLt |>.toList |>.filterMap fun index =>
    if valid : index < raw.size then some ⟨index, valid⟩ else none

private def validate (packet : Packet) : Except String Nat := do
  let n := packet.inputs.size
  let inputs ← parseInputs packet.inputs
  if mismatchSize : packet.mismatches.size = n then
    if rankSize : packet.ranks.size = n then
      let mismatches (target : Fin n) := packet.mismatches[target.val]'(by
        rw [mismatchSize]; exact target.isLt)
      let ranks (target : Fin n) := packet.ranks[target.val]'(by
        rw [rankSize]; exact target.isLt)
      unless RankedCut.check inputs mismatches ranks do
        throw "invalid dependency cut"
      return packet.ranks.foldl (fun count rank => count + (if rank.isSome then 1 else 0)) 0
    else throw "rank vector has the wrong length"
  else throw "mismatch vector has the wrong length"

private def validateSchedule (packet : SchedulePacket) : Except String Unit := do
  let n := packet.inputs.size
  unless packet.readers.size == n do
    throw "reader vector has the wrong length"
  unless decide packet.readers.toList.Nodup do
    throw "duplicate reader name"
  let inputs ← parseInputs packet.inputs
  if waveSize : packet.waves.size = n then
    let wave (target : Fin n) := packet.waves[target.val]'(by
      rw [waveSize]; exact target.isLt)
    unless BuildSchedule.check inputs wave do
      throw "invalid earliest reader schedule"
  else throw "wave vector has the wrong length"

def main : List String → IO Unit
  | ["--reader-schedule", file] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let packet : SchedulePacket ← IO.ofExcept (fromJson? json)
    IO.ofExcept (validateSchedule packet)
    IO.println s!"Checked an earliest schedule for {packet.inputs.size} readers"
  | [file] => do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let packet : Packet ← IO.ofExcept (fromJson? json)
    let invalidated ← IO.ofExcept (validate packet)
    IO.println s!"Checked {packet.inputs.size} targets, {invalidated} invalidated"
  | _ => throw (IO.userError "expected a dependency cut JSON file")
