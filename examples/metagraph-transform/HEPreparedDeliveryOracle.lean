import Mettapedia.Machines.NativeCallAcceptance
import Lean.Data.Json

/-!
Portable histories for a prepared stream with an equal pair followed by a
distinct occurrence. Native tests run the same accept/decline schedules
without running Lean. The choice of whether to continue asking after a
complete stream cannot create extra returns.
-/

set_option autoImplicit false

open Lean
open Mettapedia.Machines.NativeCallReturn
open Mettapedia.Machines.NativeCallAcceptance

private def reference : Owner String Unit Unit Nat :=
  ⟨⟨.frontier .completed #["d", "d", "z"], 0, 0⟩, none, 0, 0⟩

private def word (item : Returned String Unit Unit Nat) : String :=
  match item.2 with
  | .value .completed payload => payload
  | _ => "?"

private def caseWord (mask : Nat) : Json :=
  let choices := (List.range 6).map (fun i => mask.testBit i)
  let chronology := choices.flatMap
    (fun take => [Request.offer, .settle (if take then .accept else .decline)])
  let (accepted, owner) := run chronology reference
  Json.mkObj [("mask", toJson mask), ("issued", toJson owner.issued),
    ("accepted", toJson owner.accepted), ("pending", toJson owner.pending.isSome),
    ("closed", toJson ((remaining owner).1.isEmpty && (remaining owner).2 == .complete)),
    ("answers", toJson (accepted.map word))]

def main : IO Unit := do
  IO.println (Json.arr ((List.range 64).map caseWord).toArray).compress
