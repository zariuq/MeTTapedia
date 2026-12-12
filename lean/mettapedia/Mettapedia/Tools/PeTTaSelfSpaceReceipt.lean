module

public import Mettapedia.Languages.MeTTa.PeTTa.Streaming

/-!
# Source proposals for PeTTa self-space receipts

The runner proposes literal states for a closed example that uses only the
self space. It does not certify anything. The emitted Lean source certifies
each complete state transition independently, including the functional store.
A proposed state that substitutes the wrong function fails that check.
-/

set_option autoImplicit false

namespace Mettapedia.Tools.PeTTaSelfSpaceReceipt

open Mettapedia.Languages.MeTTa.PeTTa

local instance : Repr Effects.State where
  reprPrec state _ :=
    "{ core := " ++ reprStr state.core ++ ", next := " ++ toString state.next ++
    ", spaces := (fun _ => " ++ reprStr state.namedEmpty ++ "), cells := (fun _ => none)" ++
    ", namedSpaces := []" ++ ", namedEmpty := " ++ reprStr state.namedEmpty ++ " }"

deriving instance Repr for SpaceSemantics.Equation
deriving instance Repr for Streaming.World
deriving instance Repr for Streaming.Frame
deriving instance Repr for Streaming.Task
deriving instance Repr for Streaming.Job
deriving instance Repr for Streaming.State

private def stateLine (index : Nat) (state : Streaming.State) : Except String String := do
  if state.world.state.next != 0 || !state.world.state.namedSpaces.isEmpty then
    throw "receipt state used an allocated or named space"
  let literal := String.intercalate " " ((reprStr state).splitOn "\n")
  return s!"private def receiptState{index} : Streaming.State := {literal}"

/-- Produce a self-space receipt candidate for an isolated namespace. The checking
   namespace supplies `receiptRegistry`, `receiptView` and the PeTTa receipt imports. -/
public def propose (registry : SpaceSemantics.Program) (initial : Streaming.State) (fuel : Nat) :
    Except String String := do
  let mut lines := #[← stateLine 0 initial]
  let mut state := initial
  let mut steps := 0
  let mut halted := false
  for _ in [:fuel] do
    match Streaming.step registry state with
    | none =>
        halted := true
        lines := lines.push s!"private theorem receiptHalt : Streaming.step receiptRegistry receiptState{steps} = none := rfl"
        break
    | some next =>
        lines := lines.push (← stateLine (steps + 1) next)
        lines := lines.push s!"private theorem receiptHop{steps} : Streaming.step receiptRegistry receiptState{steps} = some receiptState{steps+1} := rfl"
        state := next
        steps := steps + 1
  lines := lines.push s!"private def receiptFinal : Streaming.State := receiptState{steps}"
  lines := lines.push s!"private def receiptWord{steps} : List (List Atom × Option Unifying.Answer) := []"
  let constructors := "Mettapedia.Machines.BoundedDeterministicRun.Receipt"
  let tail := if halted then constructors ++ ".stop receiptHalt" else s!"{constructors}.zero receiptState{steps}"
  lines := lines.push s!"private theorem receiptCertificate{steps} : CutReceipt receiptRegistry receiptView {fuel-steps} receiptState{steps} receiptFinal receiptWord{steps} := {tail}"
  for offset in [:steps] do
    let i := steps - 1 - offset
    lines := lines.push s!"private def receiptWord{i} : List (List Atom × Option Unifying.Answer) := streamCut receiptView receiptState{i} receiptState{i+1} ++ receiptWord{i+1}"
    lines := lines.push s!"private theorem receiptCertificate{i} : CutReceipt receiptRegistry receiptView {fuel-i} receiptState{i} receiptFinal receiptWord{i} := {constructors}.step receiptHop{i} receiptCertificate{i+1}"
  return String.intercalate "\n" lines.toList ++ "\n"

end Mettapedia.Tools.PeTTaSelfSpaceReceipt
