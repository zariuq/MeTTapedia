module

import Mettapedia.Machines.BoundedDeterministicRun.Receipt

/-! Positive and negative controls for exact checkpoint composition. -/

set_option autoImplicit false

namespace Mettapedia.Machines.BoundedDeterministicRun.ReceiptControls

private def countdown : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

private def readBefore (before _ : Nat) : List Nat := [before]
private def readCopy (_ _ : Nat) : List Nat := [1]

private theorem first : Receipt countdown readBefore 1 2 1 [2] := .step rfl (.zero 1)
private theorem last : Receipt countdown readBefore 4 1 0 [1] := .step rfl (.stop rfl)

example : Receipt countdown readBefore 5 2 0 [2, 1] := first.append last

example : Receipt countdown readCopy 5 2 0 [1, 1] := .step rfl (.step rfl (.stop rfl))

example : ¬ Receipt countdown readBefore 5 2 0 [1, 2] := by
  intro forged
  have different : (2 : Nat) = 1 := congrArg (fun p => p.2.headD 0) forged.exact
  exact (by decide : (2 : Nat) ≠ 1) different

example : ¬ Receipt countdown readCopy 5 2 0 [1] := by
  intro forged
  have different : (2 : Nat) = 1 := congrArg (fun p => p.2.length) forged.exact
  exact (by decide : (2 : Nat) ≠ 1) different

example : ¬ Receipt countdown readBefore 5 2 1 [2, 1] := by
  intro forged
  have different : (0 : Nat) = 1 := congrArg Prod.fst forged.exact
  exact Nat.zero_ne_one different

end Mettapedia.Machines.BoundedDeterministicRun.ReceiptControls
