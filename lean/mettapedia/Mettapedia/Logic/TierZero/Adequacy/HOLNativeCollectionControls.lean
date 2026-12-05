import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection

/-! Observations of a managed HOL worker. The two variables are `p` and `q`.
First the client holds `TRANS(r,r)` and a pending ASSUME frame owns `q`.
Then the frame returns `ASSUME q` into a flat register and the client drops
`TRANS`. Clearing the register removes the last root. The payload labels come
from TYPE_NODE, TERM_NODE and PORTS. Segment starts are the prefix lengths
of the ordered PORTS replies. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection.WorkerControls

private def boolean (start : Nat) : Row String := ⟨some "TYPE_NODE APP 626f6f6c", start⟩
private def p (start : Nat) : Row String := ⟨some "TERM_NODE VAR 70 1", start⟩
private def q (start : Nat) : Row String := ⟨some "TERM_NODE VAR 71 1", start⟩
private def op (name : String) (start : Nat) : Row String := ⟨some name, start⟩
private def vacant (start : Nat) : Row String := ⟨none, start⟩
private def keeps (ids : List Nat) (id : Nat) := decide (id ∈ ids)

private def issued : Table String :=
  ⟨[boolean 0, p 0, q 0, op "ASSUME" 0, op "REFL" 1, op "TRANS" 2], [3,2,5,5]⟩
private def externalAndFrame : Table String :=
  ⟨[boolean 0, p 0, q 0, vacant 0, op "REFL" 0, op "TRANS" 1], [2,5,5]⟩
private def returnedFrame : Table String :=
  ⟨externalAndFrame.rows ++ [op "ASSUME" 3], externalAndFrame.ports ++ [3]⟩
private def registerOnly : Table String :=
  ⟨[boolean 0, vacant 0, q 0, vacant 0, vacant 0, vacant 0, op "ASSUME" 0], [3]⟩
private def unrooted : Table String := ⟨List.replicate 7 (vacant 0), []⟩

theorem worker_three_sweeps :
    collect (keeps [1,2,3,5,6]) issued = externalAndFrame ∧
    collect (keeps [1,3,7]) returnedFrame = registerOnly ∧
    collect (keeps []) registerOnly = unrooted := by decide

theorem worker_counts :
    issued.ports.length - externalAndFrame.ports.length = 1 ∧
    returnedFrame.ports.length - registerOnly.ports.length = 3 ∧
    registerOnly.ports.length - unrooted.ports.length = 1 := by decide

theorem omitted_parent_disagrees :
    collect (keeps [1,2,3,6]) issued ≠ externalAndFrame ∧
    externalAndFrame.resolve 6 = some ("TRANS",[5,5]) ∧
    externalAndFrame.resolve 4 = none := by decide

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCollection.WorkerControls
