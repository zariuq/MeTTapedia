module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoPairingCriterion
public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoRoundControls

import all Mettapedia.GSLT.Compilation.Hosting.Soup.RhoPairingCriterion
import all Mettapedia.GSLT.Compilation.Hosting.Soup.RhoRoundControls
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Controls for the channel pairing criterion

A forwarding process runs its received process, a discarding one returns
zero. A live payload is an output process and an empty payload is zero.
The classification uses the actual semantic contracta, not these two labels. -/
namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment.Pairings
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open CanonicalReactionControls (channel zero body payload rule input_prime output_prime)
open RhoOccurrenceAlignment.Controls (discardZero)

def specimen (n forward live : ℕ) : Family n where
  rc := fun _ => channel
  sc := fun _ => channel
  body := fun i => if forward.testBit i.val then body else zero
  payload := fun j => if live.testBit j.val then payload else zero
  receives i := by split <;> first | exact input_prime | exact discardZero.inputPrime
  sends j := by split <;> first | exact output_prime | exact discardZero.outputPrime
  channels _ _ := rfl

theorem harmless : accept (specimen 2 3 1) = true := by decide +kernel
theorem different_partners : accept (specimen 2 1 1) = false := by decide +kernel
theorem empty_round : accept (specimen 0 0 0) = true := rfl

/-- Under a mere presence observation a third receiver can mask a local
difference. Rejecting that rectangle is not a necessary reason to reject
the whole-program observation; the cancellation hypothesis matters. -/
def signal (i j : Fin 3) : Bool := i == 2 || (i == 0 && j == 0)

theorem presence_masks_exchange :
    (∀ p : Equiv.Perm (Fin 3), ∃ i, signal i (p i) = true) ∧
    (signal 0 0 || signal 1 1) ≠ (signal 0 1 || signal 1 0) := by
  exact ⟨fun _ => ⟨2,rfl⟩,by decide⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment.Pairings

end
