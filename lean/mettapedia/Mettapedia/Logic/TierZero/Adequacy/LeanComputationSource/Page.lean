module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Portions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public import Mettapedia.Tools.KernelReflexivity
import all Init.Data.Repr

/-!
# Lean's kernel page in numbers

The text of `LeanComputationSource.Text` has the logic of Lean, a computing kernel, and what the further judgments of
the kernel mean. Its inferences are written there in numbers. This file checks them.

* `text_coded`: **the text is accepted, and the written inferences in numbers are its inferences.**

So a statement about all inferences of the text can be read off from the written ones, by computation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open FamilyFormation (readings)

/-- Whether the inferences of one portion have the codes that are written for them. -/
def portion (k : Nat) : Bool := codedFrom (d := text) (clauseOf formers) (0 + k * 5) ((codes.drop (k * 5)).take 5)

kernel_checks portions : portion below 232

/-- **The text is accepted, and `codes` are its inferences in numbers.** -/
theorem text_coded : (readings text).isOk = true ∧ (found text).map (clauseOf formers) = codes :=
  found_of_coded (by kernel_reflexivity) (codedFrom_portions 5 232 (by decide +kernel) portions)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
