module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public import Mettapedia.Tools.KernelReflexivity
import all Init.Data.Repr

/-!
# The logic in the text of Lean's kernel

The text of the kernel begins with the declarations of the logic. So a judgment of the logic is one of the kernel, and
an inference of the logic is one of the first inferences of the kernel's text.

* `logic`: the declarations of the logic in the text of the kernel.
* `logic_coded`: the logic is accepted, and its inferences in numbers are the first ones of `codes`.
* `fits_logic`: its inferences ask only for declared judgments and equations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open FamilyFormation (Reading readings)
open JudgmentsWithProofs (fits fitting)

theorem families_begin : families = logicFamilies ++ families.drop logicFamilies.length := by kernel_reflexivity

theorem extends_logic : Extends H K :=
  ParametricImports.included (families_begin ▸ List.subset_append_left _ _) distinct

/-- **The text of the kernel begins with the declarations of the logic.** -/
def logic : FamilyImports.Embedding extends_logic logicText text :=
  .beginning (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity)

/-- An inference of the logic in numbers, and whether it asks only for declared judgments and equations. -/
def logicCode (r : Reading logicText) : InferenceCode × Bool := (codeLogic formers logic r, fitting r)

/-- Whether the inferences of one portion have the codes that are written for them, and ask only for such judgments. -/
def logicPortion (k : Nat) : Bool :=
  codedFrom logicCode (0 + k * 5) ((((codes.take firstOwn).map (·, true)).drop (k * 5)).take 5)

kernel_checks logicPortions : logicPortion below 62

theorem logic_read : (readings logicText).isOk = true ∧
    (found logicText).map logicCode = (codes.take firstOwn).map (·, true) :=
  found_of_coded (by kernel_reflexivity) (codedFrom_portions 5 62 (by decide +kernel) logicPortions)

/-- **The logic is accepted, and the first of the `codes` are its inferences in numbers.** -/
theorem logic_coded : (readings logicText).isOk = true ∧
    (found logicText).map (codeLogic formers logic) = codes.take firstOwn := by
  refine ⟨logic_read.1, ?_⟩
  have first := congrArg (List.map Prod.fst) logic_read.2
  rw [List.map_map, List.map_map] at first
  exact first.trans (List.map_id _)

/-- **The inferences of the logic ask only for declared judgments and equations.** -/
theorem fits_logic : fits logicText = true := by
  refine fits_of_found logic_read.1 fun r mem => ?_
  have there := List.mem_map_of_mem (f := logicCode) mem
  rw [logic_read.2] at there
  obtain ⟨_, _, same⟩ := List.mem_map.mp there
  exact (congrArg Prod.snd same).symm

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
