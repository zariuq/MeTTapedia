import Mettapedia.Tools.Formats.SaturatedModels.FileChars
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EquationReading

/-!
# The translated problem, read by the kernel

The text is the clocked problem of the universal machine after translation into unit equations. The
kernel checks that it is the printed form of `equationEntries`, character by character.

`equation_file`: its models are exactly the models of `Equations` with different truth values; it has
models; in none of them are pairing and `sep` computable; and every model of it is, with the same
carrier and functions, a model of the problem that was given to the prover as clauses.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

namespace Mettapedia.Validation.SaturatedModels.ClockedEquations

def equationText : List Char :=
  file_chars% "../../../../../metta/saturated_models/recognizable_saturation/unit_equations/problems/universal.p"

theorem equations_checked : equationCheck machine ⟨true, true, true⟩ equationText = true := by
  decide +kernel

theorem equation_file : ∃ P : List Entry, parse equationText = some P ∧
    (∀ M : Interp, M.satisfies P ↔
      Equations machine ⟨true, true, true⟩ M.algebra ∧ M.algebra.ff ≠ M.algebra.tt) ∧
    (∃ M : Interp, M.satisfies P) ∧
    (∀ M : Interp, M.satisfies P → ∀ [Primcodable M.algebra.D],
      ¬ (Computable₂ M.algebra.p ∧ Computable M.algebra.sep)) ∧
    ∀ M : Interp, M.satisfies P → Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Models M.algebra.horn := by
  refine ⟨_, equations_read_of_check equations_checked, fun M => satisfies_equations_iff M _ _, ?_,
    ?_, ?_⟩
  · obtain ⟨A, hA, hne⟩ := exists_algebra machine_deterministic ⟨true, true, true⟩
    exact ⟨ofAlgebra A, (satisfies_equations_iff _ _ _).mpr
      (by rw [algebra_ofAlgebra]; exact ⟨hA, hne⟩)⟩
  · intro M hM _ hc
    obtain ⟨h, hne⟩ := (satisfies_equations_iff M _ _).mp hM
    exact hne (h.collapse machine_not_separable hc.1 hc.2)
  · intro M hM
    obtain ⟨h, hne⟩ := (satisfies_equations_iff M _ _).mp hM
    exact (models_iff _).mpr (h.theory hne)

#print axioms equations_checked
#print axioms equation_file

end Mettapedia.Validation.SaturatedModels.ClockedEquations
