module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.MachineGeneral
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralLifting
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.SelectionLifting

/-!
# Finished runs of the universal machine without selection

For every order of the calculus, the data instances of a clause list that imply the clocked theory have no
computable model (`noComputableModel_machine_of` in `MachineGeneral`), hence neither have all its instances. So, with the library's
non-ground Knuth–Bendix order and without selection, **no finite set of clauses with variables whose data
instances imply the clocked theory is saturated in the non-ground calculus without containing the empty
clause** (`no_run_kbo_machine`): the statement about the prover's own notion of a finished run, for this
order and this selection, with nothing argued. **With a selection that picks a negative literal in every
clause that has one**, the same holds for Horn clauses, saturated in the non-ground calculus with that
selection (`no_run_negative_machine`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

/-- **No run on the universal machine with a Knuth–Bendix order and without selection finishes**: no
finite set of clauses with variables whose data instances imply the clocked theory is saturated in the
non-ground calculus with the library's Knuth–Bendix order (any positive weights, any precedence) without
containing the empty clause. -/
theorem no_run_kbo_machine (κ : KBOParams sig) {N : List (NClause sig)}
    (hF : letI := κ.order
      ∀ I : Congruence sig,
        (∀ C ∈ instances Data (N.map Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.toV),
          Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    letI := κ.order
    ¬ (NSaturated κ.grounded.toStableOrder {C | C ∈ N} ∧ [] ∉ N) := by
  let _ := κ.order
  let _ : WellFoundedLT (GroundTerm sig) := κ.order_wellFounded
  let _ : GroundSimplification sig := κ.order_simplification
  exact Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.no_run_kbo machineSig κ
    (variableSupply_of_equiv (Equiv.refl ℕ)) L
    (Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General.NoComputableModel.mono machineSig
      (fun _ _ => trivial) (noComputableModel_machine_of hF))

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation in
/-- **No run on the universal machine with negative selection finishes**: with the library's non-ground
Knuth–Bendix order and a selection that picks a negative literal in every clause that has one, no finite set of
Horn clauses with variables whose data instances imply the clocked theory is saturated in the non-ground
calculus with that selection without containing the empty clause. -/
theorem no_run_negative_machine (κ : KBOParams sig) (Sel : General.NSel sig) {N : List (NClause sig)}
    (horn : ∀ C ∈ N, (C.filter fun L => L.negative = false).length ≤ 1)
    (picks : ∀ C ∈ N, (∃ L ∈ C, L.negative = true) → Sel.sel C ≠ none)
    (hF : letI := κ.order
      ∀ I : Congruence sig,
        (∀ C ∈ instances Data (N.map General.toV),
          Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    letI := κ.order
    ¬ (General.NSelSaturated κ.grounded.toStableOrder Sel {C | C ∈ N} ∧ [] ∉ N) := by
  let _ := κ.order
  let _ : WellFoundedLT (GroundTerm sig) := κ.order_wellFounded
  let _ : GroundSimplification sig := κ.order_simplification
  exact General.no_run_negative machineSig κ.grounded (General.primrecRel_kboLt machineSig κ fun _ _ => Iff.rfl)
    (variableSupply_of_equiv (Equiv.refl ℕ)) L Sel horn picks
    (General.NoComputableModel.mono machineSig (fun _ _ => trivial) (noComputableModel_machine_of hF))

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_run_kbo_machine
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_run_negative_machine
