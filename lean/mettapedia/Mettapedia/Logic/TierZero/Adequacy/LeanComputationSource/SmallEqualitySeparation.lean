module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEquality

/-!
# Distinguishing the two equality recursors at quotient installation

The canonical large equality declaration contributes a law whose
left side contains the equality recursor. Quotient installation
preserves that law. The small equality declaration admits precisely
the same quotient rule without introducing this extra equation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Controls (eqNew)
open LeanDeclarations.Revised (Admits)

namespace SmallEquality

open Revision.HistoryControls (admitted initial_laws quotient_law quotHistory)
open Lean4Lean (recName)

def originalLaws := eqNew.published (eqNew.extend Theory.empty.index)

theorem one_original : originalLaws.length = 1 := by decide +kernel

def originalRule : Equation :=
  originalLaws.head (List.length_pos_iff.mp (one_original.symm ▸ Nat.zero_lt_one))

def usesEqualityRecursor (df : Equation) := df.lhs.mentions [recName eqName]

theorem original_head : usesEqualityRecursor originalRule = true := by decide +kernel

theorem quotient_head : usesEqualityRecursor quotEqn = false := by decide +kernel

theorem different_rule : originalRule ≠ quotEqn := fun eq =>
  Bool.false_ne_true (quotient_head.symm.trans (eq ▸ original_head))

theorem original_computes : (admitted eqNew).equations originalRule :=
  initial_laws Revision.HistoryControls.equality originalRule (List.head_mem _)

theorem retained : Revision.HistoryControls.quot.equations originalRule := by
  obtain ⟨o,seen,_⟩ := original_computes
  have kept : Revision.HistoryControls.quot.registered o originalRule := .inl seen
  exact ⟨o,kept,quotHistory.valid.active kept⟩

theorem not_only_quotient {t : Theory} (more : Grows Revision.HistoryControls.quot t) :
    ¬ (∀ df, t.equations df → df = quotEqn) :=
  fun claimed => different_rule (claimed _ (more.laws retained))

theorem separated :
    quotient.equations quotEqn ∧ Revision.HistoryControls.quot.equations quotEqn ∧
      Revision.HistoryControls.quot.equations originalRule ∧ ¬ quotient.equations originalRule :=
  ⟨install.2.2,quotient_law,retained,fun h => different_rule ((only_quotient _).mp h)⟩

theorem needs_equality : ¬ Admits .standard .empty .quotient := by
  intro step
  obtain ⟨_,_,_,_,_,_,_,_,hit,_⟩ := (LeanDeclarations.Revised.quotient_iff.mp step).1.2.1
  cases hit

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
