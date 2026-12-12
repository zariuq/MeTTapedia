module

public import Mettapedia.Logic.TierZero.Rights
public import Mettapedia.Logic.TierZero.Adequacy.CertificateGSLT
public import Mettapedia.Languages.HOLLight.FirstOrder.CalculusControls

/-!
# Examples for the tier-zero walk of a validated calculus

`CertificateGSLT` reads every validated calculus language definition as a tier-zero presentation. Here are three
consequences of that reading, and its examples on HOL Light's calculus.

* **Two proof formats, one set of goals** (`check_iff_checkedProof`): the walk accepts some proof of a goal, with
  shared nodes, exactly when the generic checker accepts some proof tree of it.
* **Only kernel steps make theorems** (`reachable_theorem_derivation`): in a kernel store reached from the empty one,
  every theorem has a derivation of the generic checker.
* **What is not a judgment is never derived** (`not_derivable_of_no_judgmentShape`).

HOL Light's `⊢ x = x` at a Boolean variable is derivable (`hol_refl_derivable`), and the walk accepts a proof of it
(`hol_refl_checked`). A bare variable is not a judgment of that calculus, so it is not derivable
(`hol_variable_not_derivable`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.GSLT

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef
open InferenceChecker CertificateGSLT
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.InferenceKernelReachability
  (reaches_iff_derivation)

/-- A judgment is derivable in the presentation without hypotheses exactly when the generic checker has a derivation
of it. -/
theorem derivable_iff_derivation (d : ValidatedCalculusLanguageDef) (j : Pattern) :
    Derivable (presentation d) [] j ↔ Nonempty (InferenceChecker.Derivation d j) :=
  (derives_iff_open d [] j).trans ⟨fun ⟨proof⟩ => ⟨proof.close⟩, fun ⟨proof⟩ => ⟨OpenDerivation.ofClosed proof⟩⟩

/-- **Two proof formats, one set of goals**: the walk accepts some proof of a goal, with shared nodes, exactly when
the generic checker accepts some proof tree of it. -/
theorem check_iff_checkedProof (d : ValidatedCalculusLanguageDef) (goal : Pattern) :
    (∃ proof root, check (P := presentation d) [] proof root goal = true) ↔ Nonempty (CheckedProof d goal) :=
  (accepts_iff_protected_run d goal).trans
    ((reaches_iff_derivation d goal).trans G3_checkedProof_nonempty_iff_derivation.symm)

/-- **Only kernel steps make theorems**: in a kernel store reached from the empty one, by any interleaving of kernel
steps and client submissions, every theorem has a derivation of the generic checker. -/
theorem reachable_theorem_derivation (d : ValidatedCalculusLanguageDef) {store : KStore (presentation d)}
    (reach : Relation.ReflTransGen KStep ⟨[], []⟩ store) :
    ∀ j ∈ store.thms, Nonempty (InferenceChecker.Derivation d j) :=
  fun j member => (derivable_iff_derivation d j).mp (reachable_theorem_derivable reach j member)

/-- **What is not a judgment is never derived**: a pattern without a declared judgment head and arity has no
derivation in the presentation. -/
theorem not_derivable_of_no_judgmentShape (d : ValidatedCalculusLanguageDef) {pattern : Pattern}
    (shapeless : d.1.hasJudgmentShape pattern = false) : ¬ Derivable (presentation d) [] pattern := by
  intro derivable
  obtain ⟨derivation⟩ := (derivable_iff_derivation d pattern).mp derivable
  cases derivation with
  | byRule ruleInstance application children =>
      have shaped := application.conclusion_hasJudgmentShape
      rw [shapeless] at shaped
      exact Bool.false_ne_true shaped

/-! ## HOL Light's calculus -/

section HOLLight

open Mettapedia.GSLT.LanguageDef.LabeledTreeOrder (nilP)
open Mettapedia.Languages.HOLLight.FirstOrder (thmJ equalityTermP boolP)
open Mettapedia.Languages.HOLLight.FirstOrder.CalculusControls (validated xP reflProof refl_accepted)

/-- HOL Light's `⊢ x = x`, by REFL at a Boolean variable, is derivable. -/
theorem hol_refl_derivable : Derivable (presentation validated) [] (thmJ nilP (equalityTermP boolP xP xP)) :=
  (derivable_iff_derivation validated _).mpr
    (G3_checkedProof_nonempty_iff_derivation.mp ⟨⟨reflProof, refl_accepted⟩⟩)

/-- The walk accepts a proof of it. -/
theorem hol_refl_checked :
    ∃ proof root, check (P := presentation validated) [] proof root (thmJ nilP (equalityTermP boolP xP xP)) = true :=
  (check_iff_checkedProof validated _).mpr ⟨⟨reflProof, refl_accepted⟩⟩

/-- A bare variable is not a judgment of HOL Light's calculus, so it is not derivable. -/
theorem hol_variable_not_derivable : ¬ Derivable (presentation validated) [] (.fvar "x") :=
  not_derivable_of_no_judgmentShape validated rfl

end HOLLight

#print axioms check_iff_checkedProof
#print axioms reachable_theorem_derivation
#print axioms not_derivable_of_no_judgmentShape
#print axioms hol_refl_checked
#print axioms hol_variable_not_derivable

end Mettapedia.Logic.TierZero.Adequacy.GSLT
