module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiOrthogonality
public import Mettapedia.Validation.Dedukti.KernelPage.Selections
public import Mettapedia.Validation.Dedukti.KernelPage.RulesWithoutConfluence

/-!
# Orthogonality controls for selected Dedukti documents

The same finite check covers an indexed-vector proof and separates two
documents which differ by one overlapping rewrite. Both documents have
ordinary kernel derivations. The second really fails confluence.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Validation.Dedukti.KernelPage.Orthogonality

open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Programs

variable (C : GuardedPremises.Interpretation (names (V := Empty)))

def rigid (s : String) : Bool := s == "vec" || s == "s" || s == "z"

include C in
theorem vectors : Computes (fun c => rigid c = true) Vectors.file :=
  (Selections.vectors C (fun c => rigid c = true)).computes (fixed := rigid) (by decide +kernel)

theorem defined_head : Review.check (fun c => c == "plus") Vectors.file = false := by
  decide +kernel

open RulesWithoutConfluence (file)

def injective (name : String) : Bool := decide (RulesWithoutConfluence.static name)

theorem accepted {ps : List String} (which : ps = ["n"] ∨ ps = ["n","m"]) :
    Document C (fun c => injective c = true) ((file ps).map Entry.written) (file ps) := by
  obtain ⟨_,_,accepted⟩ := RulesWithoutConfluence.begun (C := C) which
  have policy : (fun c => injective c = true) = RulesWithoutConfluence.static := by
    funext c
    exact propext decide_eq_true_iff
  rw [policy]
  exact of_accepts accepted (RulesWithoutConfluence.rules_accepted which)

include C in
theorem one : Computes (fun c => injective c = true) (file ["n"]) :=
  (accepted C (.inl rfl)).computes (fixed := injective) (by decide +kernel)

theorem overlap :
    Document C (fun c => injective c = true) ((file ["n","m"]).map Entry.written) (file ["n","m"]) ∧
    Review.check injective (file ["n","m"]) = false ∧
    ¬ Computes (fun c => injective c = true) (file ["n","m"]) := by
  refine ⟨accepted C (.inr rfl), by decide +kernel, fun computes => ?_⟩
  exact RulesWithoutConfluence.not_confluent (computes.confluent _ (List.suffix_refl _))

/-- A definition hidden inside a pattern can create a redex even if
the head symbol of the rule itself has no definition. -/
theorem subterm :
    let rule : Dedukti.RewriteRule := ⟨.app (.con "f") (.con "d"), .con "r"⟩
    Review.check (fun _ => false) [.rules [rule], .constant "d" (.srt .type)] = true ∧
    Review.check (fun _ => false) [.rules [rule], .definition "d" (.srt .type) (.con "c")] = false := by
  decide +kernel

end Mettapedia.Validation.Dedukti.KernelPage.Orthogonality
