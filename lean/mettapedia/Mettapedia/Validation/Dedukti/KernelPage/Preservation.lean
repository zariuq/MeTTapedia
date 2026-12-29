module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiPreservation
public import Mettapedia.Validation.Dedukti.KernelPage.Orthogonality

/-!
# Subject reduction in a document with dependent types

The addition rules support a theorem about a vector of computed
length. Altering the type of the first right side disrupts the
typing test without introducing any overlap in the left sides.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Validation.Dedukti.KernelPage.Preservation

open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Programs
open Vectors (file)
open Orthogonality (rigid)

variable (C : GuardedPremises.Interpretation (names (V := Empty)))

theorem checked : Review.preservation rigid 5 file = true := by
  decide +kernel

theorem insufficient :
    Review.preservation rigid 0 file = false ∧
    ∀ n ≥ 5, Review.preservation rigid n file = true :=
  ⟨by decide +kernel, fun _ le => Review.higher le checked⟩

include C in
theorem rules : (signatureOf file).RulesPreserveTypes LFProfile.standardLF :=
  (Selections.vectors C (fun c => rigid c = true)).rules_preserve (fixed := rigid) checked

include C in
theorem subject_reduction {Γ : Ctx} {t u A : LF.Term}
    (formed : Dedukti.WellFormedCtx LFProfile.standardLF (signatureOf file) Γ)
    (typed : Dedukti.LambdaPiModulo (signatureOf file) Γ t A)
    (steps : Dedukti.Reduces (signatureOf file) t u) :
    Dedukti.LambdaPiModulo (signatureOf file) Γ u A :=
  (Selections.vectors C (fun c => rigid c = true)).subject_reduction (fixed := rigid)
    checked formed typed steps

def wrong : List Entry := file.map fun
  | .rules (r :: rs) => .rules ({r with rhs := .con "vec"} :: rs)
  | other => other

theorem type_matters :
    Review.check rigid wrong = true ∧ Review.preservation rigid 5 wrong = false := by
  decide +kernel

include C in
theorem overlap_matters (n : Nat) :
    Review.preservation Orthogonality.injective n (RulesWithoutConfluence.file ["n","m"]) = false := by
  simp [Review.preservation,(Orthogonality.overlap C).2.1]

end Mettapedia.Validation.Dedukti.KernelPage.Preservation
