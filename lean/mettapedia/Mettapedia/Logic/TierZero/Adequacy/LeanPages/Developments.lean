module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers
public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.Agreement

/-!
# Lean with every environment

An environment of Lean adds closed facts to the core `Lean()` (`Line`): its constants have their types, its equations
hold, and levels with the same values are equal. So the checker that is computed from the core needs nothing more for an
environment: a proof uses finitely many of these facts, and has a variable for each.

That a checker can be computed from a page asks only that all its premises are judgments. `Lean()`, `Extended()` with
`let`, literals and projections, and `LeanWithStructures()` pass this check (`Lean.fits`, `Extended.fits`,
`LeanWithStructures.fits`). So a judgment of any of them is derivable exactly when the computed checker accepts a proof of
it (`JudgmentsWithProofs.checkedByInferences_iff`). For the core there is also the theorem that the page agrees with the
typed equality of lean4lean, and so the end result:

`isDefEq_iff_checked`: in an environment of closed terms, lean4lean's typed equality `e ≡ f : A` holds exactly when this
checker accepts a proof of it from finitely many facts of the environment.

The checker does not decide which judgments are facts of the environment. A constant or an equation has to be looked up
and taken at levels, and two levels have to be compared at all values of their parameters. The page has no inferences
for this.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness

/-- **`Lean()` passes the check.** -/
theorem Lean.fits : JudgmentsWithProofs.fits Lean.signature = true := by kernel_rfl

/-- **`Extended()` passes the check**, with `let`, literals and projections. -/
theorem Extended.fits : JudgmentsWithProofs.fits Extended.signature = true := by kernel_rfl

/-- **`LeanWithStructures()` passes the check**, with two structures. -/
theorem LeanWithStructures.fits : JudgmentsWithProofs.fits LeanWithStructures.signature = true := by kernel_rfl

namespace Core

open Lean4Lean (VExpr VEnv CtxClosed)
open LeanCore (EnvClosed)
open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open JudgmentsWithProofs (ClosedJudgment everywhere checkerFrame CheckedByInferences checkedByInferences_lines_iff)

/-- `Lean()` passes the check. -/
theorem fits : JudgmentsWithProofs.fits signature = true := signature_eq ▸ Lean.fits

/-- No sort of the page is called `Proof`. -/
theorem no_proofs : H "Proof" = none := by decide +kernel

variable {V : Type} [DecidableEq V] {env : VEnv} {U : Nat}

/-- **The checker of the core derives what the page derives with an environment**, from finitely many of its facts. -/
theorem derives_iff_checked (C : GuardedPremises.Interpretation (names (V := V)))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V)))) {Γ : List (Ty H V)}
    {hs : Facts Judged names Γ} {j : J names Γ} :
    Derives env U C ⟨Γ, hs, j⟩ ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line env U a) ∧
        CheckedByInferences signature no_proofs C' ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ :=
  (checkedByInferences_lines_iff fits no_proofs expr C C' (Line env U)).symm

/-- **Lean, for every environment of closed terms**: the typed equality `e ≡ f : A` holds in a context exactly when the
checker computed from the core accepts a proof of it from finitely many facts of the environment. -/
theorem isDefEq_iff_checked (C : GuardedPremises.Interpretation (names (V := V)))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V)))) (closed : EnvClosed env)
    {Δ : List VExpr} (context : CtxClosed Δ) {e f A : VExpr} (left : e.ClosedN Δ.length) (right : f.ClosedN Δ.length)
    (type : A.ClosedN Δ.length) :
    env.IsDefEq U Δ e f A ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line env U a) ∧
        CheckedByInferences signature no_proofs C' ⟨scopeOf Δ, hypotheses Δ ++ used.map (everywhere (scopeOf Δ)),
          equal (encode (variableAt Δ) e) (encode (variableAt Δ) f) (encode (variableAt Δ) A)⟩ :=
  (agreement C closed context left right type).symm.trans (derives_iff_checked C C')

/-! ## Examples -/

/-- With the axioms `P : Prop` and `p : P` the checker accepts a proof of `p : P`. -/
theorem proof_checked (C : GuardedPremises.Interpretation (names (V := V)))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V)))) :
    ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line withProof 0 a) ∧
      CheckedByInferences signature no_proofs C' ⟨[], [] ++ used.map (everywhere []), equal
        (encode noVariable (.const `p [])) (encode noVariable (.const `p [])) (encode noVariable (.const `P []))⟩ :=
  (derives_iff_checked C C').mp (derived_with_proof C)

/-- **Without the axiom `p : P` it accepts none**, whatever facts of the environment are used. -/
theorem proof_not_checked (C : GuardedPremises.Interpretation (names (V := V)))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V)))) :
    ¬ ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line withoutProof 0 a) ∧
      CheckedByInferences signature no_proofs C' ⟨[], [] ++ used.map (everywhere []), equal
        (encode noVariable (.const `p [])) (encode noVariable (.const `p [])) (encode noVariable (.const `P []))⟩ :=
  fun checked => not_derived_without_proof C ((derives_iff_checked C C').mpr checked)

end Core

end Mettapedia.Logic.TierZero.Adequacy.LeanPages

#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.isDefEq_iff_checked
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.proof_checked
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.proof_not_checked
