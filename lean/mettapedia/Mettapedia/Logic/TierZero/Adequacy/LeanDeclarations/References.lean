module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Constants
public import Mettapedia.GSLT.Compilation.Correctness.RequiredHypotheses

/-!
# A reference cannot originate in a local typing judgment

The three judgments of references are issued, says and same. Every
inference for one of them must already have such a premise in the
same context. A context of ordinary term and universe variables cannot
supply any of the three, even if it admits a well-typed proposal.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Constants

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open JudgmentsWithProofs

def reference : (ParametricSource.relations signature).Site → Bool
  | .inl i => ["issued","says","same"].contains (signature.judgments.get i).body.form.label
  | .inr _ => false

theorem protected_references :
    rows.all (RequiredHypotheses.follows (d := signature) reference) = true := by
  kernel_reflexivity

theorem reference_needs_hypothesis {V : Type} [DecidableEq V]
    {B : Frame (ParametricSource.objects signature V)} [DecidableEq B.Names]
    (q : GuardedPremises.Query (ParametricSource.relations signature) B)
    (marked : reference q.conclusion.head.index = true)
    {proof : ProofIn (d := signature) no_proofs q}
    (approved : approves (d := signature) no_proofs q proof = true) :
    ∃ j ∈ q.hypotheses, reference j.head.index = true := by
  obtain ⟨source⟩ := exists_interpretation B
  obtain ⟨target⟩ := exists_interpretation (checkerFrame signature no_proofs B)
  have sort : Ty H V := .con "Expr" [] expr_arity
  have declared : q.conclusion.head.index.isLeft = true := by
    cases index : q.conclusion.head.index with
    | inl => rfl
    | inr => rw [index] at marked; contradiction
  have checked := (checkedByInferences_iff_approves no_proofs no_tests target q declared).mpr ⟨proof,approved⟩
  have deriv := (checkedByInferences_iff fits_page no_proofs sort source target q).mp checked
  exact RequiredHypotheses.needs reference rows_read protected_references deriv marked

end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Constants
