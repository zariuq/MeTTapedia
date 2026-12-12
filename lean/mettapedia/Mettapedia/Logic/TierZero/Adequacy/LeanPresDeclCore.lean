module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresDecl
public import Mettapedia.Languages.Lean.Spec.AdmissionErasure

/-!
# The core agreement in every admitted environment, with no premise on the erasure

With the extensions off, under a policy that admits nothing `unsafe`, in every environment admitted
from the empty one, the quotient's declaration included, there is a lean4lean environment in which
the presentation's core fragment decides exactly lean4lean's judgment
(`derivable_core_iff_isDefEq_safe`). The lean4lean environment is the erasure that admission keeps
(`TypedEnvExt.erasure_safe_of_empty`); the quotient's declaration erases to lean4lean's `addQuot`,
its computation to lean4lean's `quotDefEq`.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean

variable {pg : ProjGuardPolicy} {policy : AxiomPolicy}

/-- **The core agreement in every admitted environment**: with the extensions off, under a policy
admitting nothing `unsafe`, from the empty environment, the encoding of a judgment on lean4lean's
terms is derivable at the safety `safe` exactly when lean4lean derives it
in the erasure. -/
theorem derivable_core_iff_isDefEq_safe (hpu : policy.allowUnsafe = false) {E : Spec.Env}
    {eqs : Equation → Prop}
    (hist : TypedEnvExt false pg policy (Spec.Env.empty, fun _ => False) (E, eqs))
    [DecidablePred eqs] :
    ∃ venv : VEnv, ∀ (U : ℕ) (fr : Frame) {ns : List ℕ} {Γ : List VExpr}, ns.Nodup →
      ns.length = Γ.length → ∀ e e' A : VExpr,
        ((∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
          Derivable (extPres false pg E eqs U .safe fr) gs (encEq ns Γ e e' A)) ↔
          venv.IsDefEq U Γ e e' A) := by
  obtain ⟨venv, hord, hsim, hback⟩ := TypedEnvExt.erasure_safe_of_empty hpu hist
  exact ⟨venv, fun U fr _ _ nodup len e e' A =>
    derivable_core_iff_isDefEq_admitted hist hord hsim hback fr nodup len e e' A⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanExt
