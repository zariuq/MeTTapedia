module

public import Mettapedia.Languages.Lean.Spec.LiteralAdmission
public import Mettapedia.Languages.Lean.Spec.CheckControls

/-!
# Literal computations distinguish operations with identical names and types

The two definitions pass declaration checking. Only the one satisfying
both defining equations is available for arithmetic. Once those premises
have been witnessed, the same computation is available under arbitrary
new local and universe parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LiteralAdmission

open Lean4Lean NatLitArith Block VecControls CheckControls

theorem standard (op : NatOp) : check opsEnv (blockEqns natDecl false) 40 op := by
  apply checked_iff.mpr
  rw [ops_admitted]
  cases op <;> simp [NatOp.all]

theorem distinguishes (policy : AxiomPolicy) :
    TypedEnvExt true .strictNeverZero policy (Env.empty, fun _ => False) (badAddEnv,natEqs) ∧
    check addEnv (blockEqns natDecl false) 24 .add ∧
    ¬ check badAddEnv (blockEqns natDecl false) 24 .add := by
  refine ⟨badAddEnv_admitted ..,checked_iff.mpr ?_,?_⟩
  · rw [add_admitted]; exact List.mem_cons_self
  · rw [checked_iff,badAdd_not_admitted]; simp

theorem addition (Γ : List LocalDecl) (U : Nat) (s : Lean.DefinitionSafety) :
    TypedDefEq true .strictNeverZero addEnv natEqs U s Γ
      (app2 `Nat.add (litE 123456789) (litE 987654321)) (litE 1111111110) natE := by
  have law := checked (addEnv_admitted .strictNeverZero {}).envClosed_of_empty natEqs_of_mem
    (distinguishes {}).2.1
  exact reuse law U s Γ 123456789 987654321

#print axioms standard
#print axioms distinguishes
#print axioms addition

end Mettapedia.Languages.Lean.Spec.LiteralAdmission
