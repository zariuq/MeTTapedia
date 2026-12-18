module

public import Mettapedia.Languages.Lean.Spec.LiteralIteration
public import Mettapedia.Languages.Lean.Spec.CheckControls

/-!
# Controls for literal iteration

The subtraction test uses a three-step path. A skipped value violates a
transition and stopping early violates the final fixed point. Two admitted
definitions under the same name also give different verified paths.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LiteralIteration.Controls

open CheckControls Block NatLitArith

def subtract (path : List Nat) := claims `Nat.sub `Nat.sub 1 3 path

private theorem accepted {r : Check.Res Unit} (ok : r.isOk = true) : r = .ok () := by
  obtain ⟨u,verified⟩ := Check.Res.isOk_eq_true ok
  exact verified

theorem countdown :
    check opsEnv (blockEqns natDecl false) 40 (subtract [2,1,0]) = .ok () := by
  rw [opsEnv,Env.foldl_extend_empty]
  apply accepted
  decide +kernel

theorem skipped_value :
    check opsEnv (blockEqns natDecl false) 40 (subtract [2,0]) = .no := by
  rw [opsEnv,Env.foldl_extend_empty]
  apply Check.Res.isNo_eq_true
  decide +kernel

theorem not_stable :
    check opsEnv (blockEqns natDecl false) 40 (subtract [2,1]) = .no := by
  rw [opsEnv,Env.foldl_extend_empty]
  apply Check.Res.isNo_eq_true
  decide +kernel

theorem unfinished :
    check opsEnv (blockEqns natDecl false) 0 (subtract [2,1,0]) = .out := by
  rw [opsEnv,Env.foldl_extend_empty]
  rfl

/-- A bounded check suffices for every index at and beyond the last step. -/
theorem after_countdown (Γ : List LocalDecl) (n : Nat) (enough : 3 ≤ n) :
    TypedDefEq true .strictNeverZero opsEnv natEqs 0 .safe Γ
      (app2 `Nat.sub (litE 3) (litE n)) (litE 0) natE := by
  have proof := checked opsEnv_closed natEqs_of_mem countdown 0 .safe Γ n
  rw [stable _ _ enough] at proof
  exact proof

/-- The actual left projection has a stationary path starting at 4.
Ordinary addition fails its purported self-loop. -/
def stationary := claims `Nat.add `Nat.add 1 4 []

theorem same_name (policy : AxiomPolicy) :
    TypedEnvExt true .strictNeverZero policy (Env.empty, fun _ => False) (addEnv,natEqs) ∧
    TypedEnvExt true .strictNeverZero policy (Env.empty, fun _ => False) (badAddEnv,natEqs) ∧
    check addEnv (blockEqns natDecl false) 40 stationary = .no ∧
    check badAddEnv (blockEqns natDecl false) 40 stationary = .ok () := by
  refine ⟨addEnv_admitted ..,badAddEnv_admitted ..,?_,?_⟩
  · rw [addEnv,Env.foldl_extend_empty]
    apply Check.Res.isNo_eq_true
    decide +kernel
  · rw [badAddEnv,Env.foldl_extend_empty]
    apply accepted
    decide +kernel

theorem projection (Γ : List LocalDecl) (n : Nat) :
    TypedDefEq true .strictNeverZero badAddEnv natEqs 0 .safe Γ
      (app2 `Nat.add (litE 4) (litE n)) (litE 4) natE :=
  checked (same_name {}).2.1.envClosed_of_empty natEqs_of_mem
    (same_name {}).2.2.2 0 .safe Γ n

/-- The supplied halving path has the correct arithmetic values. This
fact alone says nothing about either declaration in a source environment. -/
theorem halving_42 (n : Nat) : value 42 [21,10,5,2,1,0] n = 42 >>> n :=
  halving_value (by decide) n

theorem requested : shiftRight42.length = 13 := by rfl

#print axioms after_countdown
#print axioms skipped_value
#print axioms not_stable
#print axioms same_name
#print axioms projection
#print axioms halving_42

end Mettapedia.Languages.Lean.Spec.LiteralIteration.Controls
