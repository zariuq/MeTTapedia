module

public import Mettapedia.Languages.Lean.Spec.Versions.CheckedHead
public import Mettapedia.Languages.Lean.Spec.CheckControls

/-!
# Checked head operations on admitted examples

The examples use the actual premise checker, with explicit fuel, on
the declarations for Nat, Nat.add and a record with a Bool field.
They distinguish a failed domain check from an exhausted chain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Checked.Controls

open Check CheckControls Block Expr
open NatLitArith (litE)

def type0 := Expr.sort (.succ .zero)

/-- First bind a type, then an element of that type. -/
def specialize (arg : Expr) := appN (lamTel [type0,.bvar 0] (.bvar 0)) [tNat,arg]

theorem beta_telescope :
    (execute delayed .strictNeverZero natEnvI [] [] 0 .safe 24 2 [] (specialize tZ) tNat).toOption =
      some tZ := by
  rw [natEnvI,Env.foldl_extend_empty]
  decide +kernel

theorem batch_wrong_argument :
    (region delayed .strictNeverZero natEnvI [] [] 0 .safe
      (Check.run true .strictNeverZero natEnvI [] [] 0 .safe 24) [] (specialize tNat)).isNo =
      true := by
  rw [natEnvI,Env.foldl_extend_empty]
  decide +kernel

theorem beta_exhausted :
    execute delayed .strictNeverZero natEnvI [] [] 0 .safe 24 1 [] (specialize tZ) tNat = .out := by
  rw [natEnvI,Env.foldl_extend_empty]
  rfl

theorem zeta_value :
    (execute delayed .strictNeverZero natEnvI [] [] 0 .safe 24 2 []
      (.letE tNat tZ (.bvar 0)) tNat).toOption = some tZ := by
  rw [natEnvI,Env.foldl_extend_empty]
  decide +kernel

theorem delta_value :
    (execute delayed .strictNeverZero tEnv [] [] 0 .safe 24 2 []
      (.const `T []) type0).toOption = some tNat := by
  rw [tEnv,Env.foldl_extend_empty]
  decide +kernel

theorem iota_value :
    (execute delayed .strictNeverZero natEnvI (blockEqns natDecl false) [] 0 .safe 24 3 []
      (recApp tZ) tNat).toOption = some tZ := by
  rw [natEnvI,Env.foldl_extend_empty]
  decide +kernel

theorem projected :
    (execute delayed .strictNeverZero ptEnv [] [] 0 .safe 24 2 []
      (.proj `Pt 0 (.app (.const `Pt.mk []) (.const `Bool.true []))) tB).toOption =
        some (.const `Bool.true []) := by
  rw [ptEnv_eq]
  decide +kernel

theorem literal_value :
    (execute delayed .strictNeverZero natEnvI [] [] 0 .safe 24 2 []
      (litE 2) tNat).toOption = some (tS (litE 1)) := by
  rw [natEnvI,Env.foldl_extend_empty]
  decide +kernel

theorem arithmetic_value :
    (execute delayed .strictNeverZero addEnv (blockEqns natDecl false) [.add] 0 .safe 24 4 []
      (specialize (tAdd (litE 2) (litE 3))) tNat).toOption = some (tS (litE 4)) := by
  rw [addEnv,Env.foldl_extend_empty]
  decide +kernel

/-- The arithmetic shortcut is available only in the environment
where the recursive equations of addition have actually been proved. -/
theorem arithmetic_typed :
    TypedDefEq true .strictNeverZero addEnv natEqs 0 .safe []
      (specialize (tAdd (litE 2) (litE 3))) (tS (litE 4)) tNat :=
  (execute_sound (addEnv_admitted .strictNeverZero {}).envClosed_of_empty natEqs_of_mem
    (add_family .strictNeverZero) (Res.toOption_eq_some arithmetic_value)).1

/-- A discarded argument still has to inhabit the declared domain.
The raw call-by-name machine can skip it. The typed region cannot. -/
theorem discarded_wrong_argument :
    let e := Expr.app (.lam tNat tZ) tNat
    delayed (peel (.lam tNat tZ) [tNat]) = .ok tZ ∧
      (region delayed .strictNeverZero natEnvI [] [] 0 .safe
        (Check.run true .strictNeverZero natEnvI [] [] 0 .safe 24) [] e).isNo = true := by
  refine ⟨?_,?_⟩
  · rw [delayed_sequential _ (peel_length _ _)]
    rfl
  · rw [natEnvI,Env.foldl_extend_empty]
    decide +kernel

/-- The last binder survives a partial application and the outside
variable keeps its identity. -/
theorem open_application :
    (execute delayed .strictNeverZero natEnvI [] [] 0 .safe 24 2 [tNat]
      (.app (.lam tNat (.lam tNat (.bvar 1))) (.bvar 0)) (.forallE tNat tNat)).toOption =
        some (.lam tNat (.bvar 1)) := by
  rw [natEnvI,Env.foldl_extend_empty]
  decide +kernel

end Mettapedia.Languages.Lean.Spec.HeadMachine.Checked.Controls
