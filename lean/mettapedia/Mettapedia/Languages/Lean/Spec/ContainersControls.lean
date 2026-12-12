module

public import Mettapedia.Languages.Lean.Spec.Containers
public import Mettapedia.Languages.Lean.Spec.AdmissionBlocks

/-!
# Controls: the containers of a nested block, decided

`Bool` is present in the environment holding its block (`bool_inEnvOfB`, and `InEnvOf` from it), not
in the empty one, nor without its computation rules, nor with those rules marked `unsafe` for a safe
declaration. `Bool` is a container with constructors `false, true` (`bool_containerIn`), not with
them swapped, not at an argument it does not take, not as a constructor's name, and not from a
supplied block that is absent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace Block

namespace ContainersControls

/-- `Bool`'s records and equations, as admitted. -/
abbrev boolEqL : List Equation := blockEqns boolDecl false

/-- `Bool` is present in the environment holding its block. -/
theorem bool_inEnvOfB : inEnvOfB boolEnv boolEqL .safe boolDecl = true := by rw [boolEnv, Env.foldl_extend_empty]; decide +kernel

/-- The decision gives `InEnvOf` over the equations `boolEqs`. -/
theorem bool_inEnvOf : InEnvOf boolEnv boolEqs .safe boolDecl :=
  inEnvOf_of_B (fun _ hdf => Or.inr hdf) bool_inEnvOfB

/-- Negative: not in the empty environment. -/
theorem bool_not_in_empty : inEnvOfB Env.empty boolEqL .safe boolDecl = false := by decide +kernel

/-- Negative: not without its computation rules. -/
theorem bool_not_in_without_rules : inEnvOfB boolEnv [] .safe boolDecl = false := by rw [boolEnv, Env.foldl_extend_empty]; decide +kernel

/-- Negative: a safe declaration cannot rest on the rules an `unsafe` block registered. -/
theorem bool_not_in_unsafe_rules :
    inEnvOfB boolEnv (blockEqns boolDecl true) .safe boolDecl = false := by rw [boolEnv, Env.foldl_extend_empty]; decide +kernel

/-- `Bool`, with constructors `false, true`, is a container. -/
theorem bool_containerInB :
    containerInB (inEnvOfB boolEnv boolEqL .safe) [boolDecl] ⟨`Bool, [], []⟩
      [`Bool.false, `Bool.true] = true := by rw [boolEnv, Env.foldl_extend_empty]; decide +kernel

theorem bool_containerIn :
    ContainerIn (InEnvOf boolEnv boolEqs .safe) ⟨`Bool, [], []⟩ [`Bool.false, `Bool.true] :=
  containerIn_of_B (fun _ h => inEnvOf_of_B (fun _ hdf => Or.inr hdf) h) bool_containerInB

/-- Negative: not with its constructors swapped. -/
theorem bool_swapped_not_container :
    containerInB (inEnvOfB boolEnv boolEqL .safe) [boolDecl] ⟨`Bool, [], []⟩
      [`Bool.true, `Bool.false] = false := by rw [boolEnv, Env.foldl_extend_empty]; decide +kernel

/-- Negative: not at an argument `Bool` does not take. -/
theorem bool_with_arg_not_container :
    containerInB (inEnvOfB boolEnv boolEqL .safe) [boolDecl] ⟨`Bool, [], [.const `Bool []]⟩
      [`Bool.false, `Bool.true] = false := by rw [boolEnv, Env.foldl_extend_empty]; decide +kernel

/-- Negative: a constructor is no container. -/
theorem ctor_not_container :
    containerInB (inEnvOfB boolEnv boolEqL .safe) [boolDecl] ⟨`Bool.true, [], []⟩ [] = false := by
  rw [boolEnv, Env.foldl_extend_empty]; decide +kernel

/-- Negative: a supplied block that is not present supplies no container. -/
theorem absent_not_container :
    containerInB (inEnvOfB Env.empty boolEqL .safe) [boolDecl] ⟨`Bool, [], []⟩
      [`Bool.false, `Bool.true] = false := by decide +kernel

end ContainersControls

end Block

end Mettapedia.Languages.Lean.Spec
