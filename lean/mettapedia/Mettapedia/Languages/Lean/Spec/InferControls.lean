module

public import Mettapedia.Languages.Lean.Spec.Infer
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# Controls of type inference

In admitted environments, inference computes the types below, which are therefore types of the
specification (`infer_sound`). The kernel computes them, reading each environment through
`Env.foldl_extend_empty`.

Positive:
* `Bool`: `Bool.true : Bool` (`bool_true`), `fun x : Bool => x : Bool → Bool` (`bool_id`),
  `Bool → Bool : Type` (`bool_arrow`), and `Bool.rec.{1}` at its declared type (`bool_rec`);
* `Nat`: `Nat.succ (Nat.succ Nat.zero) : Nat` (`nat_two`);
* `Eq`: `@Eq.refl.{2} Type Prop : @Eq.{2} Type Prop Prop` (`eq_refl`);
* a literal, with the extensions, through its constructor form: `2 : Nat` (`nat_lit_two`).

Negative:
* an argument whose computed type is not the domain: `Nat.succ Prop` (`nat_succ_prop_refused`),
  `@Eq.refl.{2} Type Type` (`eq_refl_mismatch_refused`);
* a universe argument out of scope: `Eq.refl.{u}` with no universe parameter
  (`eq_refl_scope_refused`);
* an unbound variable (`unbound_refused`) and an undeclared constant (`undeclared_refused`);
* a literal without the extensions (`nat_lit_core_refused`), or where `Nat` is not declared
  (`nat_lit_undeclared_refused`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.InferControls

open Lean4Lean

variable {ext : Bool} {pg : ProjGuardPolicy}

/-! ## `Bool` -/

theorem bool_true :
    infer ext boolEnv 0 .safe 4 [] (.const `Bool.true []) = some (.const `Bool []) := by
  rw [boolEnv, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem bool_id :
    infer ext boolEnv 0 .safe 4 [] (.lam (.const `Bool []) (.bvar 0)) =
      some (.forallE (.const `Bool []) (.const `Bool [])) := by
  rw [boolEnv, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem bool_arrow :
    infer ext boolEnv 0 .safe 4 [] (.forallE (.const `Bool []) (.const `Bool [])) =
      some (.sort (.imax (.succ .zero) (.succ .zero))) := by
  rw [boolEnv, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem bool_rec :
    infer ext boolEnv 1 .safe 4 [] (.const (recName `Bool) [.param 0]) =
      some ((Block.recInfo boolDecl false 0).type.instL [.param 0]) := by
  rw [boolEnv, Env.foldl_extend_empty]; cases ext <;> decide +kernel

/-- The computed types are types of the specification. -/
theorem bool_typed {eqs : Equation → Prop} :
    TypedHasType ext pg boolEnv eqs 0 .safe [] (.const `Bool.true []) (.const `Bool []) ∧
      TypedHasType ext pg boolEnv eqs 0 .safe [] (.lam (.const `Bool []) (.bvar 0))
        (.forallE (.const `Bool []) (.const `Bool [])) :=
  ⟨infer_sound bool_true, infer_sound bool_id⟩

/-! ## `Nat` -/

/-- `Nat.succ (Nat.succ Nat.zero)`. -/
def natTwo : Expr :=
  .app (.const natSuccName []) (.app (.const natSuccName []) (.const natZeroName []))

theorem nat_two : infer ext natEnvI 0 .safe 4 [] natTwo = some (.const natName []) := by
  rw [natEnvI, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem nat_typed {eqs : Equation → Prop} :
    TypedHasType ext pg natEnvI eqs 0 .safe [] natTwo (.const natName []) :=
  infer_sound nat_two

theorem nat_lit_two :
    infer true natEnvI 0 .safe 8 [] (.lit (.natVal 2)) = some (.const natName []) := by
  rw [natEnvI, Env.foldl_extend_empty]; decide +kernel

theorem nat_lit_typed {eqs : Equation → Prop} :
    TypedHasType true pg natEnvI eqs 0 .safe [] (.lit (.natVal 2)) (.const natName []) :=
  infer_sound nat_lit_two

/-! ## `Eq` -/

/-- `@Eq.refl.{2} Type Prop`. -/
def eqReflProp : Expr :=
  .app (.app (.const eqReflName [.succ (.succ .zero)]) (.sort (.succ .zero))) (.sort .zero)

theorem eq_refl :
    infer ext eqEnvI 0 .safe 4 [] eqReflProp =
      some (.app (.app (.app (.const eqName [.succ (.succ .zero)]) (.sort (.succ .zero)))
        (.sort .zero)) (.sort .zero)) := by
  rw [eqEnvI, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem eq_typed {eqs : Equation → Prop} :
    TypedHasType ext pg eqEnvI eqs 0 .safe [] eqReflProp
      (.app (.app (.app (.const eqName [.succ (.succ .zero)]) (.sort (.succ .zero)))
        (.sort .zero)) (.sort .zero)) :=
  infer_sound eq_refl

/-! ## Negative controls -/

theorem nat_succ_prop_refused :
    infer ext natEnvI 0 .safe 4 [] (.app (.const natSuccName []) (.sort .zero)) = none := by
  rw [natEnvI, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem eq_refl_mismatch_refused :
    infer ext eqEnvI 0 .safe 4 []
      (.app (.app (.const eqReflName [.succ (.succ .zero)]) (.sort (.succ .zero)))
        (.sort (.succ .zero))) = none := by
  rw [eqEnvI, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem eq_refl_scope_refused :
    infer ext eqEnvI 0 .safe 4 [] (.const eqReflName [.param 0]) = none := by
  rw [eqEnvI, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem unbound_refused : infer ext boolEnv 0 .safe 4 [] (.bvar 0) = none := by
  rw [boolEnv, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem undeclared_refused : infer ext boolEnv 0 .safe 4 [] (.const natName []) = none := by
  rw [boolEnv, Env.foldl_extend_empty]; cases ext <;> decide +kernel

theorem nat_lit_core_refused : infer false natEnvI 0 .safe 4 [] (.lit (.natVal 2)) = none := by
  rw [natEnvI, Env.foldl_extend_empty]; decide +kernel

theorem nat_lit_undeclared_refused :
    infer true boolEnv 0 .safe 4 [] (.lit (.natVal 2)) = none := by
  rw [boolEnv, Env.foldl_extend_empty]; decide +kernel

end Mettapedia.Languages.Lean.Spec.InferControls
