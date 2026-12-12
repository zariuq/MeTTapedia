module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceTable

/-! # Controls: an eta-like row, read by the capture convention and compiled by contraction

The row `λx. M x ~> M` captures `M` under the binder of `λx` and uses it outside every binder. Its value is lowered
past that binder, and the row has no reduct when the value uses the bound variable. The contraction wrapper the
compiler emits for the row fires exactly when the row does.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.EtaContractionControls
open Mettapedia.OSLF.MeTTaIL
open Syntax

/-- An eta-like row without a binding declaration: `λx. M x` contracts to `M`. -/
def etaRow : RewriteRule :=
  { name := "eta", typeContext := [], premises := [],
    left := .apply "lam" [.lambda none (.apply "app" [.fvar "M", .bvar 0])], right := .fvar "M" }

/-- A constant function body. -/
def constant : Pattern := .apply "c" []

/-- `λx. c x`: the applied function does not use the bound variable. -/
def etaOfConstant : Pattern := .apply "lam" [.lambda none (.apply "app" [constant, .bvar 0])]

/-- `λx. x x`: the applied function is the bound variable itself. -/
def selfApplication : Pattern := .apply "lam" [.lambda none (.apply "app" [.bvar 0, .bvar 0])]

theorem etaRow_direct : Uniform.DirectLeftMatching.admits etaRow = true := by decide

/-- The row uses its value above its capture, so the plain scope-correct applier does not read it. -/
theorem etaRow_not_read_by_capture : ReferenceStep.readsByCapture etaRow = false := by decide

/-- The compiler's contraction class admits the row. -/
theorem etaRow_contraction_class : contractionClass etaRow = true := by decide

theorem etaRow_matches_constant : ReferenceStep.matchRule etaRow etaOfConstant = [[("M", constant)]] := by decide

theorem etaRow_matches_self : ReferenceStep.matchRule etaRow selfApplication = [[("M", .bvar 0)]] := by decide

theorem etaRow_reduct_constant : ReferenceStep.ruleReduct? etaRow [("M", constant)] = some constant := by decide

theorem etaRow_no_reduct_self : ReferenceStep.ruleReduct? etaRow [("M", .bvar 0)] = none := by decide

/-- A value that refers to a binder outside the one it leaves is lowered past it. -/
theorem etaRow_lowers_outer_reference :
    ReferenceStep.ruleReduct? etaRow [("M", .lambda none (.bvar 2))] = some (.lambda none (.bvar 1)) := by decide

/-- A value that uses the binder it leaves, from under a binder of its own, has no reduct. -/
theorem etaRow_no_reduct_inner_use : ReferenceStep.ruleReduct? etaRow [("M", .lambda none (.bvar 1))] = none := by
  decide

/-- **Positive, reference**: the row contracts `λx. c x` to `c`. -/
theorem eta_fires_constant (t : Pattern) : Administration.Fires etaRow etaOfConstant t ↔ t = constant := by
  simp only [Administration.Fires, etaRow_matches_constant, List.mem_singleton, exists_eq_left,
    etaRow_reduct_constant, Option.some.injEq]
  exact ⟨fun fired => fired.2.symm, fun same => ⟨rfl, same.symm⟩⟩

/-- **Negative, reference**: the row does not contract `λx. x x`, whose function is the bound variable. -/
theorem eta_refuses_self (t : Pattern) : ¬ Administration.Fires etaRow selfApplication t := by
  rintro ⟨-, bindings, matched, reduced⟩
  rw [etaRow_matches_self, List.mem_singleton] at matched
  subst matched
  rw [etaRow_no_reduct_self] at reduced
  cases reduced

/-- **Positive, compiled**: the contraction wrapper contracts `λx. c x` under any continuation, returning it once. -/
theorem wrapped_eta_fires_constant (n : Layout) (i : Nat) (sort : String) (k out : Pattern) :
    Administration.Fires (contractionRule n etaRow i sort (n.wrapperName etaRow))
        (.apply (n.reduce sort) [etaOfConstant, k]) out ↔ out = .apply (n.eval sort) [constant, k] := by
  rw [undeclared_fires_iff n etaRow i sort rfl rfl etaRow_direct]
  constructor
  · rintro ⟨u, fired, rfl⟩
    rw [(eta_fires_constant u).mp fired]
  · rintro rfl
    exact ⟨constant, (eta_fires_constant constant).mpr rfl, rfl⟩

/-- **Negative, compiled**: the contraction wrapper does not contract `λx. x x` under any continuation. -/
theorem wrapped_eta_refuses_self (n : Layout) (i : Nat) (sort : String) (k out : Pattern) :
    ¬ Administration.Fires (contractionRule n etaRow i sort (n.wrapperName etaRow))
        (.apply (n.reduce sort) [selfApplication, k]) out := by
  rw [undeclared_fires_iff n etaRow i sort rfl rfl etaRow_direct]
  rintro ⟨u, fired, -⟩
  exact eta_refuses_self u fired

#print axioms etaRow_not_read_by_capture
#print axioms etaRow_contraction_class
#print axioms eta_fires_constant
#print axioms eta_refuses_self
#print axioms wrapped_eta_fires_constant
#print axioms wrapped_eta_refuses_self
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.EtaContractionControls
