module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSemantics

/-!
# Simultaneous substitution through all observations

The syntax assigned to a variable and the family of probes it
supplies are transported together. The same induction works for
renaming and substitution. Renaming supplies the shift needed
to extend a substitution under both kinds of binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)

namespace ProductObservation

open NatWeakHead
variable {w : Target} {B x a b : Expr} {i j : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ ν : Environment} {σ τ : Subst}
variable {θ : Subst}

/-- The outer substitution is applied after the inner one. -/
def Follows (w : Target) (C : Interpretation) (θ : Subst) (ρ : Environment) (σ : Subst)
    (ν : Environment) (τ : Subst) :=
  ∀ i, Read w C ρ σ (θ i) = ν i ∧ esubst σ (θ i) = τ i

theorem Follows.term (h : Follows w C θ ρ σ ν τ) (x : Expr) :
    esubst σ (esubst θ x) = esubst τ x := by
  rw [esubst_comp]
  exact esubst_congr (fun i => (h i).2) x

theorem Follows.body (h : Follows w C θ ρ σ ν τ) (B : Expr) :
    esubst σ.lift (esubst θ.lift B) = esubst τ.lift B := by
  rw [esubst_comp,← esubst_comp_lift]
  exact congrArg (fun s : Subst => esubst s.lift B) (funext fun i => (h i).2)

private theorem read_under {R : Subst → Environment → Subst → Environment → Subst → Prop}
    (variableAt : ∀ ⦃θ ρ σ ν τ⦄, R θ ρ σ ν τ → Follows w C θ ρ σ ν τ)
    (extend : ∀ ⦃θ ρ σ ν τ⦄, R θ ρ σ ν τ → ∀ X a,
      R θ.lift (push ρ X) (σ.cons a) (push ν X) (τ.cons a))
    (h : R θ ρ σ ν τ) (e : Expr) : Read w C ρ σ (esubst θ e) = Read w C ν τ e := by
  induction e generalizing θ ρ σ ν τ with
  | bvar i => exact (variableAt h i).1
  | sort | const | proj => rfl
  | lit l => cases l <;> rfl
  | app _ _ fn arg => rw [esubst,Read,Read,fn h,arg h,(variableAt h).term]
  | lam _ _ dom body =>
    rw [esubst,Read,Read,(variableAt h).term,dom h]
    exact congrArg (Function w _ _) (funext fun X => funext fun a => body (extend h X a))
  | forallE _ _ dom body =>
    rw [esubst,Read,Read,(variableAt h).term,(variableAt h).body,dom h]
    exact congrArg (Product w _ _ _) (funext fun X => funext fun a => body (extend h X a))
  | letE _ _ _ _ val body =>
    rw [esubst,Read,Read,(variableAt h).term,val h]
    exact body (extend h _ _)

theorem Read.shift (X : Data) (a e : Expr) :
    Read w C (push ρ X) (σ.cons a) e.lift = Read w C ρ σ e := by
  let R : Subst → Environment → Subst → Environment → Subst → Prop :=
    fun θ ρ σ ν τ => ∀ i, ∃ j, θ i = .bvar j ∧ ρ j = ν i ∧ σ j = τ i
  rw [Expr.lift,liftN_eq_esubst,Subst.liftAt_zero]
  refine read_under (R := R) ?_ ?_ (fun i => ⟨i+1,rfl,rfl,rfl⟩) e
  · intro θ ρ σ ν τ h i
    obtain ⟨j,eq,val,term⟩ := h i
    rw [eq]
    exact ⟨val,term⟩
  · intro θ ρ σ ν τ h Y b i
    cases i with
    | zero => exact ⟨0,rfl,rfl,rfl⟩
    | succ i =>
      obtain ⟨j,eq,val,term⟩ := h i
      exact ⟨j+1,by rw [Subst.lift,eq,Expr.lift,Expr.lift_bvar],val,term⟩

theorem Read.substitute (h : Follows w C θ ρ σ ν τ) (e : Expr) :
    Read w C ρ σ (esubst θ e) = Read w C ν τ e := by
  refine read_under (R := Follows w C) (fun _ _ _ _ _ h => h) ?_ h e
  intro θ ρ σ ν τ h X a i
  cases i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i =>
    rw [Subst.lift,Read.shift,lift_esubst_cons]
    exact h i

theorem Read.inst (B x : Expr) :
    Read w C ρ σ (B.inst x) =
      Read w C (push ρ (Read w C ρ σ x)) (σ.cons (esubst σ x)) B := by
  rw [inst_eq_esubst,Subst.liftAt_zero]
  apply Read.substitute
  intro i
  cases i <;> exact ⟨rfl,rfl⟩

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
