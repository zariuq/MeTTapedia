module

public import Mettapedia.Languages.MeTTa.Relay.ConstructorLayer
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TelescopeAbstraction

/-!
# The arguments observed by a method

The fields, then the recursive results, form the parameter telescope
of the branch. A caller inspecting the residual expression and one
inspecting the type have different observations. The minimality
statements concern raw syntax over arbitrary substitutions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MethodDemand

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily.IndexedSource.Ground (Raw)
open TelescopeAbstraction

variable {n : ℕ}

def arguments : {n : ℕ} → Ctx Nat n → Sub Nat n 0 → List Raw
  | _,.nil,_ => []
  | _,.snoc Γ _,σ => arguments Γ (fun i => σ i.succ) ++ [σ 0]

theorem pass_append (f : Raw) (xs ys : List Raw) :
    ConstructorLayer.pass f (xs ++ ys) = (ConstructorLayer.pass f xs).bind fun u => ConstructorLayer.pass u ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    cases f <;> try rfl
    exact ih _

theorem open_method (Γ : Ctx Nat n) (body : Tm Nat n) (σ : Sub Nat n 0) :
    ConstructorLayer.pass (closeTerm Γ body) (arguments Γ σ) = some (subst σ body) := by
  induction Γ with
  | nil =>
    rw [closeTerm,arguments,ConstructorLayer.pass,subst_empty,liftClosed_zero]
  | snoc Γ A ih =>
    rw [closeTerm,arguments,pass_append,ih,Option.bind_some,subst,ConstructorLayer.pass,ConstructorLayer.pass,subst_open]

theorem same_residual (Γ : Ctx Nat n) (body : Tm Nat n) (σ τ : Sub Nat n 0) :
    ConstructorLayer.pass (closeTerm Γ body) (arguments Γ σ) = ConstructorLayer.pass (closeTerm Γ body) (arguments Γ τ) ↔
      ∀ i ∈ body.freeVariables, σ i = τ i := by
  rw [open_method,open_method,Option.some.injEq,subst_eq_iff_agree_freeVariables]

theorem combined (Γ : Ctx Nat n) (body type : Tm Nat n) (σ τ : Sub Nat n 0) :
    (ConstructorLayer.pass (closeTerm Γ body) (arguments Γ σ) =
      ConstructorLayer.pass (closeTerm Γ body) (arguments Γ τ) ∧ subst σ type = subst τ type) ↔
    ∀ i ∈ body.support ∪ type.support, σ i = τ i := by
  rw [same_residual,subst_eq_iff_agree_freeVariables]
  simp [Tm.mem_support,or_imp,forall_and]

theorem least (Γ : Ctx Nat n) (body type : Tm Nat n) (kept : Finset (Fin n)) :
    (∀ σ τ : Sub Nat n 0, (∀ i ∈ kept, σ i = τ i) →
      ConstructorLayer.pass (closeTerm Γ body) (arguments Γ σ) =
      ConstructorLayer.pass (closeTerm Γ body) (arguments Γ τ) ∧ subst σ type = subst τ type) ↔
    body.support ∪ type.support ⊆ kept := by
  constructor
  · intro test i inScope
    by_contra lost
    let x : Sub Nat n 0 := fun _ => .const `zero
    let y : Sub Nat n 0 := fun j => if j = i then .app (.const `succ) (.const `zero) else .const `zero
    have same := test x y fun j h => by
      have ne : j ≠ i := fun e => lost (e ▸ h)
      simp [x,y,ne]
    have clash := (combined Γ body type x y).mp same i inScope
    simp [x,y] at clash
  · exact fun sub σ τ h => (combined Γ body type σ τ).mpr (fun i used => h i (sub used))

end Mettapedia.Languages.MeTTa.Relay.MethodDemand
