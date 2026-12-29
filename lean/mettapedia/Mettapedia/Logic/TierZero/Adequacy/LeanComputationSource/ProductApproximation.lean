module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSupports

/-!
# Every observation has support in its free variables

A caller can present the whole observation predicate of an
argument. For any one body observation it suffices to retain
the family of inputs used in obtaining it. This is the direction
needed to construct a function row from a beta contraction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)

namespace ProductObservation

variable {w : Target} {A B a b : Expr} {i : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ : Subst}

def SupportedEnv (seed : Data) (ρ : Environment) (f : Inputs → Environment) :=
  ∀ i, Supported seed (ρ i) (fun I => f I i)

variable {seed : Data} {f : Inputs → Environment} {g : Inputs → Data}

theorem SupportedEnv.increase (h : SupportedEnv seed ρ f) (le : Extends I J) :
    Includes (f I) (f J) := fun i p seen => (h i).increase le p seen

theorem SupportedEnv.push (h : SupportedEnv seed ρ f) (arg : Supported seed X g) :
    SupportedEnv seed (ProductObservation.push ρ X)
      (fun I => ProductObservation.push (f I) (g I)) := by
  intro i
  cases i with
  | zero => exact arg
  | succ i => exact h i

theorem Read.supported (env : SupportedEnv seed ρ f) (σ : Subst) (e : Expr) :
    Supported seed (Read w C ρ σ e) (fun I => Read w C (f I) σ e) := by
  induction e generalizing ρ f σ with
  | bvar i => exact env i
  | sort | const | proj => exact Supported.constant _ _
  | lit l => cases l <;> exact Supported.constant _ _
  | app _ _ fn arg =>
    exact ⟨fun _ _ h => Read.mono (env.increase h) _ _,fun _ seen =>
      Supported.apply (fn env σ) (arg env σ) seen⟩
  | lam A b dom body =>
    refine ⟨fun _ _ h => Read.mono (env.increase h) _ _,?_⟩
    intro p seen
    cases p with
    | row s =>
      cases s with
      | value =>
        simp only [Read,Function] at seen ⊢
        exact Supported.binder (dom env σ)
          (fun J a => body (env.push (Supported.constant _ (Given w J))) (σ.cons a)) seen
      | type => exact False.elim seen
    | _ => exact False.elim seen
  | forallE A b dom body =>
    refine ⟨fun _ _ h => Read.mono (env.increase h) _ _,?_⟩
    intro p seen
    cases p with
    | product => exact ⟨Empty,empty _,seen⟩
    | row s =>
      cases s with
      | type =>
        simp only [Read,Product] at seen ⊢
        exact Supported.binder (dom env σ)
          (fun J a => body (env.push (Supported.constant _ (Given w J))) (σ.cons a)) seen
      | value => exact False.elim seen
    | level => exact False.elim seen
  | letE _ v _ _ val body => exact body (env.push (val env σ)) (σ.cons (esubst σ v))

theorem Read.restrict (seen : Read w C (push ρ X) σ B p) :
    ∃ I, Supplies X I ∧ Read w C (push ρ (Given w I)) σ B p :=
  (Read.supported (w := w) (C := C)
    (SupportedEnv.push (f := fun _ => ρ) (fun i => Supported.constant X (ρ i))
      (Supported.input w X)) σ B).capture seen

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
