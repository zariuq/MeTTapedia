module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductWitnesses
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductApproximation

/-!
# Observations of open operations

An open operation can be given by a term or by a primitive action
on a valuation. Both forms use the same abstraction over a typed
binder. The support and monotonicity laws ensure that this
abstraction can recover the observation supplied by an actual call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)

namespace ProductObservation

abbrev Operation := Environment → Subst → Data

abbrev observe (w : Target) (C : Interpretation) (x : Expr) : Operation :=
  fun ρ σ => Read w C ρ σ x

def bind (w : Target) (C : Interpretation) (A : Expr) (f : Operation) : Operation :=
  fun ρ σ => Function w (esubst σ A) (Read w C ρ σ A)
    (fun X a => f (push ρ X) (σ.cons a))

structure Continuous (w : Target) (f : Operation) : Prop where
  closed : ∀ ⦃ρ⦄, Sealed w ρ → ∀ σ, Closed w (f ρ σ)
  mono : ∀ ⦃ρ ν⦄, Includes ρ ν → ∀ σ, f ρ σ ≤ f ν σ
  supported : ∀ ⦃seed ρ R⦄, SupportedEnv seed ρ R → ∀ σ,
    Supported seed (f ρ σ) (fun I => f (R I) σ)

def Models (w : Target) (C : Interpretation) (Γ : List LocalDecl)
    (f g : Operation) (T : Expr) :=
  ∀ ⦃ρ σ τ⦄, Pair w C Γ ρ σ τ →
    f ρ σ = g ρ τ ∧ Realizes w (f ρ σ) (Read w C ρ σ T)

open ProjectionShapes (Constant)
variable {w : Target} {A x a : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ ν : Environment} {σ τ : Subst}
variable {Γ : List LocalDecl} {c : Constant} {T : Expr} {f g : Operation}

theorem Continuous.term (ok : Stable w C) (x : Expr) : Continuous w (observe w C x) :=
  ⟨fun _ h σ => Read.closed ok h σ x,fun _ _ h σ => Read.mono h σ x,
    fun _ _ _ h σ => Read.supported h σ x⟩

theorem Models.self (model : w.model c) (h : Models w C Γ f g T) : Models w C Γ f f T := by
  intro ρ σ τ pair
  exact ⟨(h pair).1.trans (h (pair.right model)).1.symm,(h pair).2⟩

theorem Continuous.increase (h : Continuous w f) (le : Includes ρ ν) (σ : Subst) :
    bind w C A f ρ σ ≤ bind w C A f ν σ := by
  intro p seen
  cases p with
  | row s =>
    cases s with
    | value =>
      rw [bind,Function] at seen ⊢
      exact Accepts.mono seen (Read.mono le σ A)
        (fun J a => h.mono (le.push (X := Given w J) (Y := Given w J) (fun _ x => x)) (σ.cons a))
    | type => exact False.elim seen
  | _ => exact False.elim seen

theorem Continuous.bind (h : Continuous w f) (A : Expr) :
    Continuous w (ProductObservation.bind w C A f) := by
  constructor
  · intro ρ env σ
    exact Function.closed (fun J a => h.closed (env.push (Given.closed _ J)) (σ.cons a))
  · exact fun _ _ le σ => h.increase le σ
  · intro seed ρ R env σ
    refine ⟨fun _ _ le => h.increase (env.increase le) σ,?_⟩
    intro p seen
    cases p with
    | row s =>
      cases s with
      | value =>
        simp only [ProductObservation.bind,Function] at seen ⊢
        exact Supported.binder (Read.supported env σ A)
          (fun J a => h.supported (env.push (Supported.constant _ (Given w J))) (σ.cons a)) seen
      | type => exact False.elim seen
    | _ => exact False.elim seen

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
