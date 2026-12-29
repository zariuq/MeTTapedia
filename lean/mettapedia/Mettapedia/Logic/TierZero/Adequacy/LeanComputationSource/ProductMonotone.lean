module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSemantics

/-!
# Monotonicity in the available observations

Input families can grow while the syntactic assignment stays
fixed. Under a local definition the added family consists of
all observations of its value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)

namespace ProductObservation

variable {w : Target} {A D x a : Expr} {i : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ ν : Environment} {σ : Subst}
variable {f g : Data → Expr → Data}

def Includes (ρ ν : Environment) := ∀ i ⦃p⦄, ρ i p → ν i p

theorem Includes.same (ρ : Environment) : Includes ρ ρ := fun _ _ h => h

theorem Includes.push (before : Includes ρ ν) (here : X ≤ Y) :
    Includes (ProductObservation.push ρ X) (ProductObservation.push ν Y) := by
  intro i
  cases i with
  | zero => exact fun p h => here p h
  | succ i => exact fun _ h => before i h

theorem Response.mono (h : Response s p X) (more : X ≤ Y) : Response s p Y := by
  cases s with
  | value => exact more p h
  | type =>
    obtain ⟨_,kind,read⟩ := h
    exact ⟨_,kind,more _ read⟩

theorem Accepts.mono (h : Accepts w s A X f D x I p)
    (dom : X ≤ Y) (inside : ∀ J a, f (Given w J) a ≤ g (Given w J) a) :
    Accepts w s A Y g D x I p := by
  obtain ⟨path,term,J,enough,valid,read⟩ := h
  exact ⟨path,term,J,enough,valid.mono dom,fun a arg => (read a arg).mono (inside J a)⟩

theorem Read.mono (before : Includes ρ ν) (σ : Subst) (e : Expr) :
    Read w C ρ σ e ≤ Read w C ν σ e := by
  induction e generalizing ρ ν σ with
  | bvar i => exact fun _ h => before i h
  | sort | const | proj => exact fun _ h => h
  | lit l => cases l <;> exact fun _ h => h
  | app _ _ fn arg =>
    rintro p ⟨D,x,I,read,term,input⟩
    exact ⟨D,x,I,fn before σ _ read,term,fun q h => arg before σ q (input h)⟩
  | lam _ _ dom body =>
    intro p seen
    cases p with
    | row s =>
      cases s with
      | value =>
        rw [Read,Function] at seen ⊢
        exact Accepts.mono seen (dom before σ)
          (fun J a => body (before.push (X := Given w J) (Y := Given w J) (fun _ h => h)) (σ.cons a))
      | type => exact False.elim seen
    | _ => exact False.elim seen
  | forallE _ _ dom body =>
    intro p seen
    cases p with
    | product => exact seen
    | row s =>
      cases s with
      | type =>
        rw [Read,Product] at seen ⊢
        exact Accepts.mono seen (dom before σ)
          (fun J a => body (before.push (X := Given w J) (Y := Given w J) (fun _ h => h)) (σ.cons a))
      | value => exact False.elim seen
    | level => exact False.elim seen
  | letE _ v _ _ val body => exact body (before.push (val before σ)) (σ.cons (esubst σ v))

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
