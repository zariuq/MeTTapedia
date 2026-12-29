module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductRefinements

/-!
# Dependent function observations in a target context

An application spends the requests of one arrow row. A lambda
provides such a row if its body provides the answer on every
typed representative of the argument. A dependent product can
be inspected directly or asked to type an answer. Its elementary
inspection retains both the domain and the open codomain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace ProductObservation

open NatShapeLattice (vlevelNonZero)

abbrev Environment := Nat → Data
abbrev Interpretation := Name → List VLevel → Data

def push (ρ : Environment) (X : Data) : Environment
  | 0 => X
  | i+1 => ρ i

def Sealed (w : Target) (ρ : Environment) := ∀ i, Closed w (ρ i)
def Stable (w : Target) (C : Interpretation) := ∀ c ls, Closed w (C c ls)

def Apply (w : Target) (functions : Data) (a : Expr) (argument : Data) : Data := fun answer =>
  ∃ D x I, functions (.row .value D x I answer) ∧ w.typed a x D ∧ Supplies argument I

def Response : Side → Probe → Data → Prop
  | .value,p,X => X p
  | .type,p,X => ∃ q, Kind p q ∧ X q

def Uses (w : Target) (s : Side) (I J : Inputs) :=
  match s with
  | .value => Supplies (Given w I) J
  | .type => I = J

def Representative (w : Target) (s : Side) (D x a : Expr) :=
  w.typed x a D ∧ (s = .type → a = x)

def Accepts (w : Target) (s : Side) (A : Expr) (domain : Data) (body : Data → Expr → Data)
    (D x : Expr) (I : Inputs) (out : Probe) :=
  w.path A D ∧ w.typed x x D ∧
    ∃ J, Uses w s I J ∧ Realizes w (Given w J) domain ∧
      ∀ a, Representative w s D x a → Response s out (body (Given w J) a)

def Function (w : Target) (A : Expr) (domain : Data) (body : Data → Expr → Data) : Data
  | .row .value D x I o => Accepts w .value A domain body D x I o
  | _ => False

def Product (w : Target) (A B : Expr) (domain : Data) (body : Data → Expr → Data) : Data
  | .product D E => Parts w A B D E
  | .row .type D x I o => Accepts w .type A domain body D x I o
  | _ => False

def number (w : Target) (C : Interpretation) : Nat → Data
  | 0 => C natZeroName []
  | n+1 => Apply w (C natSuccName []) (.lit (.natVal n)) (number w C n)

def Read (w : Target) (C : Interpretation) (ρ : Environment) (σ : Subst) : Expr → Data
  | .bvar i => ρ i
  | .sort u => (· = .level (vlevelNonZero u))
  | .const c ls => C c ls
  | .app f x => Apply w (Read w C ρ σ f) (esubst σ x) (Read w C ρ σ x)
  | .lam A b => Function w (esubst σ A) (Read w C ρ σ A)
      (fun X x => Read w C (push ρ X) (σ.cons x) b)
  | .forallE A B => Product w (esubst σ A) (esubst σ.lift B) (Read w C ρ σ A)
      (fun X x => Read w C (push ρ X) (σ.cons x) B)
  | .letE _ v b => Read w C (push ρ (Read w C ρ σ v)) (σ.cons (esubst σ v)) b
  | .lit (.natVal n) => number w C n
  | .lit (.strVal _) | .proj _ _ _ => fun _ => False

variable {w : Target} {D x a : Expr} {i : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ : Subst} {n : Nat}

theorem Sealed.push (prior : Sealed w ρ) (input : Closed w X) :
    Sealed w (ProductObservation.push ρ X) := by
  intro i
  cases i with
  | zero => exact input
  | succ i => exact prior i

theorem Apply.closed (fn : Closed w X) : Closed w (Apply w X a Y) := by
  rintro p q low ⟨D,x,I,read,arg,seen⟩
  exact ⟨D,x,I,fn (.relax .same (.inl rfl) (Given.supplies _ _) low) read,arg,seen⟩

theorem number_closed (ok : Stable w C) : Closed w (number w C n) := by
  cases n with
  | zero => exact ok _ _
  | succ => exact Apply.closed (ok _ _)

theorem number_step : Read w C ρ σ (natLitToConstructor n) = number w C n := by
  cases n <;> rfl

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
