module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductEnvironments
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductMonotone

/-!
# Observations of a typed application

An arrow observation on the function requires an observation
of the product at the function's assigned type. That observation
identifies the domain used for the argument comparison. Its open
result supplies the type of the observed result after substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst)
open Lean4Lean (VLevel)

namespace ProductObservation

open ProjectionShapes (Constant)
variable {w : Target} {A B D x y z a b : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ τ : Subst}
variable {Γ : List LocalDecl} {u : VLevel} {c : Constant}

def Valid (w : Target) (C : Interpretation) (Γ : List LocalDecl) (x y A : Expr) :=
  ∀ ⦃ρ σ τ⦄, Pair w C Γ ρ σ τ →
    Read w C ρ σ x = Read w C ρ τ y ∧ Realizes w (Read w C ρ σ x) (Read w C ρ σ A)

theorem Realizes.request {body : Data → Expr → Data}
    (typed : Realizes w X (Product w A B Y body)) (row : X (.row .value D x I p)) :
    ∃ J r, X (.row .value D x J r) ∧ Supplies (Given w I) J ∧ Tight w r p ∧
      Accepts w .type A Y body D x J r := by
  obtain ⟨_,_,seen,low,kind,read⟩ := typed row
  obtain ⟨J,r,rfl,enough,small⟩ := low.inspect
  cases kind
  exact ⟨J,r,seen,enough,small,read⟩

theorem Realizes.domain {body : Data → Expr → Data}
    (typed : Realizes w X (Product w A B Y body)) (row : X (.row .value D x I p)) :
    w.path A D := by
  obtain ⟨_,_,_,_,_,path,_⟩ := typed.request row
  exact path

theorem Apply.change {body : Data → Expr → Data}
    (typed : Realizes w X (Product w A B Y body)) (same : w.typed a b A) :
    Apply w X a Z = Apply w X b Z := by
  funext p
  apply propext
  constructor
  · rintro ⟨D,x,I,row,hit,used⟩
    have path := typed.domain row
    exact ⟨D,x,I,row,(path.cast same.symm).trans hit,used⟩
  · rintro ⟨D,x,I,row,hit,used⟩
    have path := typed.domain row
    exact ⟨D,x,I,row,(path.cast same).trans hit,used⟩

theorem Apply.typed {body : Data → Expr → Data} (fn : Realizes w X (Product w A B Y body))
    (monotone : ∀ ⦃I R⦄, Given w I ≤ R → ∀ a, body (Given w I) a ≤ body R a)
    (functions : Closed w X) (sealed : Closed w Z) :
    Realizes w (Apply w X a Z) (body Z a) := by
  rintro p ⟨D,x,I,row,arg,input⟩
  have atValue : X (.row .value D a I p) :=
    functions (.relax .same (.inr arg.symm) (Given.supplies _ _) (.refl _)) row
  obtain ⟨J,r,core,demands,tight,_,_,K,same,_,out⟩ := fn.request atValue
  change J = K at same
  subst K
  obtain ⟨q,kind,read⟩ := out a ⟨arg.trans arg.symm,fun _ => rfl⟩
  have use := input.trans sealed demands
  have move : Given w J ≤ Z := fun _ h => use.use sealed h
  exact ⟨r,q,⟨D,a,J,core,arg.trans arg.symm,use⟩,tight,kind,monotone move a _ read⟩

theorem Valid.app (ok : Stable w C) (arg : w.judges Γ a b A)
    (fn : Valid w C Γ x y (.forallE A B)) (input : Valid w C Γ a b A) :
    Valid w C Γ (.app x a) (.app y b) (B.inst a) := by
  intro ρ σ τ pair
  obtain ⟨feq,ft⟩ := fn pair
  have eq := (input pair).1
  rw [Read] at ft
  rw [Read,Read,Read.inst]
  constructor
  · rw [← feq,← eq]
    exact Apply.change ft (pair.terms.congr arg)
  exact Apply.typed ft (fun _ _ h a => Read.mono ((Includes.same ρ).push h) (σ.cons a) B)
    (Read.closed ok pair.sealed σ x) (Read.closed ok pair.sealed σ a)

variable (model : w.model c)
include model

theorem Valid.symm (h : Valid w C Γ x y A) : Valid w C Γ y x A := by
  intro ρ σ τ pair
  refine ⟨(h (pair.symm model)).1.symm,?_⟩
  obtain ⟨eq,typed⟩ := h (pair.left model)
  rwa [← eq]

theorem Valid.trans (first : Valid w C Γ x y A) (next : Valid w C Γ y z A) :
    Valid w C Γ x z A := by
  intro ρ σ τ pair
  obtain ⟨head,typed⟩ := first (pair.left model)
  exact ⟨head.trans (next pair).1,typed⟩

theorem Valid.self (h : Valid w C Γ x y A) : Valid w C Γ x x A :=
  h.trans model (h.symm model)

theorem Valid.convert (ty : Valid w C Γ A B (.sort u)) (terms : Valid w C Γ x y A) :
    Valid w C Γ x y B := by
  intro ρ σ τ pair
  rw [← (ty (pair.left model)).1]
  exact terms pair

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
