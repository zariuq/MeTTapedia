module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSubstitute
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductClosed
public import Mettapedia.Languages.Lean.Spec.ProjectionShapes

/-!
# Fitted substitutions for open observations

The target interprets a source declaration by a family of
observations typed at its declared domain. A definition has
exactly the observations of its value. Related substitutions
share these observations and supply genuine typed congruence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)
open Lean4Lean (VLevel)

namespace ProductObservation

open ShapeLogRelCore (SafeCtx SubstCongr ShapeModel)
open ProjectionShapes (Constant)
variable {w : Target} {A D x y a : Expr} {i : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ τ : Subst}
variable {Γ : List LocalDecl} {u v : VLevel} {c : Constant}

abbrev Target.judges (w : Target) := Revision.Derives w.theory w.levels .safe
abbrev Target.safe (w : Target) := SafeCtx w.theory w.levels
abbrev Target.model (w : Target) (c : Constant) := ShapeModel c false w.theory

structure Fits (w : Target) (C : Interpretation) (Γ : List LocalDecl)
    (ρ : Environment) (σ : Subst) : Prop where
  variableAt : ∀ ⦃i A⦄, LocalTyLookup Γ i A → Realizes w (ρ i) (Read w C ρ σ A)
  value : ∀ ⦃i v A⦄, LocalValLookup Γ i v A → ρ i = Read w C ρ σ v

structure Pair (w : Target) (C : Interpretation) (Γ : List LocalDecl)
    (ρ : Environment) (σ τ : Subst) : Prop where
  sealed : Sealed w ρ
  first : Fits w C Γ ρ σ
  second : Fits w C Γ ρ τ
  terms : SubstCongr w.theory w.levels w.locals σ τ Γ

theorem Fits.assume (outer : Fits w C Γ ρ σ) (input : Realizes w X (Read w C ρ σ A)) :
    Fits w C (.cdecl A :: Γ) (push ρ X) (σ.cons x) := by
  constructor
  · intro i D h
    cases h with
    | zeroC => rw [Read.shift]; exact input
    | succ earlier => rw [Read.shift]; exact outer.variableAt earlier
  · intro i v D h
    cases h with
    | succ earlier => rw [Read.shift]; exact outer.value earlier

theorem Fits.define (outer : Fits w C Γ ρ σ) (input : Realizes w X (Read w C ρ σ A))
    (eq : X = Read w C ρ σ a) :
    Fits w C (.ldecl A a :: Γ) (push ρ X) (σ.cons x) := by
  constructor
  · intro i D h
    cases h with
    | zeroL => rw [Read.shift]; exact input
    | succ earlier => rw [Read.shift]; exact outer.variableAt earlier
  · intro i v D h
    cases h with
    | zero => rw [Read.shift]; exact eq
    | succ earlier => rw [Read.shift]; exact outer.value earlier

variable (model : w.model c) (pair : Pair w C Γ ρ σ τ)
include model pair

theorem Pair.left : Pair w C Γ ρ σ σ :=
  ⟨pair.sealed,pair.first,pair.first,pair.terms.left_self model⟩

theorem Pair.right : Pair w C Γ ρ τ τ :=
  ⟨pair.sealed,pair.second,pair.second,pair.terms.right_self model⟩

theorem Pair.symm : Pair w C Γ ρ τ σ :=
  ⟨pair.sealed,pair.second,pair.first,pair.terms.symm model⟩

theorem Pair.assume (dom : w.judges Γ A A (.sort u))
    (arg : w.typed x y (esubst σ A)) (closed : Closed w X)
    (input : Realizes w X (Read w C ρ σ A)) (other : Realizes w X (Read w C ρ τ A)) :
    Pair w C (.cdecl A :: Γ) (push ρ X) (σ.cons x) (τ.cons y) :=
  ⟨pair.sealed.push closed,pair.first.assume input,pair.second.assume other,
    pair.terms.cons_cdecl model dom arg⟩

theorem Pair.define (dom : w.judges Γ A A (.sort u)) (val : w.judges Γ a a A)
    (left : w.typed x (esubst σ a) (esubst σ A)) (right : w.typed y (esubst τ a) (esubst τ A))
    (closed : Closed w X) (input : Realizes w X (Read w C ρ σ A))
    (other : Realizes w X (Read w C ρ τ A))
    (seen : X = Read w C ρ σ a) (again : X = Read w C ρ τ a) :
    Pair w C (.ldecl A a :: Γ) (push ρ X) (σ.cons x) (τ.cons y) :=
  ⟨pair.sealed.push closed,pair.first.define input seen,pair.second.define other again,
    pair.terms.cons_ldecl model dom val left right⟩

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
