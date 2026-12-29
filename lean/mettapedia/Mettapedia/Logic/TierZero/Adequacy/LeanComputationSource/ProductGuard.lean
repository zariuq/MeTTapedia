module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSelection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductOperators

/-!
# A typed guard for the projection of a minor premise

The guard asks for a typed comparison of the two indices at
their actual carrier. The selected observations must be typed
at the actual target of the motive. Under related substitutions
the carrier and both indices move by typed congruence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)
open Lean4Lean (VLevel)

namespace ProductObservation

variable {w : Target} {A x y a b : Expr} {i : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ ν : Environment} {σ τ : Subst}
variable {Γ : List LocalDecl} {u v : VLevel} {T : Expr}

def guard (w : Target) (C : Interpretation) (A x y T : Expr) (i : Nat) : Operation :=
  fun ρ σ p => w.typed (esubst σ x) (esubst σ y) (esubst σ A) ∧
    Select w (ρ i) (Read w C ρ σ T) p

theorem guard_continuous : Continuous w (guard w C A x y T i) := by
  constructor
  · intro ρ _ σ p q low seen
    exact ⟨seen.1,Select.closed _ _ _ low seen.2⟩
  · intro ρ ν step σ p h
    exact ⟨h.1,Select.mono (fun _ q => step i q) (Read.mono step σ T) p h.2⟩
  · intro seed ρ R family σ
    have parts := Supported.select (w := w) (family i) (Read.supported (w := w) (C := C) family σ T)
    refine ⟨fun _ _ h _ seen => ⟨seen.1,parts.increase h _ seen.2⟩,?_⟩
    intro p seen
    obtain ⟨_,input,got⟩ := parts.capture seen.2
    exact ⟨_,input,seen.1,got⟩

theorem guard_change (pair : Pair w C Γ ρ σ τ) (kind : w.judges Γ A A (.sort u))
    (first : w.judges Γ x x A) (second : w.judges Γ y y A) :
    w.typed (esubst σ x) (esubst σ y) (esubst σ A) ↔
      w.typed (esubst τ x) (esubst τ y) (esubst τ A) := by
  have move : w.path (esubst σ A) (esubst τ A) := .one (pair.terms.congr kind)
  have a := pair.terms.congr first
  have b := pair.terms.congr second
  exact ⟨fun h => move.cast ((a.symm.trans h).trans b),
    fun h => (a.trans (move.symm.cast h)).trans b.symm⟩

theorem guard_models (kind : w.judges Γ A A (.sort u)) (first : w.judges Γ x x A)
    (second : w.judges Γ y y A) (result : Valid w C Γ T T (.sort v)) :
    Models w C Γ (guard w C A x y T i) (guard w C A x y T i) T := by
  intro ρ σ τ pair
  constructor
  · funext p
    exact propext (and_congr (guard_change pair kind first second)
      (by rw [(result pair).1]))
  · rintro p ⟨ok,seen⟩
    obtain ⟨r,q,h,less,typeOf,value⟩ := Select.realizes _ _ _ seen
    exact ⟨r,q,⟨ok,h⟩,less,typeOf,value⟩

theorem guard_keeps (eq : w.typed (esubst σ x) (esubst σ y) (esubst σ A))
    (closed : Closed w (ρ i)) (typed : Realizes w (ρ i) (Read w C ρ σ T)) :
    guard w C A x y T i ρ σ = ρ i := by
  funext p
  simp only [guard,Select.full closed typed,eq,true_and]

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
