module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductPath
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductGuard

/-!
# Reading the arguments already supplied by a telescope

The earlier observations and terms can be recovered after
dropping the last local declaration. Application to the entry
at that position is then exactly the observation of the body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst)
open Lean4Lean (VLevel)

namespace ProductObservation

open ShapeLogRelCore (SubstCongr)
open ProjectionShapes (Constant)
variable {w : Target} {A : Expr} {i : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ : Subst}
variable {Γ : List LocalDecl} {u : VLevel} {c : Constant} {T : Expr} {f : Operation}

def older (ρ : Environment) : Environment := fun i => ρ (i+1)

theorem restore (ρ : Environment) : push (older ρ) (ρ 0) = ρ := by
  funext i
  cases i <;> rfl

theorem Read.previous (ρ : Environment) (σ : Subst) (A : Expr) :
    Read w C ρ σ A.lift = Read w C (older ρ) (tail σ) A := by
  have move := Read.shift (w := w) (C := C) (ρ := older ρ) (σ := tail σ) (ρ 0) (σ 0) A
  rwa [restore,tail_cons] at move

theorem Fits.older {d : LocalDecl} (fit : Fits w C (d :: Γ) ρ σ) :
    Fits w C Γ (ProductObservation.older ρ) (tail σ) where
  variableAt _ _ atom := by
    have read := fit.variableAt (.succ atom)
    rw [Read.previous] at read
    exact read
  value _ _ _ atom := by
    have read := fit.value (.succ atom)
    rw [Read.previous] at read
    exact read

variable (model : w.model c) (pair : Pair w C (.cdecl A :: Γ) ρ σ σ)
include model pair

theorem Pair.before : Pair w C Γ (older ρ) (tail σ) (tail σ) := by
  have ctx : w.safe Γ := by
    cases pair.terms.ctx
    assumption
  exact ⟨fun i => pair.sealed (i+1),pair.first.older,pair.second.older,
    SubstCongr.of_self model ctx (previous (w := w) pair.terms.left)⟩

theorem Pair.call (op : Continuous w f) (valid : Models w C (.cdecl A :: Γ) f f T) :
    Apply w (bind w C A f (older ρ) (tail σ)) (σ 0) (ρ 0) = f ρ σ := by
  have typed := pair.terms.left.bvar .zeroC
  rw [shift] at typed
  have input := pair.first.variableAt .zeroC
  rw [Read.previous] at input
  obtain ⟨u,dom⟩ : ∃ u, w.judges Γ A A (.sort u) := by
    cases pair.terms.ctx with
    | cdecl _ h => exact ⟨_,h⟩
  have eq := Models.apply model op dom valid (pair.before model) typed (pair.sealed 0) input
  rwa [restore,tail_cons] at eq

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
