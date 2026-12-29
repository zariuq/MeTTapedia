module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductEqualityModel

/-!
# Neutral equality transport does not inspect the minor

Any observation of a fully applied recursor gives a typed
comparison of the supplied indices at their actual carrier.
The conclusion holds with arbitrary subsequent arguments and
does not ask for a typing derivation of the surrounding call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)
open Lean4Lean (VLevel recName)

namespace ProductObservation

open ProjectionShapes (Constant)
variable {w : Target} {A D x y z a : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ : Subst}
variable {u v : VLevel} {c : Constant} {f : Operation}

theorem Apply.left (le : X ≤ Y) : Apply w X x Z ≤ Apply w Y x Z := by
  rintro p ⟨D,a,I,seen,typed,inputs⟩
  exact ⟨D,a,I,le _ seen,typed,inputs⟩

theorem Continuous.consume (op : Continuous w f) (closed : Closed w X)
    (fn : Y ≤ ProductObservation.bind w C A f ρ σ) (a : Expr) :
    Apply w Y a X ≤ f (push ρ X) (σ.cons a) :=
  fun _ read => op.contract closed (Apply.left fn _ read)

theorem Read.head {terms : List Expr} (seen : Read w C ρ σ (x.appN terms) p) :
    ∃ r, Read w C ρ σ x r := by
  induction terms generalizing x with
  | nil => exact ⟨p,seen⟩
  | cons a xs ih =>
    obtain ⟨r,h⟩ := ih (x := .app x a) seen
    rw [Read] at h
    obtain ⟨_,_,_,row,_⟩ := h
    exact ⟨_,row⟩

namespace Equality

open EqualityShapes (motive minorTy)
variable {M h : Expr} {terms : List Expr} (data : Basis w c (meaning w C))
    (env : Sealed w ρ)
include data env

theorem indices (seen : Read w (meaning w C) ρ σ
    ((EqualityRecursion.call v u A x M z y h).appN terms) p) :
    w.typed (esubst σ x) (esubst σ y) (esubst σ A) := by
  obtain ⟨q,read⟩ := Read.head seen
  have C6 : Continuous w (finish w (meaning w C)) := guard_continuous
  have C5 := C6.bind (C := meaning w C) (proofType u)
  have C4 := C5.bind (C := meaning w C) (.bvar 3)
  have C3 := C4.bind (C := meaning w C) (minorTy u)
  have C2 := C3.bind (C := meaning w C) (motive v u)
  have C1 := C2.bind (C := meaning w C) (.bvar 0)
  have start : meaning w C (recName eqName) [v,u] ≤ operation w (meaning w C) v u ρ σ :=
    fun p h => by rw [← active data]; exact h
  have valid := Read.closed data.stable env σ
  have first := C1.consume (valid A) start (esubst σ A)
  have second := C2.consume (valid x) first (esubst σ x)
  have third := C3.consume (valid M) second (esubst σ M)
  have fourth := C4.consume (valid z) third (esubst σ z)
  have fifth := C5.consume (valid y) fourth (esubst σ y)
  have sixth := C6.consume (valid h) fifth (esubst σ h)
  exact (sixth q read).1

theorem stuck (apart : ¬ w.typed (esubst σ x) (esubst σ y) (esubst σ A)) :
    Read w (meaning w C) ρ σ ((EqualityRecursion.call v u A x M z y h).appN terms) = silent := by
  funext p
  apply propext
  exact ⟨fun seen => apart (indices data env seen),fun bad => False.elim bad⟩

end Equality

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
