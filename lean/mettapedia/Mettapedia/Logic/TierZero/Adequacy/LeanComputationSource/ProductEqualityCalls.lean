module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductEqualityHead

/-!
# Dependent application at all six recursor arguments

Each step uses the fitted observations of the supplied argument
and its actual typing. A full recursor call has precisely the
observations of the guarded operation in this context. On the
reflexive instance the last two inputs are the old index and the
observations of Eq.refl at that index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst)
open Lean4Lean (VLevel)

namespace ProductObservation

open ProjectionShapes (Constant)
open EqualityShapes (motive minorTy)

namespace Equality

variable {w : Target} {C : Interpretation} {c : Constant} {Γ : List LocalDecl} {ρ : Environment}
    {σ : Subst} {u v : VLevel}

variable (basis : Basis w c (meaning w C)) (levels : Levels w v u v u)
include basis levels

theorem call (pair : Pair w (meaning w C) (atProof v u Γ) ρ σ σ) :
    Read w (meaning w C) ρ σ (EqualityShapes.neutral v u) = finish w (meaning w C) ρ σ := by
  have P5 := pair.before basis.model
  have P4 := P5.before basis.model
  have P3 := P4.before basis.model
  have P2 := P3.before basis.model
  have P1 := P2.before basis.model
  have C6 : Continuous w (finish w (meaning w C)) := guard_continuous
  have C5 := C6.bind (C := meaning w C) (proofType u)
  have C4 := C5.bind (C := meaning w C) (.bvar 3)
  have C3 := C4.bind (C := meaning w C) (minorTy u)
  have C2 := C3.bind (C := meaning w C) (motive v u)
  have C1 := C2.bind (C := meaning w C) (.bvar 0)
  rw [← pair.call basis.model C6 (last basis),← P5.call basis.model C5 (proof basis levels),
    ← P4.call basis.model C4 (second basis levels),← P3.call basis.model C3 (minor basis levels),
    ← P2.call basis.model C2 (family basis levels),← P1.call basis.model C1 (first basis levels)]
  simp only [EqualityShapes.neutral,Expr.appN,Read]
  rw [active basis v u (older (older (older (older (older (older ρ))))))
    (tail (tail (tail (tail (tail (tail σ))))))]
  rfl

abbrev repeated (ρ : Environment) (σ : Subst) (u : VLevel) (w : Target) (C : Interpretation) :=
  push (push ρ (ρ 2)) (Read w C ρ σ (loop u))

abbrev repeatAt (σ : Subst) (u : VLevel) := (σ.cons (σ 2)).cons (esubst σ (loop u))

theorem diagonal (pair : Pair w (meaning w C) (atMinor v u Γ) ρ σ σ) :
    Pair w (meaning w C) (atProof v u Γ) (repeated ρ σ u w (meaning w C))
      (repeatAt σ u) (repeatAt σ u) := by
  have index : Prepared w (meaning w C) (atMinor v u Γ) (.bvar 2) (.bvar 2) (.bvar 3) :=
    .var (.succ (.succ .zeroC))
  have read := (index.2 pair).2
  have added := pair.assume basis.model (other (v := v) (u := u) (Γ := Γ) (C := meaning w C)).1
    (pair.terms.congr index.1) (pair.sealed 2) read read
  have refl := reflexive (Γ := Γ) basis levels
  have seen := (refl.2 pair).2
  exact added.assume basis.model (major basis levels).1 (pair.terms.congr refl.1)
    (Read.closed basis.stable pair.sealed σ (loop u)) seen seen

theorem reflexive_call (pair : Pair w (meaning w C) (atMinor v u Γ) ρ σ σ) :
    Read w (meaning w C) ρ σ (EqualityShapes.redex v u) = ρ 0 := by
  have whole := diagonal basis levels pair
  have read := call basis levels whole
  have original := pair.first.variableAt (i := 0) .zeroC
  have term := pair.terms.left.bvar (i := 2) (.succ (.succ .zeroC))
  refine read.trans ?_
  exact guard_keeps term (pair.sealed 0) original

end Equality

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
