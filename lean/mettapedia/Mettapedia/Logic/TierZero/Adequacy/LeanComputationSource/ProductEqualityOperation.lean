module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductEqualityPrefix

/-!
# A typed graph for the active equality recursor

A row can be consumed only at a typed argument of its domain.
The last operation checks equality of the indices at the carrier
and restricts the minor to observations supported at the actual
result type. This construction is independent of the equation
that will be checked against it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)

namespace ProductObservation

open ProjectionShapes (Constant)
open EqualityShapes (motive minorTy)

namespace Equality

variable {w : Target} {C : Interpretation} {c : Constant} {Γ : List LocalDecl}
    {u u' v v' : VLevel}

abbrev finish (w : Target) (C : Interpretation) :=
  guard w C (.bvar 5) (.bvar 4) (.bvar 1) output 2

abbrev onProof (w : Target) (C : Interpretation) (u : VLevel) :=
  bind w C (proofType u) (finish w C)
abbrev onOther (w : Target) (C : Interpretation) (u : VLevel) :=
  bind w C (.bvar 3) (onProof w C u)
abbrev onMinor (w : Target) (C : Interpretation) (u : VLevel) :=
  bind w C (minorTy u) (onOther w C u)
abbrev onMotive (w : Target) (C : Interpretation) (v u : VLevel) :=
  bind w C (motive v u) (onMinor w C u)
abbrev onIndex (w : Target) (C : Interpretation) (v u : VLevel) :=
  bind w C (.bvar 0) (onMotive w C v u)
abbrev operation (w : Target) (C : Interpretation) (v u : VLevel) :=
  bind w C (.sort u) (onIndex w C v u)

abbrev proofKind (u : VLevel) := Expr.forallE (proofType u) output
abbrev otherKind (u : VLevel) := Expr.forallE (.bvar 3) (proofKind u)
abbrev minorKind (u : VLevel) := Expr.forallE (minorTy u) (otherKind u)
abbrev motiveKind (v u : VLevel) := Expr.forallE (motive v u) (minorKind u)
abbrev indexKind (v u : VLevel) := Expr.forallE (.bvar 0) (motiveKind v u)

theorem continuous : Continuous w (operation w C v u) :=
  .bind (.bind (.bind (.bind (.bind (.bind guard_continuous _) _) _) _) _) _

variable (basis : Basis w c C)

include basis in
theorem last : Models w C (atProof v u Γ) (finish w C) (finish w C) output :=
  guard_models (u := u) (.bvar (.succ (.succ (.succ (.succ (.succ .zeroC))))))
    (.bvar (.succ (.succ (.succ (.succ .zeroC))))) (.bvar (.succ .zeroC))
    (applied (u := u) (v := v) basis).2

variable (levels : Levels w v u v' u')
include basis levels

theorem proof : Models w C (atOther v u Γ) (onProof w C u) (onProof w C u') (proofKind u) :=
  (major basis levels).bind basis.model (last basis)

theorem second : Models w C (atMinor v u Γ) (onOther w C u) (onOther w C u') (otherKind u) :=
  other.bind basis.model (proof basis levels)

theorem minor : Models w C (atMotive v u Γ) (onMinor w C u) (onMinor w C u') (minorKind u) :=
  (minors basis levels).bind basis.model (second basis levels)

theorem family : Models w C (atIndex u Γ) (onMotive w C v u) (onMotive w C v' u') (motiveKind v u) :=
  (motives basis levels).bind basis.model (minor basis levels)

theorem first : Models w C (atCarrier u Γ) (onIndex w C v u) (onIndex w C v' u') (indexKind v u) :=
  index.bind basis.model (family basis levels)

theorem supported : Models w C Γ (operation w C v u) (operation w C v' u') (eqRecType.instL [v,u]) :=
  (Prepared.sort (C := C) levels.carrier levels.otherCarrier levels.carriers).bind
    basis.model (first basis levels)

end Equality

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
