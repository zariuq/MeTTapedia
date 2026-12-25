module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.MultiBlockPowers
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Enumeration
public import Mettapedia.UniversalAlgebra.FiniteSeparation.OneHoleLaws.RotationIncomplete
public import Mathlib.Computability.Primrec.List

/-!
# Comb laws with decidable derivability and finite separation

If a law has the finite separation property, both derivability and finite separation are decidable
(`computable_of_finSepM_iff_not_derives`).

* `multiBlock_decidable`, `multiBlock_mirror_decidable`: power words with several blocks.
* `combCovered_decidable`: the words of `CombLaws.Classification`.
* `oneHole_laws_contrast`: the law of `x³y³` has the property, while `rotationGapLaw` lacks it even
  after its rotations are added.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Decidability

open Magma.Enumeration Magma CombLaws.Quadratic Magma.MirrorAndRotation
open CombLaws.MultiBlockPowers OneHoleLaws.RotationIncomplete

/-! ## Finite separation and derivability together -/

/-- For the comb laws `x ≈ x · x₀^{a₀} ⋯ x_{m-1}^{a_{m-1}}`, derivability and finite separation are
decidable. -/
theorem multiBlock_decidable (exps : List ℕ) (hne : exps ≠ []) (hpos : ∀ a ∈ exps, 0 < a) :
    ComputablePred (fun p : MagmaTerm × MagmaTerm => Derives [lawW (multiBlockWord exps)] p.1 p.2) ∧
    ComputablePred (fun p : MagmaTerm × MagmaTerm => FinSepM [lawW (multiBlockWord exps)] p.1 p.2) :=
  computable_of_finSepM_iff_not_derives [lawW (multiBlockWord exps)] (multiBlock_finSep_iff exps hne hpos)

theorem multiBlock_mirror_decidable (exps : List ℕ) (hne : exps ≠ []) (hpos : ∀ a ∈ exps, 0 < a) :
    ComputablePred (fun p : MagmaTerm × MagmaTerm => Derives (mirrorLaws [lawW (multiBlockWord exps)]) p.1 p.2) ∧
    ComputablePred (fun p : MagmaTerm × MagmaTerm => FinSepM (mirrorLaws [lawW (multiBlockWord exps)]) p.1 p.2) :=
  computable_of_finSepM_iff_not_derives (mirrorLaws [lawW (multiBlockWord exps)]) (multiBlock_mirror_finSep_iff exps hne hpos)

/-- The same for the words of `CombLaws.Classification`. -/
theorem combCovered_decidable {m : ℕ} (w : List (Fin m)) (hne : w ≠ []) (hc : CombCovered w) :
    ComputablePred (fun p : MagmaTerm × MagmaTerm => Derives [lawW w] p.1 p.2) ∧
    ComputablePred (fun p : MagmaTerm × MagmaTerm => FinSepM [lawW w] p.1 p.2) :=
  computable_of_finSepM_iff_not_derives [lawW w] (comb_finSep_iff w hne hc)

/-- Two laws compared. For the right-comb law of `x³ y³`, finite separation is the complement of
derivability and is computable. For `rotationGapLaw : x ≈ (x ⋆ y) ⋆ ((y ⋆ y) ⋆ (y ⋆ y))`, the pair
`(rotationGapLeft, rotationGapRight)` is identified in all finite models but is not derivable from
the law and its rotations. -/
theorem oneHole_laws_contrast :
    (ComputablePred (fun p : MagmaTerm × MagmaTerm => FinSepM [lawW w_x3y3] p.1 p.2)) ∧
    (¬ FinSepM [rotationGapLaw] rotationGapLeft rotationGapRight ∧ ¬ Derives ([rotationGapLaw] ++ rotationGapRotations) rotationGapLeft rotationGapRight) :=
  ⟨(multiBlock_decidable [3, 3] (by decide) (by decide)).2,
   ⟨rotationGap_not_finSepM, rotationGap_not_derives⟩⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Decidability
