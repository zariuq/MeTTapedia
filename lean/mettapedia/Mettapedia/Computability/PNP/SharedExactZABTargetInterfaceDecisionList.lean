module

public import Mettapedia.Computability.PNP.SharedExactZABTargetInterfaceData
public import Mettapedia.Computability.PNP.ExactVisibleCompressionObstruction
public import Mettapedia.Computability.PNP.ExactVisibleImageBudgetFiniteCovers
public import Mettapedia.Computability.PNP.ExactVisibleImageBudgetLowerBounds
public import Mettapedia.Computability.PNP.ExactVisibleImageBudgetExactVisible

/-!
# P vs NP grassroots: shared exact ZAB decision-list target interface

This module packages the decision-list target data and finite-image
consequences for the shared-basis `(zfeat(z), a, b)` route.
-/

@[expose] public section

namespace Mettapedia.Computability.PNP
section

variable {Z : Type*} {p r k : ℕ} {Index : Type*}

theorem SharedExactZABDecisionListTargetData.compressionTarget
    {zfeat : Z → BitVec r}
    {features : Fin p → AffineColumnCode (r + (k + k))}
    {G : ExactVisibleSwitchedFamily Z k Index}
    (h :
      SharedExactZABDecisionListTargetData
        (Z := Z) (p := p) (r := r) (k := k) (Index := Index) zfeat features G) :
    ExactVisibleCompressionTarget (Z := Z) (k := k) (Index := Index) G (p + 1) := by
  exact exactVisibleCompressionTarget_of_realizedBySharedExactZABAffineDecisionListFamily
    (Z := Z) (p := p) (r := r) (k := k) zfeat features h.realized

theorem SharedExactZABDecisionListTargetData.finitePredictorCover
    {zfeat : Z → BitVec r}
    {features : Fin p → AffineColumnCode (r + (k + k))}
    {G : ExactVisibleSwitchedFamily Z k Index}
    (h :
      SharedExactZABDecisionListTargetData
        (Z := Z) (p := p) (r := r) (k := k) (Index := Index) zfeat features G) :
    G.FinitePredictorCover (2 ^ (p + 1)) := by
  exact
    (exactVisibleCompressionTarget_iff_finitePredictorCover
      (Z := Z) (k := k) (s := p + 1) (Index := Index) (G := G)).mp
      h.compressionTarget

theorem SharedExactZABDecisionListTargetData.finiteIndexRepresentativeCover
    {zfeat : Z → BitVec r}
    {features : Fin p → AffineColumnCode (r + (k + k))}
    {G : ExactVisibleSwitchedFamily Z k Index}
    (h :
      SharedExactZABDecisionListTargetData
        (Z := Z) (p := p) (r := r) (k := k) (Index := Index) zfeat features G) :
    G.FiniteIndexRepresentativeCover (2 ^ (p + 1)) := by
  exact
    (exactVisibleCompressionTarget_iff_finiteIndexRepresentativeCover
      (Z := Z) (k := k) (s := p + 1) (Index := Index) (G := G)).mp
      h.compressionTarget

theorem SharedExactZABDecisionListTargetData.finitePredictorQuotient
    {zfeat : Z → BitVec r}
    {features : Fin p → AffineColumnCode (r + (k + k))}
    {G : ExactVisibleSwitchedFamily Z k Index}
    (h :
      SharedExactZABDecisionListTargetData
        (Z := Z) (p := p) (r := r) (k := k) (Index := Index) zfeat features G) :
    G.FinitePredictorQuotient (2 ^ (p + 1)) := by
  exact
    (exactVisibleCompressionTarget_iff_finitePredictorQuotient
      (Z := Z) (k := k) (s := p + 1) (Index := Index) (G := G)).mp
      h.compressionTarget

theorem SharedExactZABDecisionListTargetData.surfaceCard_le_of_surjective_predict
    [Fintype Z]
    {zfeat : Z → BitVec r}
    {features : Fin p → AffineColumnCode (r + (k + k))}
    {G : ExactVisibleSwitchedFamily Z k Index}
    (h :
      SharedExactZABDecisionListTargetData
        (Z := Z) (p := p) (r := r) (k := k) (Index := Index) zfeat features G)
    (hsurj : Function.Surjective G.predict) :
    Fintype.card (ExactVisiblePostSwitchData Z k) ≤ p + 1 := by
  exact
    exactVisibleCompressionTarget_surfaceCard_le_of_surjective_predict
      (Z := Z) (k := k) (s := p + 1) (Index := Index) hsurj
      h.compressionTarget

theorem SharedExactZABDecisionListTargetData.not_surjective_predict_of_lt_surfaceCard
    [Fintype Z]
    {zfeat : Z → BitVec r}
    {features : Fin p → AffineColumnCode (r + (k + k))}
    {G : ExactVisibleSwitchedFamily Z k Index}
    (h :
      SharedExactZABDecisionListTargetData
        (Z := Z) (p := p) (r := r) (k := k) (Index := Index) zfeat features G)
    (hs : p + 1 < Fintype.card (ExactVisiblePostSwitchData Z k)) :
    ¬ Function.Surjective G.predict := by
  intro hsurj
  exact Nat.not_le_of_lt hs (h.surfaceCard_le_of_surjective_predict hsurj)

end

end Mettapedia.Computability.PNP
