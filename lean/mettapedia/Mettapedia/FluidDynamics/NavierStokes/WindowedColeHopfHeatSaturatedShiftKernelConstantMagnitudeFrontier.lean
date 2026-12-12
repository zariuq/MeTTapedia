module

public import Mettapedia.FluidDynamics.NavierStokes.WindowedColeHopfHeatShiftKernelFrontierCore
public import Mettapedia.FluidDynamics.NavierStokes.WindowedColeHopfHeatSaturatedFrontier
public import Mettapedia.FluidDynamics.NavierStokes.WindowedColeHopfHeatSaturatedShiftKernelInvariantFrontier

/-!
# Constant-Magnitude Saturated Shift-Kernel Frontier

This file records the first honest constructive survivor for the nonlinear
saturated route inside the full finite shift-kernel shell.

If the concrete windowed vorticity tendril has constant absolute magnitude `r`
at every time and point, then the saturated candidate is exactly a zero-shift
live-only kernel with coefficient `a / (1 + r)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia
namespace FluidDynamics
namespace NavierStokes

section WindowedColeHopfHeatSaturatedShiftKernelConstantMagnitudeFrontier

variable {ι X : Type*}
variable [Fintype ι] [AddMonoid X]

/-- The minimal linear shell that can realize the saturated candidate in the
constant-magnitude regime: zero seed contribution, zero spatial shift, and a
single live coefficient `a / (1 + r)`. -/
def saturatedConstantMagnitudeShiftKernel (X : Type*) [AddMonoid X] (a r : ℝ) :
    SeedLiveShiftKernel Unit X :=
  diagonalShiftKernel (X := X) 0 0 (a / (1 + r))

private theorem constantMagnitudeShiftKernel_initialSlice
    (T : UniformVorticityTendril (Time := NNReal) (X := X)) (a r : ℝ)
    (habs : ∀ y, |T.vorticity 1 y| = r) :
    T.seedLiveOperatorInitialSlice
      (saturatedConstantMagnitudeShiftKernel X a r).toSampleKernel.toSeedLiveOperator =
      T.saturatedInitialSlice a := by
  funext y
  calc
    _ = (a / (1 + r)) * T.vorticity 1 y := by
      simp [UniformVorticityTendril.seedLiveOperatorInitialSlice,
        saturatedConstantMagnitudeShiftKernel, diagonalShiftKernel,
        SeedLiveShiftKernel.toSampleKernel, SeedLiveSampleKernel.toSeedLiveOperator, add_zero]
    _ = a * (T.vorticity 1 y / (1 + r)) := by ring
    _ = T.saturatedInitialSlice a y := by
      change _ = a * (T.vorticity 1 y / (1 + |T.vorticity 1 y|))
      rw [habs y]

private theorem constantMagnitudeShiftKernel_candidate
    (T : UniformVorticityTendril (Time := NNReal) (X := X)) (a r : ℝ)
    (habs : ∀ t y, |T.vorticity t y| = r) :
    T.seedLiveOperatorCandidate
      (saturatedConstantMagnitudeShiftKernel X a r).toSampleKernel.toSeedLiveOperator =
      T.saturatedCandidate a := by
  unfold UniformVorticityTendril.seedLiveOperatorCandidate UniformVorticityTendril.saturatedCandidate
  congr
  funext t y
  simp [saturatedConstantMagnitudeShiftKernel, diagonalShiftKernel,
    SeedLiveShiftKernel.toSampleKernel, SeedLiveSampleKernel.toSeedLiveOperator, add_zero, habs]
  ring

theorem WeightedObservable.windowedColeHopfHeatSaturatedConstantMagnitudeShiftKernelInitialSlice_eq_saturatedInitialSlice
    (L : WeightedObservable)
    (selector : ι → ℕ)
    (a r c ν : ℝ)
    (hc : 0 < c)
    (hν : 0 < ν)
    (curlFrame : ι → X → ℝ)
    (curlBound : ℝ)
    (curlBound_nonneg : 0 ≤ curlBound)
    (hcurl : ∀ x, gamma (fun i => curlFrame i x) ≤ curlBound)
    (x : ModeState)
    (habs :
      ∀ y,
        |(L.windowedColeHopfHeatUniformVorticityTendril
            (ι := ι) (X := X)
            selector c ν hc hν curlFrame curlBound curlBound_nonneg hcurl x).vorticity 1 y| = r) :
    L.windowedColeHopfHeatShiftKernelInitialSlice
      (ι := ι) (X := X)
      selector (saturatedConstantMagnitudeShiftKernel X a r) c ν hc hν
      curlFrame curlBound curlBound_nonneg hcurl x =
    (L.windowedColeHopfHeatUniformVorticityTendril
      (ι := ι) (X := X)
      selector c ν hc hν curlFrame curlBound curlBound_nonneg hcurl x).saturatedInitialSlice a :=
  constantMagnitudeShiftKernel_initialSlice
    (L.windowedColeHopfHeatUniformVorticityTendril selector c ν hc hν
      curlFrame curlBound curlBound_nonneg hcurl x)
    a r habs

theorem WeightedObservable.windowedColeHopfHeatSaturatedConstantMagnitudeShiftKernelInitialSlice_eq_saturatedInitialSlice_of_componentwise_abs_le
    (L : WeightedObservable)
    (selector : ι → ℕ)
    (a r c ν : ℝ)
    (hc : 0 < c)
    (hν : 0 < ν)
    (curlFrame : ι → X → ℝ)
    (curlComponentBound : ℝ)
    (hcurlComponentBound_nonneg : 0 ≤ curlComponentBound)
    (hcurl : ∀ x i, |curlFrame i x| ≤ curlComponentBound)
    (x : ModeState)
    (habs :
      ∀ y,
        |(L.windowedColeHopfHeatUniformVorticityTendril_of_componentwise_abs_le
            (ι := ι) (X := X)
            selector c ν hc hν
            curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x).vorticity 1 y| = r) :
    L.windowedColeHopfHeatShiftKernelInitialSlice_of_componentwise_abs_le
      (ι := ι) (X := X)
      selector (saturatedConstantMagnitudeShiftKernel X a r) c ν hc hν
      curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x =
    (L.windowedColeHopfHeatUniformVorticityTendril_of_componentwise_abs_le
      (ι := ι) (X := X)
      selector c ν hc hν
      curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x).saturatedInitialSlice a :=
  constantMagnitudeShiftKernel_initialSlice
    (L.windowedColeHopfHeatUniformVorticityTendril_of_componentwise_abs_le selector c ν hc hν
      curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x)
    a r habs

theorem WeightedObservable.windowedColeHopfHeatSaturatedConstantMagnitudeShiftKernelCandidate_eq_saturatedCandidate
    (L : WeightedObservable)
    (selector : ι → ℕ)
    (a r c ν : ℝ)
    (hc : 0 < c)
    (hν : 0 < ν)
    (curlFrame : ι → X → ℝ)
    (curlBound : ℝ)
    (curlBound_nonneg : 0 ≤ curlBound)
    (hcurl : ∀ x, gamma (fun i => curlFrame i x) ≤ curlBound)
    (x : ModeState)
    (habs :
      ∀ t y,
        |(L.windowedColeHopfHeatUniformVorticityTendril
            (ι := ι) (X := X)
            selector c ν hc hν curlFrame curlBound curlBound_nonneg hcurl x).vorticity t y| = r) :
    L.windowedColeHopfHeatShiftKernelCandidate
      (ι := ι) (X := X)
      selector (saturatedConstantMagnitudeShiftKernel X a r) c ν hc hν
      curlFrame curlBound curlBound_nonneg hcurl x =
    L.windowedColeHopfHeatSaturatedCandidate
      (ι := ι) (X := X)
      selector a c ν hc hν
      curlFrame curlBound curlBound_nonneg hcurl x :=
  constantMagnitudeShiftKernel_candidate
    (L.windowedColeHopfHeatUniformVorticityTendril selector c ν hc hν
      curlFrame curlBound curlBound_nonneg hcurl x)
    a r habs

theorem WeightedObservable.windowedColeHopfHeatSaturatedConstantMagnitudeShiftKernelCandidate_eq_saturatedCandidate_of_componentwise_abs_le
    (L : WeightedObservable)
    (selector : ι → ℕ)
    (a r c ν : ℝ)
    (hc : 0 < c)
    (hν : 0 < ν)
    (curlFrame : ι → X → ℝ)
    (curlComponentBound : ℝ)
    (hcurlComponentBound_nonneg : 0 ≤ curlComponentBound)
    (hcurl : ∀ x i, |curlFrame i x| ≤ curlComponentBound)
    (x : ModeState)
    (habs :
      ∀ t y,
        |(L.windowedColeHopfHeatUniformVorticityTendril_of_componentwise_abs_le
            (ι := ι) (X := X)
            selector c ν hc hν
            curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x).vorticity t y| = r) :
    L.windowedColeHopfHeatShiftKernelCandidate_of_componentwise_abs_le
      (ι := ι) (X := X)
      selector (saturatedConstantMagnitudeShiftKernel X a r) c ν hc hν
      curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x =
    L.windowedColeHopfHeatSaturatedCandidate_of_componentwise_abs_le
      (ι := ι) (X := X)
      selector a c ν hc hν
      curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x :=
  constantMagnitudeShiftKernel_candidate
    (L.windowedColeHopfHeatUniformVorticityTendril_of_componentwise_abs_le selector c ν hc hν
      curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x)
    a r habs

theorem WeightedObservable.windowedColeHopfHeat_realizes_saturated_pressure_seeded_clause_via_constantMagnitudeShiftKernel
    (L : WeightedObservable)
    (selector : ι → ℕ)
    (a r c ν : ℝ)
    (hc : 0 < c)
    (hν : 0 < ν)
    (curlFrame : ι → X → ℝ)
    (curlBound : ℝ)
    (curlBound_nonneg : 0 ≤ curlBound)
    (hcurl : ∀ x, gamma (fun i => curlFrame i x) ≤ curlBound)
    (x : ModeState)
    (habs :
      ∀ t y,
        |(L.windowedColeHopfHeatUniformVorticityTendril
            (ι := ι) (X := X)
            selector c ν hc hν curlFrame curlBound curlBound_nonneg hcurl x).vorticity t y| = r) :
    FeffermanGlobalRegularityClause
      (pressureSeededPredicateKit
        (Time := NNReal) (X := X)
        (L.windowedColeHopfHeatSaturatedInitialSlice
          (ι := ι) (X := X)
          selector a c ν hc hν curlFrame curlBound curlBound_nonneg hcurl x)) := by
  exact
    L.windowedColeHopfHeat_realizes_saturated_pressure_seeded_clause_via_shiftKernel_of_shiftInvariant_constantMagnitude
      (ι := ι) (X := X)
      selector (saturatedConstantMagnitudeShiftKernel X a r) a r c ν hc hν
      curlFrame curlBound curlBound_nonneg hcurl x
      (by
        simp [saturatedConstantMagnitudeShiftKernel, diagonalShiftKernel,
          SeedLiveShiftKernel.totalCoeffSum, SeedLiveShiftKernel.seedCoeffSum,
          SeedLiveShiftKernel.liveCoeffSum])
      (by
        intro i t y
        fin_cases i
        simp [saturatedConstantMagnitudeShiftKernel, diagonalShiftKernel, add_zero])
      (by
        intro i t y
        fin_cases i
        simp [saturatedConstantMagnitudeShiftKernel, diagonalShiftKernel, add_zero])
      habs

theorem WeightedObservable.windowedColeHopfHeat_realizes_saturated_pressure_seeded_clause_via_constantMagnitudeShiftKernel_of_componentwise_abs_le
    (L : WeightedObservable)
    (selector : ι → ℕ)
    (a r c ν : ℝ)
    (hc : 0 < c)
    (hν : 0 < ν)
    (curlFrame : ι → X → ℝ)
    (curlComponentBound : ℝ)
    (hcurlComponentBound_nonneg : 0 ≤ curlComponentBound)
    (hcurl : ∀ x i, |curlFrame i x| ≤ curlComponentBound)
    (x : ModeState)
    (habs :
      ∀ t y,
        |(L.windowedColeHopfHeatUniformVorticityTendril_of_componentwise_abs_le
            (ι := ι) (X := X)
            selector c ν hc hν
            curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x).vorticity t y| = r) :
    FeffermanGlobalRegularityClause
      (pressureSeededPredicateKit
        (Time := NNReal) (X := X)
        (L.windowedColeHopfHeatSaturatedInitialSlice_of_componentwise_abs_le
          (ι := ι) (X := X)
          selector a c ν hc hν
          curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x)) :=
  L.windowedColeHopfHeat_realizes_saturated_pressure_seeded_clause_via_constantMagnitudeShiftKernel (ι := ι) (X := X)
    selector a r c ν hc hν
    curlFrame ((Fintype.card ι : ℝ) * curlComponentBound ^ 2) (by positivity)
    (fun y => gamma_le_card_mul_sq_of_abs_le (fun i => curlFrame i y)
      (M := curlComponentBound) hcurlComponentBound_nonneg (hcurl y))
    x habs

theorem WeightedObservable.exists_windowedColeHopfHeatSaturatedConstantMagnitudeShiftKernelBridge
    (L : WeightedObservable)
    (selector : ι → ℕ)
    (a r c ν : ℝ)
    (hc : 0 < c)
    (hν : 0 < ν)
    (curlFrame : ι → X → ℝ)
    (curlBound : ℝ)
    (curlBound_nonneg : 0 ≤ curlBound)
    (hcurl : ∀ x, gamma (fun i => curlFrame i x) ≤ curlBound)
    (x : ModeState)
    (habs :
      ∀ t y,
        |(L.windowedColeHopfHeatUniformVorticityTendril
            (ι := ι) (X := X)
            selector c ν hc hν curlFrame curlBound curlBound_nonneg hcurl x).vorticity t y| = r) :
    ∃ B :
        TopDownFeffermanBridge
          (pressureSeededPredicateKit
            (Time := NNReal) (X := X)
            (L.windowedColeHopfHeatShiftKernelInitialSlice
              (ι := ι) (X := X)
              selector (saturatedConstantMagnitudeShiftKernel X a r) c ν hc hν
              curlFrame curlBound curlBound_nonneg hcurl x))
          (shiftKernelCompatibilityPred
            (Time := NNReal) (X := X) (saturatedConstantMagnitudeShiftKernel X a r))
          (L.windowedColeHopfHeatUniformVorticityTendril
            (ι := ι) (X := X)
            selector c ν hc hν curlFrame curlBound curlBound_nonneg hcurl x),
        B.candidate =
          L.windowedColeHopfHeatSaturatedCandidate
            (ι := ι) (X := X)
            selector a c ν hc hν curlFrame curlBound curlBound_nonneg hcurl x := by
  refine ⟨L.toWindowedColeHopfHeatShiftKernelBridge
    (ι := ι) (X := X)
    selector (saturatedConstantMagnitudeShiftKernel X a r) c ν hc hν
    curlFrame curlBound curlBound_nonneg hcurl x, ?_⟩
  exact
    L.windowedColeHopfHeatSaturatedConstantMagnitudeShiftKernelCandidate_eq_saturatedCandidate
      (ι := ι) (X := X)
      selector a r c ν hc hν curlFrame curlBound curlBound_nonneg hcurl x habs

theorem WeightedObservable.exists_windowedColeHopfHeatSaturatedConstantMagnitudeShiftKernelBridge_of_componentwise_abs_le
    (L : WeightedObservable)
    (selector : ι → ℕ)
    (a r c ν : ℝ)
    (hc : 0 < c)
    (hν : 0 < ν)
    (curlFrame : ι → X → ℝ)
    (curlComponentBound : ℝ)
    (hcurlComponentBound_nonneg : 0 ≤ curlComponentBound)
    (hcurl : ∀ x i, |curlFrame i x| ≤ curlComponentBound)
    (x : ModeState)
    (habs :
      ∀ t y,
        |(L.windowedColeHopfHeatUniformVorticityTendril_of_componentwise_abs_le
            (ι := ι) (X := X)
            selector c ν hc hν
            curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x).vorticity t y| = r) :
    ∃ B :
        TopDownFeffermanBridge
          (pressureSeededPredicateKit
            (Time := NNReal) (X := X)
            (L.windowedColeHopfHeatShiftKernelInitialSlice_of_componentwise_abs_le
              (ι := ι) (X := X)
              selector (saturatedConstantMagnitudeShiftKernel X a r) c ν hc hν
              curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x))
          (shiftKernelCompatibilityPred
            (Time := NNReal) (X := X) (saturatedConstantMagnitudeShiftKernel X a r))
          (L.windowedColeHopfHeatUniformVorticityTendril_of_componentwise_abs_le
            (ι := ι) (X := X)
            selector c ν hc hν
            curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x),
        B.candidate =
          L.windowedColeHopfHeatSaturatedCandidate_of_componentwise_abs_le
            (ι := ι) (X := X)
            selector a c ν hc hν
            curlFrame curlComponentBound hcurlComponentBound_nonneg hcurl x :=
  L.exists_windowedColeHopfHeatSaturatedConstantMagnitudeShiftKernelBridge (ι := ι) (X := X)
    selector a r c ν hc hν
    curlFrame ((Fintype.card ι : ℝ) * curlComponentBound ^ 2) (by positivity)
    (fun y => gamma_le_card_mul_sq_of_abs_le (fun i => curlFrame i y)
      (M := curlComponentBound) hcurlComponentBound_nonneg (hcurl y))
    x habs

end WindowedColeHopfHeatSaturatedShiftKernelConstantMagnitudeFrontier

end NavierStokes
end FluidDynamics
end Mettapedia
