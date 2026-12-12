module

public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesEnergyBasic

/-!
# Navier-Stokes Energy: Pressure-Schwartz Time-Indexed Schwartz Slices

Semantic layer split from `NavierStokesEnergyPressureSchwartz`.
-/

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace Mettapedia
namespace FluidDynamics
namespace NavierStokes

open MeasureTheory
open scoped ContDiff Laplacian RealInnerProductSpace LineDeriv SchwartzMap

/-- If each fixed-time pressure slice is Schwartz, then the pressure energy
pairing has the expected coordinate expansion against the spatial derivatives
of that slice. -/
theorem pressureEnergyPairing_schwartzPressureSlice
    (u : NSVelocityField) (q : NSTime → 𝓢(NSSpace, ℝ)) (t : NSTime) :
    pressureEnergyPairing u (fun s : NSTime => fun y : NSSpace => q s y) t =
      fun x : NSSpace =>
        ∑ i : Fin 3, (u t x) i * (∂_{EuclideanSpace.single i (1 : ℝ)} (q t)) x := by
  funext x
  have hdiff : DifferentiableAt ℝ (fun y : NSSpace => q t y) x := (q t).differentiableAt
  have hgradq :
      HasGradientAt (fun y : NSSpace => q t y) (gradient (fun y : NSSpace => q t y) x) x :=
    hdiff.hasGradientAt
  have hgrad :
      spatialPressureGradient (fun s : NSTime => fun y : NSSpace => q s y) t x =
        gradient (fun y : NSSpace => q t y) x := by
    rfl
  have hGradCoord (i : Fin 3) :
      (gradient (fun y : NSSpace => q t y) x) i =
        (∂_{EuclideanSpace.single i (1 : ℝ)} (q t)) x := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hinner :=
      inner_gradient_left (𝕜 := ℝ) (f := fun y : NSSpace => q t y) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))
    have hcoord :
        (gradient (fun y : NSSpace => q t y) x) i =
          ⟪gradient (fun y : NSSpace => q t y) x, EuclideanSpace.single i (1 : ℝ)⟫ := by
      rw [EuclideanSpace.inner_single_right]
      simp
    exact hcoord.trans hinner
  have hInnerRaw :
      ⟪u t x, gradient (fun y : NSSpace => q t y) x⟫ =
        ∑ i : Fin 3, (u t x) i * (gradient (fun y : NSSpace => q t y) x) i := by
    simpa [Real.inner_apply, mul_comm] using
      (PiLp.inner_apply (𝕜 := ℝ) (u t x) (gradient (fun y : NSSpace => q t y) x))
  have hInner :
      ⟪u t x, gradient (fun y : NSSpace => q t y) x⟫ =
        ∑ i : Fin 3, (u t x) i * (∂_{EuclideanSpace.single i (1 : ℝ)} (q t)) x := by
    rw [hInnerRaw]
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact congrArg (fun z : ℝ => (u t x) i * z) (hGradCoord i)
  rw [pressureEnergyPairing, hgrad, hInner]

/-- A Schwartz velocity time slice has integrable pressure energy pairing
against any time-indexed Schwartz pressure slice. -/
theorem integrable_pressureEnergyPairing_of_schwartzSlice_schwartzPressureSlice
    (u : NSVelocityField) (t : NSTime) (f : 𝓢(NSSpace, NSSpace))
    (q : NSTime → 𝓢(NSSpace, ℝ))
    (hslice : ∀ x, u t x = f x) :
    Integrable (pressureEnergyPairing u (fun s : NSTime => fun y : NSSpace => q s y) t) := by
  let coord : Fin 3 → 𝓢(NSSpace, ℝ) := fun i =>
    SchwartzMap.bilinLeftCLM
      (ContinuousLinearMap.apply ℝ ℝ)
      (g := fun _ : NSSpace => (EuclideanSpace.proj i : NSSpace →L[ℝ] ℝ))
      (by fun_prop) f
  have hCoordEq (i : Fin 3) (x : NSSpace) : coord i x = (f x) i := by
    simp [coord, SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]
  have hPair :
      pressureEnergyPairing u (fun s : NSTime => fun y : NSSpace => q s y) t =
        fun x : NSSpace =>
          ∑ i : Fin 3, coord i x * (∂_{EuclideanSpace.single i (1 : ℝ)} (q t)) x := by
    rw [pressureEnergyPairing_schwartzPressureSlice]
    funext x
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [hslice x]
    simp [hCoordEq i x]
  have hTermIntegrable (i : Fin 3) :
      Integrable
        (fun x : NSSpace =>
          coord i x * (∂_{EuclideanSpace.single i (1 : ℝ)} (q t)) x) := by
    refine ((SchwartzMap.pairing
        (ContinuousLinearMap.mul ℝ ℝ)
        (coord i)
        (∂_{EuclideanSpace.single i (1 : ℝ)} (q t))).integrable).congr ?_
    filter_upwards with x
    simp [coord, SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]
  rw [hPair]
  exact integrable_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _ => hTermIntegrable i)

private def pressureVelocityCoordinate (f : 𝓢(NSSpace, NSSpace)) (i : Fin 3) :
    𝓢(NSSpace, ℝ) :=
  SchwartzMap.bilinLeftCLM
    (ContinuousLinearMap.apply ℝ ℝ)
    (g := fun _ : NSSpace => (EuclideanSpace.proj i : NSSpace →L[ℝ] ℝ))
    (by fun_prop) f

private theorem pressureVelocityCoordinate_apply (f : 𝓢(NSSpace, NSSpace))
    (i : Fin 3) (x : NSSpace) :
    pressureVelocityCoordinate f i x = (f x) i := by
  simp [pressureVelocityCoordinate, SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]

private theorem pressureVelocityCoordinate_lineDeriv (f : 𝓢(NSSpace, NSSpace))
    (i : Fin 3) (x : NSSpace) :
    (∂_{EuclideanSpace.single i (1 : ℝ)} (pressureVelocityCoordinate f i)) x =
      (∂_{EuclideanSpace.single i (1 : ℝ)} f x) i := by
  have coordFun : (pressureVelocityCoordinate f i : NSSpace → ℝ) =
      fun y : NSSpace => (f y) i := funext (pressureVelocityCoordinate_apply f i)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, coordFun, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have projected := congrArg
    (fun L : NSSpace →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ)))
    (((EuclideanSpace.proj i : NSSpace →L[ℝ] ℝ).hasFDerivAt.comp x
      (f.hasFDerivAt x)).fderiv)
  change fderiv ℝ ((EuclideanSpace.proj i : NSSpace →L[ℝ] ℝ) ∘
    (f : NSSpace → NSSpace)) x (EuclideanSpace.single i (1 : ℝ)) =
    (EuclideanSpace.proj i : NSSpace →L[ℝ] ℝ)
      (fderiv ℝ (f : NSSpace → NSSpace) x (EuclideanSpace.single i (1 : ℝ)))
  simpa only [ContinuousLinearMap.comp_apply] using projected

private theorem integral_pressureCoordinateParts
    {D ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [MeasurableSpace D] [BorelSpace D] {μ : Measure D} [μ.IsAddHaarMeasure] [Fintype ι]
    (coord : ι → 𝓢(D, ℝ)) (direction : ι → D) (p : 𝓢(D, ℝ)) :
    (∫ x, ∑ i : ι, coord i x * (∂_{direction i} p) x ∂μ) =
      -∫ x, (∑ i : ι, (∂_{direction i} (coord i)) x) * p x ∂μ := by
  let left (i : ι) (x : D) : ℝ := coord i x * (∂_{direction i} p) x
  let right (i : ι) (x : D) : ℝ := (∂_{direction i} (coord i)) x * p x
  have intLeft (i : ι) : Integrable (left i) μ :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (coord i)
      (∂_{direction i} p)).integrable
  have intRight (i : ι) : Integrable (right i) μ :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
      (∂_{direction i} (coord i)) p).integrable
  have parts (i : ι) : (∫ x, left i x ∂μ) = -(∫ x, right i x ∂μ) :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := μ) (coord i) p (direction i)
  have grouped : (fun x => ∑ i : ι, right i x) =
      fun x => (∑ i : ι, (∂_{direction i} (coord i)) x) * p x := by
    funext x
    exact (Finset.sum_mul ..).symm
  calc
    (∫ x, ∑ i : ι, left i x ∂μ) = ∑ i : ι, ∫ x, left i x ∂μ :=
      integral_finsetSum Finset.univ (fun i _ => intLeft i)
    _ = ∑ i : ι, -(∫ x, right i x ∂μ) :=
      Finset.sum_congr rfl (fun i _ => parts i)
    _ = -(∑ i : ι, ∫ x, right i x ∂μ) := Finset.sum_neg_distrib ..
    _ = -(∫ x, ∑ i : ι, right i x ∂μ) :=
      congrArg Neg.neg (integral_finsetSum Finset.univ (fun i _ => intRight i)).symm
    _ = _ := congrArg (fun integrand : D → ℝ => -(∫ x, integrand x ∂μ)) grouped

/-- A divergence-free Schwartz velocity time slice has zero pressure work
against any time-indexed Schwartz pressure slice. -/
theorem integral_pressureEnergyPairing_of_schwartzSlice_schwartzPressureSlice_of_spatialDivergence_zero
    (u : NSVelocityField) (t : NSTime) (f : 𝓢(NSSpace, NSSpace))
    (q : NSTime → 𝓢(NSSpace, ℝ))
    (hslice : ∀ x, u t x = f x)
    (hdiv : ∀ x, spatialDivergence u t x = 0) :
    ∫ x, pressureEnergyPairing u (fun s : NSTime => fun y : NSSpace => q s y) t x ∂volume = 0 := by
  let coord : Fin 3 → 𝓢(NSSpace, ℝ) := pressureVelocityCoordinate f
  have hsliceFun : (fun x : NSSpace => u t x) = (f : NSSpace → NSSpace) := funext hslice
  have hCoordEq (i : Fin 3) (x : NSSpace) : coord i x = (f x) i :=
    pressureVelocityCoordinate_apply f i x
  have hCoordDeriv (i : Fin 3) (x : NSSpace) :
      (∂_{EuclideanSpace.single i (1 : ℝ)} (coord i)) x =
        (∂_{EuclideanSpace.single i (1 : ℝ)} f x) i :=
    pressureVelocityCoordinate_lineDeriv f i x
  have hPair :
      pressureEnergyPairing u (fun s : NSTime => fun y : NSSpace => q s y) t =
        fun x : NSSpace =>
          ∑ i : Fin 3, coord i x * (∂_{EuclideanSpace.single i (1 : ℝ)} (q t)) x := by
    rw [pressureEnergyPairing_schwartzPressureSlice]
    funext x
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [hslice x]
    simp [hCoordEq i x]
  have hDivEq (x : NSSpace) :
      ∑ i : Fin 3, (∂_{EuclideanSpace.single i (1 : ℝ)} (coord i)) x = 0 := by
    calc
      _ = ∑ i : Fin 3, (fderiv ℝ (f : NSSpace → NSSpace) x
          (EuclideanSpace.single i (1 : ℝ))) i := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using hCoordDeriv i x
      _ = 0 := by
        simpa only [spatialDivergence, spatialFDeriv, hsliceFun] using hdiv x
  have parts := integral_pressureCoordinateParts (μ := (volume : Measure NSSpace))
    coord (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) (q t)
  rw [hPair, parts]
  simp only [hDivEq, zero_mul, integral_zero, neg_zero]

end NavierStokes
end FluidDynamics
end Mettapedia
