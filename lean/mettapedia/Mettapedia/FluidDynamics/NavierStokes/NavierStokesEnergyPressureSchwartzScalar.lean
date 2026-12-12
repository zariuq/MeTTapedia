module

public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesEnergyPressureSchwartzSlice

/-!
# Navier-Stokes Energy: Pressure-Schwartz Scalar Schwartz Pressures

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

/-- Against a scalar-multiple Schwartz pressure profile `p(t,x) = ρ(t) * q(x)`,
the pressure energy pairing is the coordinatewise velocity-pressure pairing with
the spatial derivatives of `q`. -/
theorem pressureEnergyPairing_scalar_smul_schwartzPressure
    (u : NSVelocityField) (ρ : NSTime → ℝ) (q : 𝓢(NSSpace, ℝ)) (t : NSTime) :
    pressureEnergyPairing u (fun s : NSTime => fun y : NSSpace => ρ s * q y) t =
      fun x : NSSpace =>
        ρ t *
          ∑ i : Fin 3,
            (u t x) i * (∂_{EuclideanSpace.single i (1 : ℝ)} q) x := by
  funext x
  have hdiff : DifferentiableAt ℝ (fun y : NSSpace => q y) x := q.differentiableAt
  have hgradq :
      HasGradientAt (fun y : NSSpace => q y) (gradient (fun y : NSSpace => q y) x) x :=
    hdiff.hasGradientAt
  have hgrad :
      spatialPressureGradient (fun s : NSTime => fun y : NSSpace => ρ s * q y) t x =
        (ρ t) • gradient (fun y : NSSpace => q y) x := by
    unfold spatialPressureGradient
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa [smul_eq_mul] using (hgradq.hasFDerivAt.const_mul (ρ t))
  have hGradCoord (i : Fin 3) :
      (gradient (fun y : NSSpace => q y) x) i =
        (∂_{EuclideanSpace.single i (1 : ℝ)} q) x := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hinner :=
      inner_gradient_left (𝕜 := ℝ) (f := fun y : NSSpace => q y) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))
    have hcoord :
        (gradient (fun y : NSSpace => q y) x) i =
          ⟪gradient (fun y : NSSpace => q y) x, EuclideanSpace.single i (1 : ℝ)⟫ := by
      rw [EuclideanSpace.inner_single_right]
      simp
    exact hcoord.trans hinner
  have hInnerRaw :
      ⟪u t x, gradient (fun y : NSSpace => q y) x⟫ =
        ∑ i : Fin 3, (u t x) i * (gradient (fun y : NSSpace => q y) x) i := by
    simpa [Real.inner_apply, mul_comm] using
      (PiLp.inner_apply (𝕜 := ℝ) (u t x) (gradient (fun y : NSSpace => q y) x))
  have hInner :
      ⟪u t x, gradient (fun y : NSSpace => q y) x⟫ =
        ∑ i : Fin 3, (u t x) i * (∂_{EuclideanSpace.single i (1 : ℝ)} q) x := by
    rw [hInnerRaw]
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact congrArg (fun z : ℝ => (u t x) i * z) (hGradCoord i)
  rw [pressureEnergyPairing, hgrad, real_inner_smul_right, hInner]

/-- A Schwartz time slice has integrable pressure energy pairing against a
scalar-multiple Schwartz pressure profile `p(t,x) = ρ(t) * q(x)`. -/
theorem integrable_pressureEnergyPairing_of_schwartzSlice_scalarSchwartzPressure
    (u : NSVelocityField) (t : NSTime) (f : 𝓢(NSSpace, NSSpace))
    (ρ : NSTime → ℝ) (q : 𝓢(NSSpace, ℝ))
    (hslice : ∀ x, u t x = f x) :
    Integrable (pressureEnergyPairing u (fun s : NSTime => fun y : NSSpace => ρ s * q y) t) := by
  let coord : Fin 3 → 𝓢(NSSpace, ℝ) := fun i =>
    SchwartzMap.bilinLeftCLM
      (ContinuousLinearMap.apply ℝ ℝ)
      (g := fun _ : NSSpace => (EuclideanSpace.proj i : NSSpace →L[ℝ] ℝ))
      (by fun_prop) f
  have hCoordEq (i : Fin 3) (x : NSSpace) : coord i x = (f x) i := by
    simp [coord, SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]
  have hPair :
      pressureEnergyPairing u (fun s : NSTime => fun y : NSSpace => ρ s * q y) t =
        fun x : NSSpace =>
          ρ t *
            ∑ i : Fin 3,
              coord i x * (∂_{EuclideanSpace.single i (1 : ℝ)} q) x := by
    funext x
    rw [pressureEnergyPairing_scalar_smul_schwartzPressure]
    apply congrArg (fun z : ℝ => ρ t * z)
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [hslice x]
    simp [hCoordEq i x]
  have hTermIntegrable (i : Fin 3) :
      Integrable
        (fun x : NSSpace =>
          coord i x * (∂_{EuclideanSpace.single i (1 : ℝ)} q) x) := by
    refine ((SchwartzMap.pairing
        (ContinuousLinearMap.mul ℝ ℝ)
        (coord i)
        (∂_{EuclideanSpace.single i (1 : ℝ)} q)).integrable).congr ?_
    filter_upwards with x
    simp [coord, SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.apply_apply]
  rw [hPair]
  have hSum :
      Integrable
        (fun x : NSSpace =>
          ∑ i : Fin 3, coord i x * (∂_{EuclideanSpace.single i (1 : ℝ)} q) x) := by
    simpa using
      integrable_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _ => hTermIntegrable i)
  exact hSum.const_mul (ρ t)

/-- A divergence-free Schwartz velocity slice has vanishing pressure energy
integral against a scalar-multiple Schwartz pressure profile
`p(t,x) = ρ(t) * q(x)`. -/
theorem integral_pressureEnergyPairing_of_schwartzSlice_scalarSchwartzPressure_of_spatialDivergence_zero
    (u : NSVelocityField) (t : NSTime) (f : 𝓢(NSSpace, NSSpace))
    (ρ : NSTime → ℝ) (q : 𝓢(NSSpace, ℝ))
    (hslice : ∀ x, u t x = f x)
    (hdiv : ∀ x, spatialDivergence u t x = 0) :
    ∫ x, pressureEnergyPairing u (fun s : NSTime => fun y : NSSpace => ρ s * q y) t x ∂volume = 0 := by
  simpa only [SchwartzMap.smul_apply, smul_eq_mul] using
    integral_pressureEnergyPairing_of_schwartzSlice_schwartzPressureSlice_of_spatialDivergence_zero
      u t f (fun s => ρ s • q) hslice hdiv

end NavierStokes
end FluidDynamics
end Mettapedia
