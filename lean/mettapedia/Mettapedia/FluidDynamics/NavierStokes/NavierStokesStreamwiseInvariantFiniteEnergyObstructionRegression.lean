module

public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesStreamwiseInvariantFiniteEnergyObstruction
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesSchwartzLinearShearObstruction
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3Basic
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3LocalOperators
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3Smoothness
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3FirstOrder
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3PressureObstructions
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3Laplacian
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3Momentum
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3Vorticity
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3TransportProfiles
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3TransportDerivatives
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3TransportLaplacian
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3TransportMomentum
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3TransportVorticity
public import Mettapedia.FluidDynamics.NavierStokes.VectorCalculusR3VorticityNorms

/-!
# Navier-Stokes streamwise-invariant finite-energy obstruction regression

Focused theorem-level checks for the generic streamwise-invariant finite-energy
obstruction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia
namespace FluidDynamics
namespace NavierStokes
namespace NavierStokesStreamwiseInvariantFiniteEnergyObstructionRegression

theorem not_finiteInitialKineticEnergy_constant_streamwise_regression :
    ¬ finiteInitialKineticEnergy
        (constantInitialVelocity (EuclideanSpace.single nsCoord0 (1 : ℝ))) := by
  refine
    not_finiteInitialKineticEnergy_of_translationInvariantAlong_streamwise_of_ne_zero ?_ ?_ ?_
  · simpa using
      smoothInitialVelocityData_constantInitialVelocity
        (EuclideanSpace.single nsCoord0 (1 : ℝ))
  · intro x s
    ext i
    fin_cases i <;> simp [constantInitialVelocity, nsCoord0]
  · intro hzero
    have hcoord :=
      congrArg
        (fun u : NSInitialVelocity => u 0 nsCoord0)
        hzero
    simp [constantInitialVelocity, nsCoord0] at hcoord

theorem not_finiteInitialKineticEnergy_linearShearFullDrift_regression :
    ¬ finiteInitialKineticEnergy (linearShearFullDriftInitialVelocity 1 1 1) := by
  refine
    not_finiteInitialKineticEnergy_of_translationInvariantAlong_streamwise_of_ne_zero ?_ ?_ ?_
  · simpa using smoothInitialVelocityData_linearShearFullDriftInitialVelocity 1 1 1
  · exact translationInvariantAlong_linearShearFullDriftInitialVelocity_streamwise 1 1 1
  · intro hzero
    have hdeg :=
      (linearShearFullDriftInitialVelocity_eq_zero_iff
        (a := 1) (b := 1) (c := 1)).mp hzero
    norm_num at hdeg

end NavierStokesStreamwiseInvariantFiniteEnergyObstructionRegression
end NavierStokes
end FluidDynamics
end Mettapedia
