module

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
# Vector Calculus on `ℝ^3` for the Concrete NS Surface

Compatibility umbrella for the concrete `ℝ × ℝ^3` vector-calculus layer.
The implementation is split into semantic modules so downstream Navier-Stokes
formalizations can import only the layer they need.
-/
