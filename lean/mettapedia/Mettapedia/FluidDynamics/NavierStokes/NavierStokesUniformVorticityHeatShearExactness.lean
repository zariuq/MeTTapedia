module

public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesUniformVorticityHeatShearExactnessCore
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesUniformVorticityHeatShearExactnessStreamwise
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesUniformVorticityHeatShearExactnessVertical
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesUniformVorticityHeatShearExactnessFull
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesUniformVorticityHeatShearExactnessTransport

/-!
# Heat-Shear Exactness for Uniform-Vorticity Continuation

Compatibility umbrella for the heat-shear exactness surfaces. The implementation
is split into undrifted, drift, and transported layers so downstream modules can
import the smallest useful theorem surface.
-/
