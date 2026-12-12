module

public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesUniformVorticityTargetSurfaceTransfers
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesUniformVorticityTargetZeroOutputTransfers

/-!
# Concrete Uniform-Vorticity Continuation Target umbrella

Compatibility import for the split uniform-vorticity continuation target
layers. It imports the theorem-surface transfer layer and the target-level
zero-output consequence layer directly, leaving
`NavierStokesUniformVorticityTargetTransfers` as an old-path compatibility hub.
-/
