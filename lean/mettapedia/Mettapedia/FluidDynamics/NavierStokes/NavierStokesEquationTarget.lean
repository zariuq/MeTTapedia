module

public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesEquationCore
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesEquationKits
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesEquationProblemData
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesEquationFiniteEnergy
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesEquationComponentBridge
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesEquationEquivalences
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesEquationKitIff

/-!
# Concrete Navier-Stokes Equation Target

Compatibility umbrella for the concrete Navier-Stokes theorem surface. The
implementation is split into equation core, differential kits, problem data and
clauses, finite-energy target lemmas, component bridge, target equivalences, and
kit projection lemmas.
-/
