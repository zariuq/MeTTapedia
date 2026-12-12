module

public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionCore
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionPolynomial
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionObstructions
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionLocal
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionLinearExamples
public import Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionSmoothEnergy

import all Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionCore
import all Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionPolynomial
import all Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionObstructions
import all Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionLocal
import all Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionLinearExamples
import all Mettapedia.FluidDynamics.NavierStokes.NavierStokesFiniteModeReconstructionRegressionSmoothEnergy
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Regression Tests for Finite-Mode Spatial Reconstruction

Compatibility umbrella for the optional finite-mode reconstruction regression
harness. The checks are split into core interfaces, polynomial algebra,
obstruction examples, local momentum closure, linear examples, and smoothness /
energy regressions.
-/

end
