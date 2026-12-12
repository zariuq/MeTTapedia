module

public import Mettapedia.Logic.ConstraintTypes.RegularTree
public import Mettapedia.Logic.ConstraintTypes.Contracts
public import Mettapedia.Logic.ConstraintTypes.SymbolicTypes
public import Mettapedia.Logic.ConstraintTypes.ScopedConstraints
public import Mettapedia.Logic.ConstraintTypes.ResidualConstraints
public import Mettapedia.Logic.ConstraintTypes.ConstructorTyping
public import Mettapedia.Logic.ConstraintTypes.ValuePatterns
public import Mettapedia.Logic.ConstraintTypes.DeclarationTyping
public import Mettapedia.Logic.ConstraintTypes.OpenTyping
public import Mettapedia.Logic.ConstraintTypes.DeterminedMembership
public import Mettapedia.Logic.ConstraintTypes.CallTyping
public import Mettapedia.Logic.ConstraintTypes.CheckingPatterns
public import Mettapedia.Logic.ConstraintTypes.PatternContracts
public import Mettapedia.Logic.ConstraintTypes.UnsharedParameters
public import Mettapedia.Logic.ConstraintTypes.CheckCost
public import Mettapedia.Logic.ConstraintTypes.Constraints
public import Mettapedia.Logic.ConstraintTypes.OpenMembership
public import Mettapedia.Logic.ConstraintTypes.Execution
public import Mettapedia.Logic.ConstraintTypes.Refresh
public import Mettapedia.Logic.ConstraintTypes.Semantics
public import Mettapedia.Logic.ConstraintTypes.Saturation
public import Mettapedia.Logic.ConstraintTypes.WitnessSolver

/-!
# Predicate contracts for logic programs

One declaration judgment underlies closed checking, symbolic polymorphism,
open-value residual compilation and field-determined membership. The existing
first-order unifier supplies principal type solutions. Predicate semantics,
projection, propagation, ordered execution and incremental recompilation state
their respective assumptions explicitly. Concrete runtimes instantiate these
objects; they do not introduce another type calculus.
-/
