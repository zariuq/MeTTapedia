module

public import Mettapedia.Logic.LP.RuntimeTerm
public import Mettapedia.Logic.LP.StandardizeApart
public import Mettapedia.Logic.LP.RuntimeMaterialize
public import Mettapedia.Logic.LP.RuntimeUnification
public import Mettapedia.Logic.LP.RuntimeReadback
public import Mettapedia.Logic.LP.RuntimeRestoration
public import Mettapedia.Logic.LP.RuntimeUnifierSoundness
public import Mettapedia.Logic.LP.RuntimeMaterializeSoundness
public import Mettapedia.Logic.LP.RuntimeUnificationSoundness
public import Mettapedia.Logic.LP.RuntimeQueryConservation
public import Mettapedia.Logic.LP.RuntimeBranchInvariant
public import Mettapedia.Logic.LP.RuntimeScopedCommit

/-!
# Executable logic-programming runtime

Terms are materialized into a shared graph with explicit allocation, variable
identity, and a binding trail. Ordered query execution retains activation
scopes, choice checkpoints, cut boundaries, exceptions, and persistent state.
The unifier's finite-readback theorem covers compound terms. Query answers are
connected to scoped SLD and the least Herbrand model in the function-free
fragment. Rational-tree successes retain a separate finite-readback boundary.
-/

@[expose] public section
