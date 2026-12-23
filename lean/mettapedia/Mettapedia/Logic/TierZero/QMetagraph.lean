module

public import Mettapedia.Logic.TierZero.QMetagraph.Paths
public import Mettapedia.Logic.TierZero.QMetagraph.Outcomes
public import Mettapedia.Logic.TierZero.QMetagraph.Library
public import Mettapedia.Logic.TierZero.QMetagraph.Directory
public import Mettapedia.Logic.TierZero.QMetagraph.ScopedImports
public import Mettapedia.Logic.TierZero.QMetagraph.Guarded
public import Mettapedia.Logic.TierZero.QMetagraph.FixedPoints
public import Mettapedia.Logic.TierZero.QMetagraph.Transport

/-!
# Quantitative metagraphs

The same stored graph can be read in several ways. Theorems in this
library state which observations each reading preserves.

* `Library` separates logical support from declaration dependencies for
  selective reads and grades. `Outcomes` distinguishes witnessed paths,
  universal safety, answer coverage, termination and infinite production.
* `Projection` connects the existing metagraph projection to the Q-DAG
  slice and placement theorems. Only premise occurrences must descend.
* `Block` binds simultaneous equations over the sorted binding signature.
  `Guarded` provides a productive interpretation for streams. `FixedPoints`
  separates inductive proof from coinductive support.
* `Imports` and `ScopedImports` give conditions for using local judgments
  in an incoming proof article. Relay clause relocation is in
  `Mettapedia.Languages.MeTTa.Relay.QMetagraph`.
* `Transport` distinguishes observation, ownership and effect ordering.
* `Execution`, `Views` and `Paths` relate finite paths, derivations,
  annotated sequential presentations and indexed segments. `Directory`
  gives a selective lookup law for independently expandable frames.
-/

