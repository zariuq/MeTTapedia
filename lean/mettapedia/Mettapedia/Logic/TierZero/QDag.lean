module

public import Mettapedia.Logic.TierZero.QDag.Authority
public import Mettapedia.Logic.TierZero.QDag.Frontier
public import Mettapedia.Logic.TierZero.QDag.Schedule
public import Mettapedia.Logic.TierZero.QDag.Transaction

/-!
# Sorted proof graphs with reusable storage

* `Uses` cuts an acyclic graph at ordered boundaries and non-linear outputs.
* `Tree` compiles the remaining pure trees. `Authority` relates successful
  evaluation over a licensed bank to the logic's finitary derivations.
* `Layout` preserves and reflects results of a fixed proof graph.
  `Layout.slice_and_place` combines checked slicing and last-use allocation.
* `Schedule` places the permitted exchanges and pruning before allocation.
* `Store` gives local allocation and operand laws. `Commits.capacity` connects
  exact peak reference counts to atomic records, including failed probes.
-/

