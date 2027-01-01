module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Examples
public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Space

/-!
# Term records for the processor

An expression word points to its length. The previous word belongs
to the host. A freshly built record uses two fixed words plus one
word per part. The parts can be equal, or can refer to a shared
subexpression. The link between the concrete and abstract readings
of a payload is `Holds`.

* `encodable_iff` and `integer_roundtrip` treat the sign bit of a
  packed integer. `Holds.test_eq`, `headed_iff` and `Holds.access`
  justify shape tests and the loads behind them. `WordBounds.group`
  needs a bound on the displacement before testing an unsigned sum.
* `Clauses.open_shared` and `Clauses.every_body` explain which variables
  must remain shared when a satisfied test leaves the clause.
* `Build.answers`, `Build.handoff_iff` and `Build.fits_iff` give the
  exact outcomes of a constructing turn with lexical continuations.
  `Build.reserve_eq` proves that one successful reservation can replace
  all the checks inside a turn. A failed reservation can use the
  checked path. `Build.original` protects the old roots at a handoff.
* `Compact.all_holders` connects the graph worklist to packing by rank.
  Header words are copied, the host cache is cleared, references in
  fields are forwarded, and all holders must be updated. `Plan.minimum`
  gives the space lower bound for this layout when separate records
  stay separate. `Owners.exact_footprint` characterizes the additional
  agreement required of external values across invocations.

The forwarding operation is specified mathematically, independent
of a particular bitmap or table representation. For an implementation
of relocation with a block offset table, see Kermany and Petrank,
[The Compressor](https://csaws.cs.technion.ac.il/~erez/Papers/compressor-pldi.pdf).
The present results address a fixed cut. They do not model simultaneous
writes by a running mutator.
-/
