module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Examples
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.EffectWork
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.PeTTa

/-!
# Equations of a growing function

An occurrence has a position and a body. Prepare the body with its
calls open. Keep one posting for each rigid key and one for the rows
that can serve any key. Each fresh occurrence needs one compilation
request, an erasure none (`requested`). A call probes two postings.
`Price.one_required` and `Price.minimum` give the corresponding lower
bounds for independent, initially unknown answers. Rebuilding after
each insertion instead has the triangular count in `Price.repeated`.
The actual lookup cost also includes finding those postings and
examining their members. Repeated keys and generic rows can be many.

## Complete bags

* `BagPrograms.implements` accepts any traversal of the two postings
  with the right multiplicities. It compares with the recursively
  interpreted definition for clients using completed bags.
* `BagPrograms.after_swap` lets such a reader keep the code for an
  unrelated key even when filling a deletion gap moved one of its
  rows. Only the removed payload was lost. This permission concerns
  immutable code. It gives no license to follow a stale address.
* `Analysis.last_support` and `Analysis.valid_summary` maintain a
  join with a count at each separating upper test. A stable summary
  can coexist with a changed answer bag.
* `Callability.inserted`, `removed` and `checked` treat the additional
  observation of whether a head has any definition at all. A new
  definition can turn data into a call even for an argument with no
  candidates.
* `Effects.insert_iff` tests just the new row when a bit propagates
  to callers by union. Deletion can leave a cycle supporting itself.
  `Effects.Finite.exact_result` recomputes from direct facts and the
  unchanged boundary, with at most two worklist expansions per
  affected head. The graph must include the dependencies of every
  observed condition.

## Additional observations

* `Programs.live` uses unchanged posting revisions for all the
  questions a specialization copied. Other calls dispatch against
  the new world. A negative lookup is still a lookup. `Reads.replay`
  gives the analogous result for adaptive readers.
* `PeTTa.continuations` recovers the original pattern bindings and
  ordered list of alternatives after arbitrary admitted edits. If a
  consumer observes a particular first answer, physical relocation
  may require a second notification (`Swap.replay`).
* `Machines.TIsa.EquationCompiler.Groups.Live.other_key_iff` applies
  the posting certificate to later use of a compiled word table.

The results concern a fixed view at each entry. They do not give
an active call a new set of candidates midway through its search.
Related techniques include [just-in-time clause indexing](https://www.swi-prolog.org/pldoc/man?section=jitindex),
the [logical update view](https://swish.swi-prolog.org/pldoc/man?section=update)
and Gupta, Mumick and Subrahmanian's [Maintaining Views Incrementally](https://www.cs.umd.edu/projects/hermes/publications/abstracts/mvi.html).
-/
