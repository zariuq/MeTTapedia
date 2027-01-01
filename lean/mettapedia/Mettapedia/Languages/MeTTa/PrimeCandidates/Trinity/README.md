# Operational, intensional and extensional program comparisons

The entry [Trinity.lean](../Trinity.lean) collects concrete programs with
separately constructed execution, typing and model maps. The common triangle
interfaces live in `Computability.ComputationalTrinity`; a commuting comparison
is weaker than an exact correspondence.

| Example | Mathematical content |
|---|---|
| [Queens](Queens.lean) | In the ordinary search, answer occurrences, placement derivations and legal boards correspond at every size. A repeated successful choice loses this last bijection. A repeated rejected choice may still change the number of waiting branches. |
| [Changing the order of offers](QueensOrder.lean) | Permutations preserve all answer and question bags. Board counts determine whether the proofs can be paired. To move a specific proof by rank, each column needs its indicated occurrence. Moving through two permutations agrees with moving directly. An ordered stream also needs agreement on the prefix already shown. |
| [Suspended queens](QueensFrontier.lean) | Move the saved branches and their continuations under reply binders. Exact reads distinguish two proofs of the same rejection. Reordering commutes with repair on the full evidence records. |
| [What the solver keeps](QueensObservations.lean) | When guards use only decisions, dropping consumed continuations still permits reconstruction of the lifted program and all future answer bags. A client reading the reason can distinguish the discarded alternatives. Pending code still matters. |
| [Partial boards](QueensPartial.lean) | Separated prefixes with supplied guards determine which boards and questions occur. Products of offer counts restore multiplicity. For ordered resumption, retain replies at reached prefixes, including the rejections. |
| [Ordered repair](QueensRows.lean) | Keep the menu, depth and reached offers. Repair gives the fresh ordered tree and commutes with a menu permutation. With distinct offers, withdrawing one reply inspects at most one row at each depth. |
| [Waking a blocked search](QueensWake.lean) | With independent edits, a blocked reader restricted to current questions needs exactly those on some feasible completion to find any board. `by_masks` computes this set for positive columns. An ordered reader can need an earlier rejection too. |
| Append | Authored recursion, admitted typing and set recursion agree on the same program; the comparison is not globally exact. |
| Binary arithmetic | Declared binary datatypes and equations have typed computations and a unary-valued interpretation. Native-oracle agreement remains an explicit backend premise. |
| Log2 | The written nonstructural equation is admitted through its set solution; the readout loses input distinctions. |
| Streams | Finite observations can terminate although the stream does not. Hyperset readout preserves branching while forgetting multiplicity and cycle length. |
| Reverse | Plain and accumulator reversal agree extensionally, with different operational costs. |
| Graded identity | Stored occurrences and charges preserve more than value support or total grade. |
| Demand | Eager, shared and resampled computations agree only under the stated bag, support or effect observer. |

In the queens developments, `Frontier.issued_iff` concerns the prefix
before the first unanswered guard. `Natural.Recorded.repair_square`
also covers a change of reply table, including withdrawn evidence.
It uses the request record of [BranchRevision](../../Relay/BranchRevision.lean).
For a decision alone it is enough to preserve the yes-or-no result.
For a proof observer `Natural.GuardEvidence.origin_injective` shows
how to compare rejection witnesses by their row at positive distance.

`Partial.comparison` compares the set reading with the typed return and
waiting branches of a single call. `Partial.revised` also connects their
erasure to a compact record from an earlier table. `Partial.weighted`
allows one visit per distinct column at a given board for the counted
observer. It assumes a fixed menu and pure replies. A question still
contributes its offered column, including an illegal square whose guard
has yet to answer. The formula excludes the supplied starting rows.

Every joined theorem uses the same program and the stated maps. Set-model
agreement is not syntactic readback, and a specimen does not settle a global
foundation or execution policy. Additional examples should reuse these maps
and interfaces rather than introduce another notion of a three-face triangle.
