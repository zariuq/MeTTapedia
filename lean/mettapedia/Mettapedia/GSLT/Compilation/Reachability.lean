module

public import Mettapedia.GSLT.Compilation.Reachability.Aliases
public import Mettapedia.GSLT.Compilation.Reachability.Counting
public import Mettapedia.GSLT.Compilation.Reachability.LambdaControls
public import Mettapedia.GSLT.Compilation.Reachability.Limits
public import Mettapedia.GSLT.Compilation.Reachability.Marbles
public import Mettapedia.GSLT.Compilation.Reachability.PricedDelivery
public import Mettapedia.GSLT.Compilation.Reachability.RhoModalities

/-!
# Executable operational semantics and reachability for a fixed GSLT

`normalForm t` asks one question in the generated native logic.

    μX. (is t ∧ □⊥) ∨ ◇X

In the witnessed reading, expand the box to a conjunction over the
declared rules and the diamond to a disjunction. `RuleModalities.generated`
shows that the language offers this question for each well-sorted target.
`Catalogue.decides_by_rule` proves that any enumeration of the rules
gives the same answer. Dropping every enabled rule gives a false normal
form, as `Catalogue.omitted` shows.

`RuleModalities.interpreted` recovers the outer rule of an interpreted
derivation. `RhoSearch.decides_comm` uses the parallel equations of ρ
to ask about communication alone. Erasing rule labels before asking
the question would call a live receiver a normal form.

There are two ways to justify the outgoing rows used by the same queue.

* `Catalogue.one_step` derives a row from scoped rule matching, premises
  and equation classes. A class can have more than one spelling. In
  `Aliases`, trying only the canonical spelling misses the sole move.
  `Catalogue.establishes` justifies a positive result at a cut and
  `Catalogue.decides` gives both directions on completion.
* `CoherentSearch.valid` uses the generated reader when a language
  already proves coherence of its canonical forms. Its rule reading
  can interpret reflection. `CoherentSearch.covered` derives the closure
  of the reachable domain from a finished pass and the admitted start.
  `CoherentSearch.form_iff` then yields the same native test.

`Catalogue.completion` gives the exact coverage criterion. Only the
reachable classes need complete rows. `Catalogue.eventual` separates
the cost of finding a particular edge from the number of visits.
`Coins` separates both from a resource of the language itself.
`Marbles.threshold` counts target classes, while the three draws
include two occurrences with the same result.

`Lambda.forms_iff` compares with intrinsically scoped λ-reduction.
`RhoSearch.decides` compares with the reflective process GSLT and
`RhoSearch.paid_iff` returns the residual purse as well. The starting
points are elaborated rules and object terms. Parsing, installation
and any particular implementation of the reader are separate.

## Background

* D. Kozen, [Results on the propositional μ-calculus](https://www.cs.cornell.edu/kozen/Papers/mu.pdf),
  Theoretical Computer Science 27 (1983), 333–354, on least fixed points and reachability.
* [Maude Manual, System Modules](https://maude.cs.illinois.edu/manual/maude-manualch5.html),
  on coherence of rules with equations and breadth-first search for final states.
-/
