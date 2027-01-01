module

public import Mettapedia.GSLT.Compilation.AnswerSearch.AllMatchSchedule
public import Mettapedia.GSLT.Compilation.AnswerSearch.Arity
public import Mettapedia.GSLT.Compilation.AnswerSearch.BindingEdits
public import Mettapedia.GSLT.Compilation.AnswerSearch.Boundaries
public import Mettapedia.GSLT.Compilation.AnswerSearch.DataBoundary
public import Mettapedia.GSLT.Compilation.AnswerSearch.Demand
public import Mettapedia.GSLT.Compilation.AnswerSearch.Determination
public import Mettapedia.GSLT.Compilation.AnswerSearch.EndScopeControls
public import Mettapedia.GSLT.Compilation.AnswerSearch.EndScopeOffers
public import Mettapedia.GSLT.Compilation.AnswerSearch.HOLFinite
public import Mettapedia.GSLT.Compilation.AnswerSearch.HornExamples
public import Mettapedia.GSLT.Compilation.AnswerSearch.HornSupport
public import Mettapedia.GSLT.Compilation.AnswerSearch.OpenObservers
public import Mettapedia.GSLT.Compilation.AnswerSearch.OrderIndependentFold
public import Mettapedia.GSLT.Compilation.AnswerSearch.PatternFusion
public import Mettapedia.GSLT.Compilation.AnswerSearch.PatternProgram
public import Mettapedia.GSLT.Compilation.AnswerSearch.PortUseControls
public import Mettapedia.GSLT.Compilation.AnswerSearch.ReflectedCode
public import Mettapedia.GSLT.Compilation.AnswerSearch.Regions
public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeCounts
public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeStreaming
public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedObservations
public import Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTaSharedProgram
public import Mettapedia.GSLT.Compilation.AnswerSearch.SpecializationControls
public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationControls
public import Mettapedia.GSLT.Compilation.AnswerSearch.UnboundedContexts
public import Mettapedia.Languages.MeTTa.PeTTa.CompletedEquationControls

/-!
# From moded inferences to completed PeTTa searches

The source and target of these results are mathematical languages.
They concern neither a particular executable nor the parsing of
source files by a host.

## Meaning and counting

* `Reported` is the inductive judgment for finite observations.
  `Definition.Ends` is its completed bag. A finite first answer
  need not wait for the other branches. Negation and exhaustive
  collection require an end marker.
* `compile_iff` gives the two directions of translation.
  `Stream.compiled_iff` gives executable finite-depth witnesses
  for written order. `possible_counts` characterizes all possible
  bags, including when separate invocations choose different first
  answers. `count_derivations` and `count_observed` identify the
  proof family when no observations need to be chosen.
* `Scoped.Page.counts` relates completed runs to the original
  binder-aware inferences, counting named proof histories. The
  hypotheses require a finite list of rule sites, finite inputs,
  the input and output mode check, decidable guards, faithful
  value encoding and the local equation shapes. The equations
  for context lookup stay fixed when the context grows.
  `Scoped.Identity.arbitrary_size` counts all copies in a
  four-equation realization with fresh and hypothetical premises.
  `Scoped.Frame.faithful` recovers the full question, including
  the telescope and family information needed by some rules.
  `Scoped.ScopeCollision.Family.multiplicity` counts exactly the
  assumptions retained after weakening under a fresh binder.
  `Scoped.Pattern` checks output patterns in the extended context
  before exposing any value to an observer. `RecursiveObservations`
  closes these observations under mutual recursion.
* `ModedHorn.authored_finite` specializes to the canonical
  first-order Horn language with a finite provider index.
  `ModedHorn.support` compares answer membership with the terminal
  table, and `ModedHorn.one_copy_iff` characterizes when a single
  copy of each result suffices. `Horn.least_at_completion` relates a completed
  definite query to the annotated least model without requiring
  the whole model to be finite.
* `OpenAnswers.existential` describes all joint instances of
  positive recursive answers, using one substitution per packet.
  The caller supplies correctly freshened sites. The theorem
  concerns unification of terms. Inspecting an unknown as a
  function or by a value test requires a separate stability law.
  `OpenAnswers.first_models_iff` characterizes when committing the
  first answer still covers every compatible assignment.
  `OpenAnswers.determined_iff` identifies full determination in
  such a branch with groundness after applying the substitution.
  A successful unification with an alias can leave it open.

## Transformation laws

* `Equations.inline_correct` and `PeTTaExecution.unfolded_counts`
  allow repeated unfolding on selected recursive edges.
  `Specialization.specialize` partially matches actual PeTTa
  equations, retaining the substitution of each surviving row.
  `PatternFusion.sequential` checks the roles of the pattern
  constructors as well as equality of the remaining solutions.
* `Equations.replace_within` protects a region closed under calls.
  `PeTTaExecution.replace_modules` permits replacing an imported
  library by bag equivalence for recursive bag clients.
  `Equations.replace_refining` covers first-answer clients using
  the stronger observation of finite prefixes. An ordered total
  export also suffices by `Equations.replace_total`.
  `PortUse.Plan.replace` distinguishes first answers, finite
  prefixes and bags at individual imports of a recursive client.
  `BagFold.replacement_iff` gives the exact exchange condition
  for folding completed bags, including nondeterministic updates.
* `Arity.dynamic_iff` characterizes the arity information required
  across dynamic calls. `ReflectedCode.same_iff` describes what is
  observable through public pattern queries, and `let_is_visible`
  shows why a valid computation rule can change those queries.
* `SmallPeTTa` supplies both the eleven-equation program and the
  ten-equation program sharing its conditional. The latter preserves
  bags but can change the first answer. `HOL` uses proof-directed
  inputs and connects two checkers to the primitive HOLLogic
  theorem and equality judgments. `HOL.FiniteProgram` checks the
  ordered children using three equations. Inputs must pass through
  the layout, which checks the local rule and arity. The result
  does not authenticate arbitrary encodings or enumerate proofs.

## Pairs of rule edits

`PairedEdits.dormant` characterizes when two additive rule changes
that are individually invisible to a caller produce a new answer
together. `BindingEdits.interaction` treats replacement of two binding
rules. It gives the exact quotation depths at which only the pair
changes the branch taken in the closed Boolean fragment.

## Private search

`PrivateBags.first_iff` and `collect_iff` compare one firing at a
time with parallel expansion of independent obligations. A reply
can be available even when the bag will never finish. For completed
bags, `Offers.close_all` identifies the results of a maximal step
on the enclosing occurrences with the product of the possible local
observations. These first replies are selected nondeterministically.

One expansion must include all matches of the clause. For a closed
finite group, `AllMatches.two_rounds` constructs the snapshot readers,
the seal and the consuming projection. `all_projections` keeps each
chosen member paired with its own remainder. `both_schedules` proves
uniqueness of the maximal group at each cut. `charge_both` counts
the subsets charged even when the answer is unique. An unfinished
enumeration cannot justify absence.

## Machine boundaries

`PeTTaExecution` proves both directions for the pure equation fragment
of the list-based PeTTa machine. Local realization checks concern
the selected syntax and environment, never the termination of the
enclosing computation. `PeTTaFirst` and `PeTTaCollection` treat the
actual streaming delimiters, with the caller's bindings, the world,
and the fresh allocation supply. Their observations distinguish
interruption from an empty search and raw list order from the bag
of independently renamed answers.

`StreamingRealization.compiled_reports` lifts recursive equations
to streaming configurations under a local dispatch and body
invariant. It covers quoted inputs, finite lists of matching rows
and nested delimiters. Each packet retains its own bindings.
`StreamingRealization.readback` derives a typed bag from an arbitrary
completed output. `Scoped.Page.streaming` counts the original named
histories. `Scoped.Observations.first` characterizes the first
matching output at a declared site by a finite source prefix.
-/
