module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaConjunction
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaControl
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaElaboration
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaLivePublication
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaStrategy
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaLive
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaReduction

/-!
# TMeTTa

Ordinary equations and held syntax use the same binding signature.
The interpretation selects operand demand by field, reads compatible
occurrences under common constraints, and publishes admitted firings
against the spaces they observed.

* `Elaboration.Live.atHead_iff` characterizes the scoped equations visible to a call.
* `Strategy.named_runs` covers scoped sequential applications in the arrow fragment.
* `Query.Conjunction.reads_eq_solutions` identifies the results of a read-only conjunction.
* `Interpretation.historical` reconstructs an earlier view after insertions and retirements.
* `Invocation.models` projects a contextual invocation to its caller's assignment.
* `Presentation.correspondence` relates it to the compiled Invoke declaration.
  `Presentation.live_iff` locates its source in the visible space by stable slot.
  `Presentation.path_iff` accumulates constraints across successive openings.
* `Reduction.evaluate_eq` gives the ordered results of bounded root rewriting,
  including pending paths. `Reduction.returned_iff` characterizes finite answers.
* `Presentation.Dispatch.selectable_iff` characterizes admission of each call site.
  `fallback_iff` requires a completed refutation for every candidate.
* `LivePublication.commitRefined_iff` relates publication after a knowledge
  refinement to the current contextual firing, with a fixed label catalogue.
* `Live.executions_iff` treats editable programs on the collector frontier.
  `Execution.fair_iff` transports weak or strong fairness for endpoint tasks.

The GSLT declaration covers invocation and root activation.
`Reduction.issued_iff` accounts for every generated successor at these
two forms. The frontier also has control, typing and storage operations
with their own operational semantics.
-/
