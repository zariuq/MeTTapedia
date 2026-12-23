module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Exact
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Controls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Live
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Mobile
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Observatory
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Feedback
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Tower
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.SampleControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.PreparationControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.ConsultRevisionControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RuleContextual
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.AtlasControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Readouts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.ReuseApplicability
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallQueue
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.DialogTrials

/-!
# Ordered binding in Transform

Start with `Program` and `Step`. `Exact` recovers the original frame semantics.
For an executable body see `Collect`, its cost in `Scan` and its concurrent
specification in `Atomic`. `Receive` and `WorldStep` implement a single
receiver for sealed worlds. `Repack` and `Mobile` move cargo and closures.
`Search` composes presentations of premises and resumes whole transcripts.
`Nesting` recovers the derivation from its transcript, so that `Tower`
can iterate this construction without increasing the universe of the state.
`Admission`, `Weights`, `Safety`, `Reuse` and `Feedback` distinguish what
the observer can use to select a firing.

`Interpretation` executes a body in an answer effect. `Adaptive` exposes
its requests, including those chosen after a reply. `LocalProgram`
describes the stores those requests can read. See `Preparation` for the
test on a saved record and `SampleStamp` for a checkable reading.
`RuleExpansion` through `RuleBisimulation` give a second construction of
the exact step from individual requests, with an occurrence bijection.
`ConsultTrials` compares local and global priority at a changed cut.
`Competition` isolates the rivals that need reconsideration. For the
expert example `ConsultRevision` computes the decision from additions
alone when the chosen worker's own roster is unchanged.
`Recursive` permits a program to call the same step privately. `Capsule`
and `Atlas` give an evaluator and a growing family of scoped inputs.
`LiveCalls` reads code at the address bound by a task. `LiveCallRuns`
establishes correspondence on task populations, and `LiveCallQueue`
handles ordered submissions in one continuing store. `DialogExecution`
and `DialogMenu` let each typed request modify a responding object in
the same publication as its continuation. `DialogTrials` separates this
semantics from running both requests without interruption.
-/
@[expose] public section
