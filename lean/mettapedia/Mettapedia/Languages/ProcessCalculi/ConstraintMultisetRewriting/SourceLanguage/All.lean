module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Syntax
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Semantics
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.WellFormed
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Toolkit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.BinderCore
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.BinderCoreAnswers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.NestedCore
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Laws
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.LawExtension
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExamplesWellFormed
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleBeta
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleLet
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleSpaces
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleHeld
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleHeldRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleAnnotated
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleTransfer
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleExtension
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleExtensionApplied
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleConstructs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleStuckCall
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.LawDeclarations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.LawRenaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleRenaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleByValue
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleByName
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleRunsAgain
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Hygiene
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ElaborationHygiene
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleCapture
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleCaptureRepaired
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Observation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleWaiting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ObservationRenaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Outcomes
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.AnswerCollection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Worlds
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleRace
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleScopes
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleHandles
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleNew

/-!
# A higher-order source language with explicit holding and running

* `Syntax`: data (binding terms of a signature, names keyed by binder sites), the explicit core
  (`ret`, `apply`, `run`, `let_`, `choice`, `fail`, `query`, `add`, `remove`, `new`, `check`,
  `delay`, `force`), equations, programs, configurations.
* `Semantics`: stores of equations per alternative, the moves, the steps on a bag of alternatives,
  the answers as a bag of reading sets.
* `WellFormed`: the pattern class, lexical scope by sites, distinct sites; each decided. It is a
  syntactic check: it does not ensure principal stores (`ExampleWaiting`).
* `Elaboration`: MeTTa text with marks, declarations, the type discipline, the parameters (strategy
  by position, the two reading bits), the elaboration that inserts holding and running, and the
  reading of text as code at run time, with its arrows at sites fresh for the text it reads.
* **Text read as code without capture**: `Hygiene` (uniform binders along every run, under a
  hygienic reading; two most general solutions give mutual instances), `ElaborationHygiene` (the
  elaboration's reading is hygienic), `ExampleCapture` (the control: a reading at fixed sites
  captures), `ExampleCaptureRepaired` (the same program and choices under the elaboration's reading:
  no capture, the two choices agree).
* **What a configuration shows**: `Observation` (answers, refusals, and waiting with its reason, a
  typed absence; exactly three ways to wait), `ExampleWaiting` (failing and waiting told apart; a
  well-formed program whose `run` waits), `ObservationRenaming` (the renaming law for observations).
* **Alternatives and shared spaces**: `Outcomes` (the set of bags of a program; races; moves that
  leave the world as it is commute), `Worlds` (the design not taken: alternatives as worlds, the
  merge and its laws, the shared semantics as its instance on runs that write nothing),
  `ExampleRace` (the race, both semantics on the measured programs), `ExampleScopes` (moves that take
  fresh scopes commute only up to exchanging them), `ExampleHandles` (the handle counter is shared
  too: two bags without a race on a space). `ExampleNew`: `new` needs an injective supply.
* **Finite answer collection**: `AnswerCollection` keeps completed branches with their constraint
  stores, distinguishes outstanding work from completed emptiness, reopens captured answers against
  one caller at a time, and requires an explicit order before serializing a bag.
* `BinderCore`: the binder core as a fragment at the level of reachable terms; `BinderCoreAnswers`:
  at the level of answers it fails. `NestedCore`: the embeddings of the nested-calls,
  first-order-equations and call-by-need cores, and the first lemmas of their correspondence;
  `ExampleStuckCall`: where the nested-calls core and the language differ (a call that no equation
  answers), and the equation that makes them agree.
* `Laws`, `LawExtension`, `LawDeclarations`, `LawRenaming`: laws that do not depend on the parameters
  (spaces and programs as bags, renaming of bound names, annotated text and its transfer law at the
  move, the elaboration never running computed values, adding an equation whose head is only held as
  data). Their applications and controls: `ExampleTransfer`, `ExampleExtensionApplied`,
  `ExampleRunsAgain`, `ExampleByName`.
* `Example*`: kernel-checked rows for every construct and every clause.
-/
