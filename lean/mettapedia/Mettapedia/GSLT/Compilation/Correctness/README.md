# Typed GSLT presentations and Transform execution

Consider the family `Visits` in CeTTa's `examples/TwoVisits.module`. It
asks for a path between two open terms wrapped in binders and for a ground
`finish` judgment. Both must hold at one receiving stage.

```
source files + theory selection + providers
                  |
            Installation  <--- formation and scope
                  |
              Submission
             /          \
   operational graph    inference theory --> Transform calls
             \          /
           typed actions along generating maps
                  |
        diagram and a common receiver
```

## From syntax to a stage

* [ModuleSource](../../LanguageDef/ModuleSource) contains the grammar,
  declaration reader, family syntax, notation and embedded operator terms.
  The caller supplies file contents and evidence for the parse. File access
  and conversion from other formats live in
  [Tools.Formats.GSLT](../../../Tools/Formats/GSLT).
* [SourceInstallation](Presentations/SourceInstallation.lean) assembles the
  selector and its services. Each successful selection pairs a checked
  installation with its source and parse in a submission. An
  [indexed application](Presentations/IndexedApplications.lean)
  supplies notation to the same selection operation. For B the ordinary
  selection resolves `Enabled(A())`, including A's inherited declarations.
* [ContextualMovement](ContextualMovement.lean) opens declared positions.
  Under two `Under` binders, index zero refers to the inner slot. The two
  `Request(x,y)` occurrences under `Pair` have distinct positions.
  [Slot examples](Binding/SlotExamples.lean) explain narrowing, exchange,
  shadowing and the interaction of nested premises with freshness.
  For instance, narrowing the inside-out telescope `[x,b,x]` to its
  two outer slots leaves `[b,_]`. The retained `x` cannot be identified
  by spelling alone. The shared label `b` stays at position one, so the
  two arguments at the original site are positions one and two.
  [Captures](ContextualCaptures.lean) proves bounds and distinctness
  for unambiguous source labels in `slots_spec`. The theorem `slots_shared`
  shows how both positional and named selection preserve visible labels.
* [Family declarations](Families/Declarations.lean) distinguish the source
  of a stage from its identity as a vertex. The site in `Visits` supplies
  a step relation interpreting `mark`. Its target is `Ticket Zero()`.
  For a table provider, `installSite` retains the typed hypotheses and
  their source rows, including equal occurrences. `PermissionRows.module`
  gives the same theory two different tables.

## From a transition to a computation

At B the equation `Wake` relates `Request` to `Job` and the step `Open`
gives the green ticket required by `Call`. Applying `Call` changes the
chosen occurrence. The frames for `Inside`, `First` and `Second` determine
what stays fixed. [ContextualObservations](ContextualObservations.lean)
relates execution to the transition graph, including conversion, steps,
reachability, modal tests and behavior. [RuleExecution](RuleExecution.lean)
explains the ordered premise calls and returns used for derivability.

For a finite batch, [ContextualInd](ContextualInd.lean) establishes three
results in `IndCompiler.Contextual`.

| Result | Meaning |
| --- | --- |
| `compile_iff` | Eventual discovery at a common receiver is equivalent to derivability in the filtered limit. |
| `execution_iff` | One certified choice of legs, installation of the receiving source and Transform queue execution suffice for the batch, and conversely. |
| `carry` | Representatives of an ind-morphism at each occurrence allow a new successful search even when the target index category changes. |

These statements use presentations with free route syntax, effective
support, functors respecting the presented equations and the specified
finite set of objects and edges. A particular proof may need stronger
conditions to move. [ProofTransport](Execution/ProofTransport.lean)
separates moving its lines from establishing a fresh target claim.

## From declared arrows to observations

The two B → C arrows replace `Call` by `Admit` followed by `Release`.
This suffices for a path. A test asking for a single step from `Job` to
`Done` can distinguish the programs. The arrows also differ on `Other`,
which the question never uses. After C → D sends `Other` to `Spare`,
those images coincide.

* [Diagrams](Families/Diagrams.lean) checks routes and cones.
  [Generators](Interpretations/Generators.lean) reads operators, ports
  and sorts, retaining the written actions. [Operator substitution](Interpretations/OperatorSubstitution.lean)
  interprets templates under binders. [RouteReading](Families/RouteReading.lean)
  connects the parsed generators and changes of index to the selected stages.
* [Movements](Interpretations/Movements.lean) gives the action of a map of
  signatures on every kind of statement. It proves that chains, conversions,
  assumptions and formation are preserved by every typed map.
  [Stages](Interpretations/Stages.lean) states what a particular map still
  has to supply, namely images of the declared rules and of the uses of
  contexts and providers. From these it derives the rule obligations, the
  action on states and the equation law of an arrow, and their composition.
* [PathImages](Interpretations/PathImages.lean) treats maps that send a
  step to a path. The rules do not compose an assumed path with another
  one (`assumed_paths`), and a provable path need not be a chain of steps
  modulo the equations (`closure_too_narrow`). The images are therefore
  read as composites of provable paths, or as runs in which the sort
  changes at most once.
  `PathImages` lists what a map has to supply, and `iff_reads` shows that
  nothing less suffices. Most of it can be read off the declarations with
  `ofDeclarations`. A position must go to one whose part can be exchanged
  for any other term of its sort. By `replaces_of_independent` this holds
  when no other field mentions the part. For a filtered diagram of such
  maps, `settled` says that finitely many statements are true in the family
  exactly when one stage settles all of them. The example `Visits` carries
  this out for a call that becomes an admission and a release. If the
  receiver keeps the call as well, the call stays one step, and the map
  satisfies the stronger conditions of `Interprets` (`added_rules`). By
  `missing_link` a stage with a provable step has no such map into a stage
  without rules and providers.
* [PositiveImages](Interpretations/PositiveImages.lean) treats maps that
  identify two constants, such as C → D. An inequality between them can
  become false. The map carries the positive observations, and a test in a
  rule of the receiver is made again at the actual values.
* [LawPreservation](Interpretations/LawPreservation.lean) reads from the
  declarations whether a map keeps the collection laws of its source
  (`keepsLaws`). Parallel composition takes a bag of processes. It keeps its
  laws when a constant is added and loses them when its image takes a list
  ([examples](Interpretations/LawExamples.lean)).
* [CheckedInterpretations](Families/CheckedInterpretations.lean) derives the
  conditions on an arrow from finite checks of its declarations, namely the
  images of operators, rules, positions and provider rows.
  [Actions](Families/Actions.lean) separates these images from the laws of
  the diagram, and [CommutingActions](Families/CommutingActions.lean)
  compares the two sides of a square on every declaration, also on those
  that no question mentions. [ObservationTransport](Families/ObservationTransport.lean)
  moves batches of local tests along the words of a cone.
* [PositionFrames](Interpretations/PositionFrames.lean) checks that the
  indicated position follows the argument through an operator image.
  In CeTTa's `tests/tcalc/argument_positions.module`, `Pair(x,y)` is
  sent to `Flip(y,x)`. The first argument of `Pair` can move, so the
  second argument of `Flip` must be allowed to move. The two candidate
  receivers agree on all root rules. Only one grants this permission.
  [CollectionPermissions](Interpretations/CollectionPermissions.lean)
  retains the selected occurrences on both sides of an equation even
  when a map identifies two members of a set.
* [Composition](Interpretations/Composition.lean) and
  [SuccessorCoverage](Observations/SuccessorCoverage.lean) distinguish
  expansion into a path, preservation of a step, reflection of equality,
  and coverage of outgoing or incoming transitions. Use the conditions
  for the selected observation. A universal test can fail when the receiver
  has an additional successor. For a finite list,
  `CoverageCertificate.ofBounds` derives both coverage fields using
  [one-step bounds](MovementBounds.lean). The finite check on the root
  rules still needs closure under each contextual permission. The listed
  source steps must be possible, since an upper bound may include extra
  targets.

## From a written question to one program

In CeTTa's `examples/EffectiveGrowth.module`, stage n grants the keys below
n. No stage grants them all, and from the gate of one key one can always
drift to the gate of the next. The question whether the gate of key 1 opens
is written at stage 0 and has an answer from stage 2 on.

* **Reading.** [WrittenQuestions](Families/WrittenQuestions.lean) reads each
  part of a question in the language of the stage that it names. By
  `as_written`, a property that maps do not change holds of the question that
  the search receives exactly when it holds of the question as written.
  [FamilyScope](Families/FamilyScope.lean) keeps for each expression the
  definitions on which it depends, and
  [SampledDefinitions](Families/SampledDefinitions.lean) reads a definition
  when an expression uses it. A supply that has nothing to offer at an index
  does not hold up a question that does not consult it there.
* **Parts from several stages.** A goal and its hypotheses can be written in
  different languages. [JointReadings](Families/JointReadings.lean) joins
  their contexts at the receiver. Whether the join commutes with every later
  map can be read from the labels of the caller slots, and `compile_caller`
  in [IncomingSlots](Families/IncomingSlots.lean) then needs no other
  condition on the question. Two rigid objects with one name and different
  sorts are different objects. By `rigid_pair` in
  [CallerSlots](Families/CallerSlots.lean), a map that identifies the two
  sorts respects the join exactly when the names differ.
* **Meaning.** The facts of all stages have a limit, and so have their
  rules. If every arrow acts on open derivations, a question has the same
  answer in both (`limits_agree` in
  [OpenCompilation](Families/OpenCompilation.lean)). It is not enough that
  the arrows preserve closed theorems
  ([example](../../Core/InferenceColimitsControls.lean)). In a finite cone
  every question can be asked at the tip
  ([AnswersAtTheTip](Families/AnswersAtTheTip.lean)).
  [RulesAtCommonStages](Families/RulesAtCommonStages.lean) asks for this
  action only after some continuation of each arrow (`CofinalSupport`).
* **Program.** [CompiledRules](CompiledRules.lean) turns the declarations of
  one stage into a finite list of rules. The program of a family in
  [CompiledQuestions](Families/CompiledQuestions.lean) has four rules. One of
  them compiles the stage that a claim names, which is why the program is
  finite even if the family is not. The others answer a statement, a path
  between two states, and a batch at a common receiver.
  [RuleSearch](RuleSearch.lean) runs such a program breadth first and returns
  to every open choice, so drifting from gate to gate does not hide the stage
  that grants the key.
* **Change of family.** By `carry` in
  [TransportPrograms](Families/TransportPrograms.lean), a batch that succeeds
  in one family succeeds in another after a declared change of index. The
  receiver searches again and may find a different proof.

[IndTransform](Families/IndTransform.lean) puts these parts together.

| Result | Meaning |
| --- | --- |
| `compile_iff_derivable` | The four rules answer a batch after some number of steps exactly when offered images make every square commute at a later stage and the rules of all stages prove its questions. If the batch asks for more than paths, this assumes `CofinalSupport`. |
| `executes_iff_derivable` | The same for the stored program on the live Transform machine, in any frame. |
| `common_execution` | A batch that succeeds has one receiving stage. One installation there answers its questions in order. |
| `Problem.ind_transform` | The correspondence for a question of a file over a written diagram. |
| `Accepted.ind_transform` | The correspondence when the arrows are listed by a function of the index. |

The statements have limits.

* A run without an answer decides nothing, and no bound on the number of
  steps is known in advance.
* The answers to two path questions need not compose to an answer of the
  whole. The rules of all stages are compared with the search only for path
  questions where they do. `composable` in
  [NamedSorts](Observations/NamedSorts.lean) reads a sufficient condition
  from the sort of the first state. Processes with a parallel composition
  pass, and a sort indexed by such processes does not.
* A syntax action compares the two sides of a square on every
  declaration. [QuestionsModulo](Families/QuestionsModulo.lean) also
  gives a separate result for questions with provably equal endpoints.
  The next section describes its hypotheses.
* A reading that identifies rigid objects by spelling alone requires
  unique names. Use [JointReadings](Families/JointReadings.lean) to
  distinguish objects by sort and spelling. A later sort identification
  still needs a compatible join.
* No test decides whether an arbitrary listing of arrows and equations gives
  a filtered diagram. In
  [EffectivePresentations](Families/EffectivePresentations.lean) this is a
  hypothesis of `ind_transform`, while `one_installation` holds without it.
* A path can become stationary or grow longer. It gives no guarantee
  about the number of steps. For a single action see
  [StepQuestions](Families/StepQuestions.lean).

## What can travel along a route

The two arrows in CeTTa's `tests/tcalc/equivalent_routes.module`
send `C` to `A` and `B`. The receiver proves `A = B`. A path to `C`
has the same answer along both arrows. The only rule for `marked`
concludes `marked(A)`, so changing the route can change the answer
to `marked(C)`. [EqualConstants](Observations/EqualConstants.lean)
proves this separation.

[EqualImages](Interpretations/EqualImages.lean) checks the generic
operator equations, including unused operators. A chain of equations
may occur inside a constructor or under binders. The substitution
theorem in [EquationContexts](Interpretations/EquationContexts.lean)
explains why a proof at the formal arguments works for every caller.
With the default `.all` convention these are arbitrary typed arguments.
The `.declared` convention uses [BindingArguments](Interpretations/BindingArguments.lean)
to open the exact abstraction groups specified by the source. It proves
the equation at all such arguments by beta conversion. In
`tests/tcalc/binding_equations.module` the rule `Bodies` compares two
abstractions. Checking the image of the unused constant `C` additionally
requires `Contents` under the binder. The receiver `Partial` lacks that
equation and fails the comparison.

[EqualSquares](Families/EqualSquares.lean) takes the limit of coherent
statements up to equal ends. A statement is coherent if each declared
square gives it equal ends, including after any earlier route. A finite
set closed under the generators suffices to check this. The procedure
can remain open on a cycle producing infinitely many distinct terms.

For each written question `Problem.readModulo` also compares the
images of its parts at the common stage. The theorem
`Problem.compile_modulo` gives eventual discovery and execution at
one installation for the resulting batch. It leaves the proof of the
equations to the receiving theory. No extra axiom is added there.

[WrittenMaps](Families/WrittenMaps.lean) selects alternatives of a
composite map independently. [VisitQuestions](Families/VisitQuestions.lean)
relates the meaning of a mixed batch at one chosen receiver to execution.
[VisitPrograms](Families/VisitPrograms.lean) adds fair search for its
positive statements and operational tests. In
`tests/tcalc/observation_frames.module`, a caller can open an extra
position inside `Watch` for one observation. Premises of a rule continue
to use the declared positions.

[ModalQuestions](Families/ModalQuestions.lean) compares points up to
equations and changes of display. It states the requirements on
preserving steps, reflecting equality and covering successors, according
to the formula and polarity. [RegionalBehavior](Observations/RegionalBehavior.lean)
uses coverage on the named closed region to transport bisimilarity.
These additional requirements apply even at a receiver that answers
all the positive path questions.

`scripts/CheckFamilyModules.lean` reads the family declarations in
`.module` files and checks the corresponding mathematical conditions.

## When two terms differ

The premise `[T] u /= v` holds if applying the laws of the language to both
sides leaves settled terms that differ. The order in a bag does not matter,
nor does the number of occurrences in a set, and an operator may splice its
nested uses. A declared equation relates two values and does not make them one.
The collection `{A,...r}` ends in an unknown rest, and the premise then has to
hold for every collection in the place of `r`.

| `{A,...r}` and `{B,...r}` | Result |
| --- | --- |
| as bags or as lists | They differ for every `r`. |
| as sets | They are equal for `r = {A,B}`, so the premise is not provable. |

* **Collections.** [Apartness](../../../Algebra/Collections/Apartness.lean)
  compares patterns of elements and rests. What two bags have in common can be
  taken away. Two lists are compared from both ends. A common rest of two sets
  has to stay. The tests are sound, and they miss nothing if the elements are
  names and at most one rest ends each side.
* **Terms.** [SettledTerms](SettledTerms.lean) defines the value of a term and
  [ApartTerms](ApartTerms.lean) the test. In
  [ApartValues](ApartValues.lean), `differ_apart` proves that the values of two
  terms that pass it differ for all values of the rests. On complete settled
  terms the test decides whether one displays the other (`differ_iff`). The
  test is stable under [renaming](ApartRenaming.lean) and on
  [instances of templates](ApartTemplates.lean).
* **Premises.** Between complete typed terms an inequality is provable exactly
  if they do not display one another (`inequality_iff` in
  [ProvedInequalities](Interpretations/ProvedInequalities.lean)). A provable
  inequality of settled terms holds for all listed collections in the place of
  its rests (`inequality_instances`). See also the
  [examples](Interpretations/InequalityExamples.lean).
* **Maps.** An inequality can become false if a map identifies two constants.
  [ValuePreservation](Interpretations/ValuePreservation.lean) tests the images
  of the constants, and [ImageInequalities](Interpretations/ImageInequalities.lean)
  carries the inequality to the images, also with unknown rests.
  [StrictChecks](Interpretations/StrictChecks.lean) uses this for maps that
  send every rule to one rule. The identity of a formed theory is one of them
  ([StrictIdentities](Interpretations/StrictIdentities.lean)).

The test can miss a difference. If an unknown rest occurs in the argument of an
operator with a law that does not splice, the operator is not opened. A
collection that ends in an applied variable is told apart from nothing.

## Finding related results

[Derived controllers](DerivedControllers.lean) describe proof-relevant
interpretations. [Typed visits](VisitPolicies.lean) record permissions
and positions. [Live programs](LiveProgramQueue.lean) run a selection
of commands against a shared store. [Dependent stages](SharedStage.lean)
use a step-preserving map for a different purpose than the path image
of `Call` in `Visits`. Each has a separate mathematical interface.

Run `python3 scripts/gslt_module_index.py` from the Lean package to list
subjects, module headings and clients. The columns distinguish dependencies
of the mathematical audit, source readers, other libraries and other
scripts. A development can serve several clients. Independent results,
alternative compilations and examples can also have no importing client.
The audit rejects imports of validation or external format adapters from
the mathematical development.

The `subject` column groups related results by mathematical namespace.
The `role` column distinguishes the focused compiler, shared foundations,
other library clients, alternative compilations and applications.
Use the client columns to check overlap. For example, a control can also
be an imported theorem.
