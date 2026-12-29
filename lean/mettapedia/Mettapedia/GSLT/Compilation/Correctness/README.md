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

## What is proved for each kind of question

Besides a derivation one can ask for a path, for a single step, whether two
points are equal or different, whether anything else can happen, for a modal
formula, and whether two points behave alike. For each of them the tables give
the theorem, what it assumes, and what the compiler accepts although it does
not meet the assumption. There the compiler leaves the question open.

**One definition.** The theorems compare the definition with the runs of its
compiled program.

| Question | Theorem | Assumes | Accepted, but not covered |
| --- | --- | --- | --- |
| A step, a run of steps, an equation | `Program.observed`, `Program.verifies` in [ContextualObservations](ContextualObservations.lean) | Nothing | Nothing |
| A path | `Program.reaches_iff`, `Program.joins_iff` in [PathSearch](Interpretations/PathSearch.lean) | Nothing | Nothing |
| These are all steps from a point, or there is none | `step_listed`, `no_step` in [ConstructorLaws/Definitions](../../LanguageDef/ConstructorLaws/Definitions.lean) for the steps of the definition itself. `Program.coverage_of_finished` in [FinishedSearch](Execution/FinishedSearch.lean) for the claims of its program. | Each equation says that one constructor cancels another, the collections have the declared laws, and a condition asks for a step of what stands inside the left side (`Laws.check`). Then a finite list has all steps: put the term in its canonical form, and try each rewrite at the whole term and at the parts of a collection that it needs (`Laws.steps`). For the program: a search that has come to its end. | Other equations. If they make a term equal to finitely many others, the lists of all of them are complete (`class_listed`). If to infinitely many, a search that stops has shown nothing (`late` in [EndlessClasses](../../LanguageDef/ConstructorLaws/EndlessClasses.lean)), and for some definitions no algorithm decides it (`stepModulo_not_decidable` in [UndecidableEquivalence](../../../Languages/PartrecMachine/UndecidableEquivalence.lean)). A point whose steps have infinitely many different ends has no finite list (`finite_iff` in [FiniteCoverage](Observations/FiniteCoverage.lean)). |
| Two points are different | `Program.different_of_finished` in [FinishedSearch](Execution/FinishedSearch.lean), `ContextualInvariant.no_equiv` in [SuccessorCoverage](Observations/SuccessorCoverage.lean), `canonical_of_equal` in [ConstructorLaws/Definitions](../../LanguageDef/ConstructorLaws/Definitions.lean) | A search that has come to its end, or a set of points that no equation leaves, or, if each equation only cancels a constructor, two different canonical forms | Two points for which none of these is found |
| A modal formula | `Program.modalities` in [ContextualObservationReceipts](ContextualObservationReceipts.lean), `Modal.Question.meaning` in [ModalQuestions](Families/ModalQuestions.lean) | Nothing | For the meaning nothing. Evidence for both answers to every formula exists exactly if the steps from each point have finitely many ends up to the equations (`Tests.signed_iff`). |
| Behaviour | `Program.behavior` in [ContextualObservationReceipts](ContextualObservationReceipts.lean) | Nothing | Nothing |
| All of these with `not J(a)` | `Program.run_graph`, `Program.observed_with_not` in [StepsWithNot](Observations/StepsWithNot.lean) | No name leads back to itself through `not` | Nothing. A definition with such a circle is refused. |

**A growing family.** Each accepted arrow has an image for every inference and
every rewrite. It sends a step to a path, which can be empty.

| Question | Theorem | Assumes | Accepted, but not covered |
| --- | --- | --- | --- |
| A path, an equation | `Family.common_stage` in [FamilyMovements](Observations/FamilyMovements.lean), `discover_iff` and `execute_paths` in [FamilySearch](Observations/FamilySearch.lean) | Nothing | Nothing |
| A step | `Family.common_stage`, `execute_at_once` | Each arrow sends a step to a step. | An arrow that replaces a rewrite by nothing or by several steps. The step can be lost (`obstruction_erased_step` and `obstruction_expanded_step` in [DeclaredModalTransport](Observations/DeclaredModalTransport.lean)). |
| These are all steps from a point | `answers_iff`, `coveredAt_of_arrows` in [LaterStages](Observations/LaterStages.lean) | No later stage adds a step from this point, up to equations that may come later still. This is also necessary. | An arrow that adds a rewrite or an equation (`PointControls.new_result` in [OperationalColimitPoints](../../Core/OperationalColimitPoints.lean)) |
| Two points are different | `distinct_iff` in [LaterStages](Observations/LaterStages.lean) | No later stage identifies them. This is also necessary. | An arrow that identifies two constants or adds an equation (`PointControls.late_equal` in [OperationalColimitPoints](../../Core/OperationalColimitPoints.lean)) |
| A modal formula | `modal_at`, `boxes_iff` in [LaterStages](Observations/LaterStages.lean) | For `◇` the same as for a step, for `□` and a negated `◇` as for all steps, for a negated point as for two different points. Only the points count that the formula visits. | As in these three lines |
| A modal formula without negation and `□`, with `◇` for "some path leads to" | `Family.possible_by_paths` in [LaterStages](Observations/LaterStages.lean) | Nothing | Nothing |
| Behaviour | `behaviour_at` in [LaterStages](Observations/LaterStages.lean) | A region that no step leaves and to which no later stage adds a step | As for all steps |
| Two points that behave alike keep doing so along an arrow | `keeps_iff`, `keeps_of_covers` in [AlikeAlongArrows](Observations/AlikeAlongArrows.lean) | Each new step from the image of one of them is answered by a step from the image of the other, and the ends behave alike. This is also necessary. An arrow that covers the steps has no new ones. If the constructor of a point decides how it behaves, a finite test of the constructors decides it (`Interpretation.check_iff` in [BehavioralFamilies](BehavioralFamilies.lean)). | In general no test decides it (`no_test`). The same arrow can keep it into one receiver and not into another one (`Controls.same_arrow`). |
| All of these at a last stage | `tests_at_tip`, `formulas_at_tip`, `behaviour_at_tip` in [LaterStages](Observations/LaterStages.lean) | The cone has a tip and no arrow leaves it. For single steps, each arrow sends a step to a step. | A family without a last stage |
| All of these with `not J(a)` | `common_stage_with_not` in [StepsWithNot](Observations/StepsWithNot.lean) | The arrows also carry the claims `not J(a)` that hold. | Nothing. The compiler leaves each arrow out of a definition with `not` open. |

**Two ways to a proof at the receiver.**

| | Theorem | Assumes |
| --- | --- | --- |
| Carry a given proof | `accepts_carried` and `has_images_iff` in [GivenProofs](Execution/GivenProofs.lean), `Projection.given_evidence` there for steps, runs and equations. For a table that grows see [ProofTransport](Execution/ProofTransport.lean). | Each inference that this proof uses has an image, at the claims where it is used. The lines keep their order. Images for other inferences are not needed. |
| Find a new proof | `carry` in [ContextualInd](ContextualInd.lean) and in [TransportPrograms](Families/TransportPrograms.lean), `Change.discover` in [FamilyReindexing](Observations/FamilyReindexing.lean) | Every inference has an image, as for each accepted arrow. This says nothing about the given proof. |

If a given proof cannot be carried, the claim can still have another proof
(`Controls.other_proof`).

**A recorded answer to a modal question** names the steps, the differences and
the lists of steps on which it rests. It arrives at the receiver exactly when
each of them holds there (`arrives_iff` in
[RecordedAnswers](Observations/RecordedAnswers.lean)). The question itself can
be asked again at the receiver, and its answer there does not depend on the
record.

| What the map does | The record arrives | The question at the receiver |
| --- | --- | --- |
| It identifies the ends of a step. | Exactly if the receiver has a step from this point to itself (`erased_iff`) | `◇ φ` is open. The record shows `φ` at the point itself. |
| It replaces a step by a path of several steps. | Exactly if the receiver also has the direct step | `◇ ⊤` stays true (`some_step`). `φ` holds after the whole path (`after_steps`), and `◇ φ` is open. |
| It identifies two points that a formula or an inference tells apart. | Never (`difference_lost`, `condition_lost`) | Open |
| The receiver has further steps. | Exactly if each of them ends at the image of a recorded one | `□ φ` holds exactly if `φ` holds after the further steps (`box_remaining`), when the record shows it after the others. `□ ⊤` stays true. |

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

## Conditions

An inference can have the premises `[S] a == b`, `[S] a /= b` and `not J(a)`.
A rewrite or an equation asks such a condition through a judgment of its own,
whose only inference has this premise. It is the same as to write the condition
where it is asked (`WithTests.meaning_byName` in
[AbsentPremises](../../Core/AbsentPremises.lean)).

`not J(a)` holds when no claim `J(a, b)` does, in the same context and under
the same hypotheses ([DeniedJudgments](Interpretations/DeniedJudgments.lean)).
What this means for the whole module is not clear at once, because what has no
derivation depends on what has one. With `p` if `not p` there is no meaning,
and with `p` if `not q` and `q` if `not p` there are two.

| Result | Meaning |
| --- | --- |
| `Program.existsUnique_of_written` | A module has exactly one meaning if none of the names written in it leads back to itself through `not`. |
| `execution_iff_with_not` | Finitely many questions hold in the limit of a family exactly when one installation at a later stage answers all of them in one run, from finitely many claims `not J(a)` that hold there. |
| `Family.compile_iff` | A search finds exactly what holds, if the claims `not J(a)` that hold can be recognized from evidence. |
| `Family.carry_iff` | A map of families carries what holds exactly when it carries the claims `not J(a)` that hold. |

The first is in [AskedNames](Interpretations/AskedNames.lean), the others are in
[AbsentPremisesInFamilies](AbsentPremisesInFamilies.lean). The arrows of a family
have to carry the claims `not J(a)` as well. They do so where nothing is added to the inferences for `J` and for
what they ask (`Layered.same_inside`). In
[AbsentAnswers](../Hosting/Premises/AbsentAnswers.lean) the evidence is a table
of answers that has come to its end.

* **Below a binder** a condition is asked for a name. `x /= c` and
  `not built(x)` can hold for the name and fail for a term in its place. So a
  step below a binder that rests on them is a step for the name. An open
  derivation that keeps its conditions as inputs can be used at each instance
  at which they hold
  ([OpenConditions](Interpretations/OpenConditions.lean)). To discharge a
  condition for all instances it has to hold at all of them
  ([StableGuards](Interpretations/StableGuards.lean)).
* **A rest in an inference** stands for a collection. An inference about
  `{P,...rest}` applies to a bag for each way to take an instance of `P` out of
  it ([RestsInInferences](Interpretations/RestsInInferences.lean)).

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
