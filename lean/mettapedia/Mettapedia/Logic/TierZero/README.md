# Inference, reconstruction and rechecking

A finitary deductive system specifies the judgments and which finite lists of
premises justify a conclusion. A **judgment signature** keeps each instance of
a rule as data and assigns a judgment to every premise position. Two positions
can ask for the same judgment. A proof may use the same subproof at both.

For example, a Metamath-style application of modus ponens gives formation
evidence for `P` and `Q`, then proofs of `P` and `P → Q`, in that order. From
those four judgments we can recover the substitution, apply the rule and
conclude `Q`. By contrast, the rule from `Q` to `P → Q` leaves `P` free.
Specifying `P` makes it a perfectly good explicit rule. Erasing it loses
information. The [examples](Certification/Detachment.lean) prove that no
matcher satisfying the required laws exists for this second presentation.

## What proof reconstruction does

[Kernel](Kernel.lean) gives each explicit application a rule, arguments and
ordered references to hypotheses or earlier nodes. A presentation decides
which premises are discharged side conditions. These decisions are part of
the presentation's mathematical obligations. An unchecked computation placed
there would enlarge the trusted base.

[ProofReconstruction](ProofReconstruction.lean) omits the arguments.
A matcher takes a rule and the ordered judgments of the cited children as
inputs. Its output must instantiate the rule with exactly these judgment
premises. It must succeed whenever an instance exists. For equal inputs,
all possible instances must agree on their entire list of premises and
their conclusion. The argument tuples themselves need not coincide.
This is a functional dependency on instances. It is stronger than simply
assigning inputs and outputs in a [mode declaration](https://www.cs.cmu.edu/~fp/papers/esop96.pdf).

`annotate` supplies explicit arguments while retaining every edge, including
repeated references and unused nodes. `checkImplicit_eq_annotated` lets a
receiver run the explicit checker. A checker that wants to avoid trusting the
matcher can request the annotated proof. A failed reconstruction on a
particular graph does not establish that its conclusion is unprovable.

[Detachment](Certification/Detachment.lean) also gives generalized modus
ponens by iterated detachment after simultaneous substitution. One-way
matching keeps the given facts fixed. [Condensed detachment](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/principal-type-schemes-and-condensed-detachment/50DDD50BD66AE00506F1B264677A0704)
allows both premises to change by a most general unifier after renaming
their variables apart. The example proves the factorization property for
a pair for which neither direction of matching works.

## What counts as a proof

| Question | Mathematical answer | Lean result |
| --- | --- | --- |
| Which judgments follow? | Least deductive closure of the hypotheses | `check_iff_derivable`, `checkImplicit_iff_derivable` |
| Which trees are proofs? | Initial algebra of the indexed polynomial of rule instances and premise positions | `generatedIsInitial`, `derivationEquiv`, `implicit_iff_polynomial` |
| What if a hypothesis is open? | A morphism in the free cartesian multicategory, with a separate variable for each occurrence | `derivable_iff_open`, `cut`, `interpret_subst` |
| What can a client of an LCF algebra build? | Values reachable through the rule constructors | `implicit_iff_reachable` |
| What does sharing preserve? | Conclusions, references and the meaning of unfolding the graph | `annotate_run`, [graph semantics](Certification/Graphs.lean) |
| When can a computation be added? | Conservatively if the extra conclusions are already derivable | `conservative_iff`, [declared computation](Certification/Computation.lean) |

The [correspondences](Certification/Reconstruction.lean) use the existing
[free cartesian multicategory](../RuleMulticategory.lean) and
[indexed polynomial](../../TypeTheory/JudgmentDerivationPolynomial.lean).
The polynomial has one shape per rule instance concluding the given judgment,
one position per required premise, and the premise judgment as its next
index. This is the dependent polynomial construction of
[Gambino and Hyland](https://eprints.whiterose.ac.uk/id/eprint/113158/1/gambino-hyland.pdf).
A translation may implement one rule by a whole open derivation in the
target. Filling the holes commutes with that translation.

LCF protects theorem construction through an abstraction barrier.
The [de Bruijn criterion](https://www.cs.ru.nl/~herman/PUBS/DeBruijn2013.pdf)
concerns independent checking of the resulting proofs. A system can do
both. Agreement on which judgments can be proved does not guarantee that
the original derivation can be recovered from an abstract theorem value.

Tier 0 and Tier 1 classify how computation participates in inference.
Tier 0 requires explicit evidence for object-level conversion. Tier 1 can
invoke a declared computation. Neither designation chooses a wire format,
a trusted executable or a universal interface.

## Two different GSLT judgments

[LeanLogic.module](../../../../../metta/gslt/module/LeanLogic.module) presents
a logic. [ProofReconstruction.module](../../../../../metta/gslt/module/ProofReconstruction.module)
presents the traversal of an implicit proof. Its four state operations
read children, reconstruct arguments, instantiate and discharge a rule, and
test the terminal root. The [interpretation](Certification/ReconstructionSource.lean)
keeps the original judgments and arguments as native values. It introduces
no new object-language binders. `transform_iff` concerns the mathematical
Transform call semantics with these partial operations. A runtime needs
the same interpretation to execute the algorithm.

A page such as LeanLogic.module is short enough to read in one sitting,
which does not make it right. A theorem compares it with an independent
account of the system.

| Page | What it is compared with | Theorem |
| --- | --- | --- |
| LeanLogic.module, theory `Lean` | Typed definitional equality of [lean4lean](https://github.com/digama0/lean4lean), in any environment | [derivable_iff](Adequacy/LeanLogicSource.lean) |
| LeanLogic.module, theory `Extended` | Typed definitional equality of the [specification](../../Languages/Lean/Spec/TypedDefEq.lean) with `let`, literals and projections, in any environment | [derivable_iff](Adequacy/LeanExtendedLogicSource.lean) |
| [HOLLogic.module](../../../../../metta/gslt/module/HOLLogic.module) | HOL Light: the ten inference operations of its kernel, its definitions of the connectives and quantifiers, and its three axioms, over any further constants | [agreement](Adequacy/HOLLogicSource.lean) |
| [DeduktiLogic.module](../../../../../metta/gslt/module/DeduktiLogic.module), theory `LambdaPi` | The λΠ-calculus modulo rewriting, with any signature of constants, definitions and rewrite rules | [agreement](Adequacy/DeduktiLogicSource.lean) |
| DeduktiLogic.module, theory `SimpleTypeTheory` | The same calculus with the signature of simple type theory from the [literature](https://arxiv.org/abs/2111.00543) | [agreement](Adequacy/DeduktiLogicSource/SimpleTypes.lean) |
| DeduktiLogic.module, theory `LevelTheory` | The same calculus with a symbol that is associative and commutative and has a unit | [agreement](Adequacy/DeduktiLogicSource/Levels.lean) |
| [MegalodonLogic.module](../../../../../metta/gslt/module/MegalodonLogic.module), theory `HOL` | A [model](../../Languages/Megalodon/MathdataKernel.lean) of Megalodon's kernel, in any environment of constants, definitions and theorems that it builds | [agreement](Adequacy/MegalodonLogicSource.lean) |
| MegalodonLogic.module, theories `Logic` and `SetTheory` | The same kernel in the environments that it builds from the declarations of its preamble: the connectives, and Egal's set theory with its definitions and axioms | [Logic.agreement, SetTheory.agreement](Adequacy/MegalodonLogicSource/LaterTheories.lean) |
| [MM0Logic.module](../../../../../metta/gslt/module/MM0Logic.module), theory `MM0` | MM0's derivability, for every specification that MM0 admits and whose terms declare no result that depends on a bound argument | [agreement](Adequacy/MM0LogicSource/Agreement.lean) |
| MM0Logic.module, theory `PeanoArithmetic` | MM0's derivability from the 26 axioms of its `peano.mm0` and the definitions that they use | [peano_agreement](Adequacy/MM0LogicSource/PeanoAgreement.lean) |

The theorems speak about the declarations that the loader reads from the
file, and each has a version for the translated program (`transform_iff`,
`execution_agreement`). The comparison with HOL Light also shows what a page
can get wrong unnoticed. Without the inference NONEMPTY its first theory
would be [too weak](Adequacy/HOLLogicSource/Nonempty.lean): it could not
remove a variable that a proof mentions and its conclusion does not. The
theory `HOL` of the page is also compared by itself, with the ten operations
and no axioms: it does not derive `(λx. f x) = f`, which the whole page does.
The whole page does not derive `F`.

The theory `Extended` names no constant and no structure, because the
declarations of an environment add them. A
[page of examples](../../../../../metta/gslt/module/LeanStructures.module)
writes down what the declarations of `And` and `Sigma` add, and
[page_holds](Adequacy/LeanExtendedLogicSource/StructuresSource.lean) says that
its inferences hold wherever the two are declared. The type of a structure may
stand behind a definition, for instance one that stands for `Type`. Then the
inference for a projection also asks what that type is equal to. A structure
whose type stands for `Prop` gives [no projection](Adequacy/LeanExtendedLogicSource/Refusals.lean)
of a field that is no proof. The parameters of a declaration have to be written in the type of
its first type, and the [checkers](Certification/Systems/Lean.lean) test it.

In the comparisons with Dedukti and Megalodon, `==` on the page is the
equality that its equations [generate](../../GSLT/Compilation/Correctness/FamilyEquality.lean):
equal expressions may replace each other anywhere, also below a binder.
Megalodon's kernel compares normal forms instead, and the theorem includes
that every proposition has one. This needs the conditions under which the
kernel admits an environment. With a definition that mentions itself the page
would derive [every proposition](Adequacy/MegalodonLogicSource/Examples.lean).
The kernel also has to shift the type variables of a term that it takes below
a type binder. Otherwise it would accept a proof of a closed proposition that
is [false](Adequacy/MegalodonLogicSource/Capture.lean) in the usual
interpretation.

MM0 distinguishes two statements that differ only in the names of bound
variables, and its page does not. So the theorem about MM0 is about provability
up to renaming. A specification whose axioms do not give the renamed statement
proves [less than its page](Adequacy/MM0LogicSource/SmallTable.lean). The theorem
is exact for theorems about formulas `p` that depend on no bound variable, with
hypotheses that have no free variables. For a theorem about
`{x: nat} (p: wff x)` one direction is proved: the page derives what MM0 proves.
A hypothesis with a free variable holds in MM0 for all values of the variable,
and there the other direction is proved. Everything that MM0 proves from the
axioms of `peano.mm0` is [true](Adequacy/MM0LogicSource/PeanoControls.lean) of
the natural numbers, and the proof goes through the page.

The example theory of Dedukti's page is simple type theory. For formulas with
`⇒` and `∀`, some expression has the type `Prf φ` in the context of the
hypotheses exactly when natural deduction proves `φ` from them
([proves_iff](Adequacy/DeduktiLogicSource/SimpleTypesMeaning.lean)). The
expression need not be normal, and the
[proof](Adequacy/DeduktiLogicSource/SimpleTypesConservativity.lean) assumes
nothing about normalization. It follows that no expression has the type
`Prf (∀p. p)`.

An author can write any constants and equations on this page. The page with such
a theory derives `t ∈ A` exactly when `t` has the type `A` in the calculus modulo
the equations ([agreement](Adequacy/DeduktiLogicSource/TheoryAgreement.lean)).
The equations need not terminate as rewrite rules. In the theory of levels, for
example, `max` is associative and commutative and has the unit `zero`. The page
without one of these three equations does not derive it
([needed](Adequacy/DeduktiLogicSource/Levels.lean)).

The connectives on Megalodon's page add nothing to its core: `Logic` derives a
statement of the core exactly when the core does, and it does not derive
`False` ([Logic.conservative](Adequacy/MegalodonLogicSource/Conservativity.lean)).
With one letter changed in the definition of `\/` the page would derive
[`p \/ q -> p`](Adequacy/MegalodonLogicSource/TheoryExamples.lean), which the
kernel refuses. That the axioms of the set theory are consistent is not claimed.

A second file says what checking a proof involves in the system. It has one
clause for each form of proof and answers a question, for example which types
a term has. Its theorem says that the answers are the right ones, all of them.

| File | What its answers are | Theorem |
| --- | --- | --- |
| [HOLProofs.module](../../../../../metta/gslt/module/HOLProofs.module) | The theorems that the ten inferences of HOL Light's kernel prove | [obtained_iff](Certification/Systems/HOLProofs.lean) |
| [MegalodonProofs.module](../../../../../metta/gslt/module/MegalodonProofs.module) | The propositions that a Megalodon proof term proves | [obtained_iff](Certification/Systems/MegalodonProofs.lean) |
| [MM0Proofs.module](../../../../../metta/gslt/module/MM0Proofs.module) | The theorems that MM0's kernel proves, by the streams that the machine for its proof files accepts | [accepts_iff_derivable](Certification/Systems/MM0Proofs.lean) |
| [DeduktiProofs.module](../../../../../metta/gslt/module/DeduktiProofs.module) | The types of a term in the λΠ-calculus modulo rewriting, in any context | [typing_iff](Certification/Systems/DeduktiProofs/Questions.lean) |
| [LeanProofs.module](../../../../../metta/gslt/module/LeanProofs.module) | The types of a term of lean4lean's theory: Lean's terms without `let`, literals and projections | [typing_iff](Certification/Systems/LeanProofs/Questions.lean) |
| [LeanLevels.module](../../../../../metta/gslt/module/LeanLevels.module) | The order and equality of Lean's universe levels | [order_iff](Certification/Systems/LeanLevels.lean) |

For four systems it is proved that the two files agree: the page derives a
judgment exactly when one obtains it by asking the second file. This is
`agreement_obtained` for
[HOL Light](Adequacy/HOLLogicSource.lean) and
[Megalodon](Adequacy/MegalodonLogicSource.lean), and `asked_iff_derives` for
[Dedukti](Certification/Systems/DeduktiProofs/Questions.lean) and for the
[core of Lean](Certification/Systems/LeanProofs/Questions.lean).
For MM0 the page derives what the second file accepts
([derives_of_stream](Adequacy/MM0LogicSource/Checked.lean)), and the second file
accepts some proof of a theorem exactly if MM0's kernel derives it. The page
derives more only by renaming bound variables, as described above. For whole
files, [MM0Files](Certification/Systems/MM0Files.lean) proves that an accepted
file derives its theorems from its axioms, and that a file has proofs that are
accepted exactly if each of its declarations is justified by the ones before it.

The second file also says when a program checks proofs correctly. The program
gives the names in the file a meaning, with its own representation of terms and
contexts and its own operations on them. Suppose that these correspond to the
mathematical ones, for which the theorem is proved. The program may then run
the clauses, or have steps of its own that satisfy them, and in both cases it
accepts what the system proves and nothing else (`Checks.running` and
`Checks.runtime` in [ProofLanguage](Certification/ProofLanguage.lean)).

The [Lean MM0 development](../../../../../metta/mm0/lean/README.md)
exports native proof applications. It accepts both direct derivations and
reconstructed core proof graphs. Stock MM0 verification needs neither the
LCF store nor the matcher.

## A checker computed from the page

The second files above are written by hand. A checker can also be computed
from the page itself. The result is a second family of inferences, with one more
sort, for proofs. Every inference becomes an operation. It takes the proofs of
the premises, and those values that are still unknown when the premises are read
in their order. Every judgment gets a proof as one more argument. To check a
proof is to derive its judgment in this second family.

[JudgmentsWithProofs](../../GSLT/Compilation/Correctness/JudgmentsWithProofs.lean)
proves this right for every definition whose inferences ask only for declared
judgments and equations. A Boolean check finds out whether they do, and all
pages above pass it. A judgment is derivable exactly when it has a proof, a
proof determines its statement, and the new sort and operations change nothing
for the old judgments. Together with the theorems of the first table this gives
one result for each system: it proves a statement exactly when the checker
computed from its page accepts some proof of it. The systems are meant as in the
first table, for example the model of Megalodon's kernel, and MM0 up to the
names of bound variables.

| System | Theorem |
| --- | --- |
| HOL Light, with its definitions and axioms | [HOLLogicSource.proves_iff_checked](Adequacy/SystemCheckers.lean) |
| HOL Light, with any set of theorems | [proves_library_iff_checked](Adequacy/HOLLogicSource/Developments.lean) |
| Megalodon, with the connectives of its preamble, and with its set theory | [Logic.accepts_iff_checked, SetTheory.accepts_iff_checked](Adequacy/SystemCheckers.lean) |
| Megalodon, with any library that its kernel admits | [accepts_iff_checked](Adequacy/MegalodonLogicSource/Developments.lean) |
| Peano arithmetic in MM0 | [Peano.provable_iff_checked](Adequacy/SystemCheckers.lean) |
| Simple type theory in Dedukti | [SimpleTypes.typed_iff_checked](Adequacy/SystemCheckers.lean) |
| Dedukti, with any signature of closed terms | [typed_iff_checked](Adequacy/DeduktiLogicSource/Developments.lean) |
| Lean without `let`, literals and projections, in any environment of closed terms | [isDefEq_iff_checked](Adequacy/LeanPages/Developments.lean) |

Lean's page above covers terms and their equality. Five more files add the rest
of Lean 4.38: [universe levels](../../../../../metta/gslt/module/LeanLevelEquality.module),
[constants](../../../../../metta/gslt/module/LeanConstants.module),
[inductive types](../../../../../metta/gslt/module/LeanInductive.module) with
structures, [quotients](../../../../../metta/gslt/module/LeanQuotients.module) and
[literals](../../../../../metta/gslt/module/LeanLiterals.module). Together they have
260 inferences. The kernel has confirmed for each of them that a checker can be
computed, and this checker accepts a proof of a judgment
[exactly when the page derives it](Adequacy/LeanPages/WholePageTests.lean). That
the larger page says what Lean's kernel does is not a theorem yet. It was
compared with the kernel by tests, with right and wrong declarations.

What a system does not prove has no accepted proof. So the checkers accept no
proof of falsity for HOL Light, for Megalodon's connectives and for simple type
theory in Dedukti, and no proof of `0 = 1` for Peano arithmetic
([falsity_not_checked, zero_not_one_checked](Adequacy/SystemCheckers.lean)).

A library adds closed statements: the types of constants, definitions and known
theorems. For the checker they are hypotheses, so it does not change when a
library grows. If each theorem of a library is proved with the help of the
earlier ones, then the library
[proves nothing new](../../GSLT/Compilation/Correctness/JudgmentsWithProofs/Developments.lean).
The proofs themselves can be put together: a proof of a hypothesis
[takes the place of its variable](../../GSLT/Compilation/Correctness/JudgmentsWithProofs/ProofSubstitution.lean).
Whether a statement belongs to the library is looked up outside the checker, and
so is whether the system admits a definition: a new equation is taken as it
stands. An axiom of MM0 holds for all formulas, which a hypothesis of its page
cannot say. It has to be written on the page.

What the systems check before they admit a definition `c = t` is enough. If `c`
is new and the check succeeds, the definition proves nothing new about the old
constants, in the system and on its page.

| System | What it checks | Theorem |
| --- | --- | --- |
| HOL Light | `t` is closed, and its type variables occur in the type of `c` | [definition_adds_nothing](Adequacy/HOLLogicSource/Definitions.lean) |
| Megalodon | `t` has the given type | [definition_adds_nothing](Adequacy/MegalodonLogicSource/NewDefinitions.lean) |
| Dedukti | `t` has the given type, perhaps because of rewrite rules | [typed_accepted_iff](Adequacy/DeduktiLogicSource/AcceptedDeclarations.lean) |
| MM0 | `t` has the given sort and mentions no variable besides the arguments and its dummy variables | [library_adds_nothing](Adequacy/MM0LogicSource/Developments.lean), up to the names of bound variables |

Without the condition on type variables HOL Light would
[prove everything](Adequacy/HOLLogicSource/DefinitionsExample.lean). For every page,
[Definitions](../../GSLT/Compilation/Correctness/JudgmentsWithProofs/Definitions.lean)
proves that definitions of new names add nothing, and that a name can be replaced by
its definition.

An inference may ask for an equation `l == r`. A proof does not say why it
holds, and whoever checks the proof has to find out. This can take a long
computation, and there are pages for which it need not end. Proofs can also show
their equalities. Equality is then one more judgment, with an inference for each
equation of the page and one for each operation. This changes nothing about
[which statements have an accepted proof](../../GSLT/Compilation/Correctness/JudgmentsWithProofs/RecordedEquality.lean).

All of this is about derivability. A checker that can be run is a function of a
statement and a proof, and it is
[computed from the page as well](../../GSLT/Compilation/Correctness/JudgmentsWithProofs/ComputedStatements.lean).
If no inference asks for an equation, or if the proof shows its equalities, the
function answers yes or no. The system proves a statement exactly when the answer
is yes for some proof of it.

| System | Which proofs | Theorem |
| --- | --- | --- |
| HOL Light, with its definitions and axioms | All: equality is a judgment of the page | [HOLLogicSource.proves_iff_approved](Adequacy/SystemPrograms.lean) |
| Lean without `let`, literals and projections, in any environment of closed terms | All, for the same reason | [Core.isDefEq_iff_approved](Adequacy/SystemPrograms.lean) |
| Megalodon, with the connectives of its preamble, and with its set theory | Those that show their equalities | [Logic.accepts_iff_approved, SetTheory.accepts_iff_approved](Adequacy/SystemPrograms.lean) |
| Peano arithmetic in MM0 | Those that show their equalities | [Peano.provable_iff_approved](Adequacy/SystemPrograms.lean) |
| Simple type theory in Dedukti | Those that show their equalities | [SimpleTypes.typed_iff_approved](Adequacy/SystemPrograms.lean) |

For a proof that leaves its equalities out, the function returns the equations
that still have to be checked. The system proves a statement exactly when for some
proof all of them are derivable from the page (`Logic.accepts_iff_equations` and
its counterparts in the same file). Whether they can be decided depends on the page.

For two of these systems a function decides them, too. So it answers yes or no for
every proof, and again the system proves a statement exactly when the answer is
yes for some proof of it.

| System | How equations are decided | Theorem |
| --- | --- | --- |
| Megalodon, with the connectives of its preamble, and with its set theory | Both sides are taken back to the page, and their normal forms are compared, as in Megalodon's kernel | [Logic.accepts_iff_approvedByNormalForms, SetTheory.accepts_iff_approvedByNormalForms](Adequacy/MegalodonLogicSource/CheckerByNormalForms.lean) |
| Megalodon, with every library that its kernel admits | In the same way. The definitions of the library are unfolded, and the theorems that a proof cites are looked up | [accepts_iff_approvedWithCitations](Adequacy/MegalodonLogicSource/LibrariesByNormalForms.lean) |
| Peano arithmetic in MM0 | The definitions are unfolded on both sides | [Peano.provable_iff_approvedByUnfolding](Adequacy/SystemPrograms.lean) |

Two general theorems are behind this: for definitions whose equations
[only unfold](../../GSLT/Compilation/Correctness/JudgmentsWithProofs/EquationsByUnfolding.lean),
and for comparisons that
[add nothing to a definition](../../GSLT/Compilation/Correctness/JudgmentsWithProofs/ComputedTests.lean).

Three files write proofs down and show what the function answers:
[one of `T` for HOL Light](Adequacy/HOLLogicSource/WrittenProofs.lean),
[two for Peano arithmetic](Adequacy/MM0LogicSource/WrittenProofs.lean), and
[some for Megalodon](Adequacy/MegalodonLogicSource/WrittenProofs.lean). Among them
are wrong ones, which are refused.

## A kernel that computes, as a page

In the proofs above every step of the logic is written down, at most the
equations are left out. The kernel of a system finds more by itself: it computes
types and normal forms, and unfolds definitions where it has to. Such a kernel
can be written as a page, too. It adds judgments to the page of the logic, for
example that a term has been checked against a type, and inferences that compute.
A second file defines what each of these judgments means in the logic.

Then every inference of the kernel is a statement about the logic: with these
definitions its conclusion follows from its premises. For Megalodon and Dedukti it
can be derived from them. For Lean this is not enough. Many of its inferences need
a proof by cases, or an induction over the inferences by which a judgment holds.
The derivations and the proofs are written down as data, and Lean's kernel checks
them. So the computing kernel answers nothing that the logic does not derive from
the declarations of a file.

| System | Kernel and meanings | Theorem |
| --- | --- | --- |
| Megalodon | [MegalodonComputation.module](../../../../../metta/gslt/module/MegalodonComputation.module), [MegalodonMeanings.module](../../../../../metta/gslt/module/MegalodonMeanings.module) | A proof that is checked proves a theorem, and so do all proofs of a file: [theorem_of_checked, file_proved](Adequacy/MegalodonComputationSource/Files.lean) |
| Lean | [LeanComputation.module](../../../../../metta/gslt/module/LeanComputation.module), [LeanMeanings.module](../../../../../metta/gslt/module/LeanMeanings.module) | If every declaration of a file is accepted, then the logic derives that the file is right: [checked_of_accepts](Adequacy/LeanComputationSource/Files.lean). The kernel can forget the proof of a theorem when it has checked it: [checked_of_short](Adequacy/LeanComputationSource/UnseenValues.lean) |
| Dedukti, without the inferences that decide whether a rewrite rule may be taken | [DeduktiComputation.module](../../../../../metta/gslt/module/DeduktiComputation.module), [DeduktiMeanings.module](../../../../../metta/gslt/module/DeduktiMeanings.module) | If every entry of a file is accepted, then each is right in the signature that the file declares, and every theorem has a proof from the constants and the rewrite rules of the file alone: [checked_of_accepts](Adequacy/DeduktiComputationSource/Files.lean) |

[CodedDerivations](../../GSLT/Compilation/Correctness/CodedDerivations.lean) is
the general theory. [An example](../../Validation/Megalodon/KernelPage.lean)
checks a small file with the kernel of Megalodon, and it shows an inference that
is wrong and has no derivation. The kernel of Dedukti checks two files: one with a
symbol that is [associative and commutative](../../Validation/Dedukti/KernelPage/Levels.lean),
and one with [rewrite rules](../../Validation/Dedukti/KernelPage/Vectors.lean). A
[kernel](../../Validation/Dedukti/KernelPage/CarelessKernel.lean) that compares two
applications without their arguments accepts a vector at a wrong length. If an
inference of this kernel loses a
[premise that it needs](Adequacy/DeduktiComputationSource/NecessaryPremises.lean),
then it has no derivation.

A Dedukti file can write `x => t` and leave out the type of `x`. The kernel fills it
in, and the theorems are about the term that it answers. This is the term of the
file with nothing else changed
([completes_of_checks](Adequacy/DeduktiComputationSource/WrittenTerms.lean)). So
every theorem that a file writes has a proof, and its statement is the one in the
file ([theorem_proved](Adequacy/DeduktiComputationSource/Files.lean)).

These theorems do not say that the kernel finds an answer, and they are about
what its page derives, not about a program that runs the page.

Lean's kernel page has 569 inferences beside those of the logic. Some of them turn
definitions into programs and run them, so that closed terms are computed faster.
For 545 of the inferences a [proof](Adequacy/LeanComputationSource/Proofs) is written
down. The other 24 compare universe levels, and they are shown by the
[values](Adequacy/LeanComputationSource/Levels.lean) of the levels. Some judgments
only guide the search, for example the height of a definition. Nothing is claimed
about them, so the other inferences are right whatever they say
([rules_valid, counted](Adequacy/LeanComputationSource/Kernel.lean)). The theorem
asks two things of a file: every name is declared once, and a declaration mentions
only names that were declared before it. A
[small example](../../GSLT/Compilation/Correctness/CodedDerivations/ProofsByCasesExample.lean)
shows a proof by cases and an induction. An inference of this page that loses its
premises can be wrong. The one for two types with the same elements is
[an example](../../Validation/Lean/KernelPage.lean).

What comes after a theorem of a Lean file does not depend on its proof. The file
declares the theorem by a scheme with its statement and its proof. If the proof is
left out, or replaced by another one, then Lean's logic derives the same as before,
apart from the judgments that show the scheme itself
([derives_iff](Adequacy/LeanComputationSource/UnseenValues.lean)). So what comes
after a file can be checked with a form of the file that has no proofs. The value of
a definition is seen
([definition_is_seen](Adequacy/LeanComputationSource/SeenDefinitions.lean)).

Of the 149 inferences of Dedukti's kernel page 93 are theorems of the logic
([kernel_sound](Adequacy/DeduktiComputationSource/Kernel.lean)). The other 56 decide
whether a rewrite rule may be taken, and the logic has no judgment for that. No
answer about a type or an equation rests on them
([counted, own_part](Adequacy/DeduktiComputationSource/Claims.lean)). A rewrite rule
of a file is an equation of its signature. A file can also declare that a symbol is
associative and commutative, which is a theory with two equations on the page of the
logic. What the kernel page answers for a theory, the logic derives with this theory
on its page ([equal_on_page](Adequacy/DeduktiComputationSource/TheoryAnswers.lean)).
