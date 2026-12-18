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

The [Lean MM0 development](../../../../../metta/mm0/lean/README.md)
exports native proof applications. It accepts both direct derivations and
reconstructed core proof graphs. Stock MM0 verification needs neither the
LCF store nor the matcher.
