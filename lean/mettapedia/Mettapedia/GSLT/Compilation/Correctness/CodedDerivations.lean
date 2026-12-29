module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TypedSearch
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Semantics
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Lemmas
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Portions
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SelectedPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.FurtherInferences
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Dependence
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AnswersInNumbers
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TermInstantiation
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DirectSelection
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.RelativeInduction
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.OpenAnswers
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TermWeakening
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AvailablePart
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ImportedSelection
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DefinitionsAtTerms
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AlikeJudgments
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.NamesInDerivations
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.InductionInNumbers
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.OneAnswer
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.StoredProofs
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofTexts
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofsByCasesExample
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.KernelsInWorlds

/-!
# Derivations in numbers

A logic has few inferences. A kernel for the logic has many: it computes, and it has judgments of its own for what it
finds on the way. That the kernel answers nothing wrong follows from one statement about each of its inferences: it is
derivable from its premises, by the inferences of the logic, by the laws of equality, and by definitions that say what
the further judgments mean. Here such derivations are data. The kernel of Lean checks them by computation, for any
logic that is written as a text, and the theorems say what follows.

## A checked derivation proves its inference

* `Derivation.derives` (`Derivations`) is a Boolean function. It checks a derivation on trees whose sorts, operations
  and judgments are numbers. A step names an inference and gives the values of its unknowns. An inference that is a
  definition can also be used from its conclusion to a premise.
* `codeJudgment` (`Judgments`) is the tree of a judgment in numbers, and `codeProved` (`Texts`) is an inference of a
  text in numbers. Different judgments have different trees.
* `derivesClause_sound` (`Pages`): if a derivation passes for an inference, then the inference is derivable on the page
  (`Page.DerivesInference` in `JudgmentsWithProofs.DefinedJudgments`).
* `lemma_holds` (`Lemmas`): so an inference that has a derivation from the inferences of a text holds in everything that
  the text derives, at all sorts and terms and under all hypotheses.

## A kernel for a logic

* `Introducing` (`Introducing`): a text continues a logic and has definitions for its new judgments. The tests are
  computed: a conclusion determines all unknowns, two definitions never fit the same judgment, and a definition assumes
  only judgments of smaller levels (`DefinitionTests`).
* `Kernel` (`Kernels`): besides, every inference of the text has a derivation. `Kernel.of_tests` lists the tests of
  written values that prove it.
* `Embedding.Follows` (`KernelAnswers`): a sequent of the text follows from the lines of a file if it belongs to every
  set in which the logic, the lines and the definitions hold. `Introducing.follows_iff_derived`: for a sequent of the
  logic this means that the logic derives it from the lines. The new sorts and operations of the kernel do not matter.
* `Kernel.answered`: let the kernel be told only sequents that follow from the lines. If the kernel's text derives a
  judgment of the logic, then the logic derives it from these lines.
* `Kernel.holds`: an inference with a derivation holds in every set in which the definitions hold. So one such set in
  which it fails shows that a careless inference has no derivation.
* `Kernel.member`: the table can have further inferences that are no definitions, because a kernel may have judgments
  whose meaning is not a derivation in the logic, for example an order between values. Then the theorem is about sets in
  which these inferences hold as well.
* `Kernel.follows_with` (`Semantics`): such judgments can get a meaning in Lean. If the logic, the definitions and the
  further inferences keep it, then what the kernel answers follows from the lines as before. The conditions are about
  single inferences in numbers. `Semantics.usable` and `Semantics.unfoldable` test which of them need no thought.
* `found_of_coded`, `found_passes` and `allDerived_append` (`Portions`): the tests of a text with hundreds of inferences
  can be computed in portions, one theorem for each.
* `readings_part`, `codes_part`, `settled_part` (`PartsOfTexts`): an inference is read in the same way in every text
  that has it. So a kernel can be a part of a text, and what was computed for the whole text holds for this part.
* `readings_more`, `codes_more`, `fits_more` (`FurtherInferences`): in the same way a text can get further inferences,
  and what was computed for the text and for the further ones holds for both together.
* `ClosedPart.answers_iff`, `ClosedPart.member` (`Dependence`): a text can have judgments of which nothing is claimed.
  If no inference with a claim asks for one of them, which is tested, then they play no part in the other answers.
* `claimed_of_answer` (`AnswersInNumbers`): what every inference in numbers keeps holds of all answers. So something
  can be shown of the answers for some judgments by a test of the inferences for them.
* `closed_iff_kept` (`SetsOfSequents`): that a set of sequents is closed under the inferences of a page is a condition
  on each inference in numbers. `closed_text_iff` says it for the inferences of a text.

## Clauses that are valid without a derivation

Some judgments of a kernel hold only by certain inferences, for example that a term is applied to a list of arguments.
What follows from such a judgment is found by looking at these inferences, or by induction over them. Then a clause of
the kernel need not be derivable. It is valid: in every list of hypotheses in which its premises hold, its conclusion
holds.

* `CodedWorlds`, `Valid` (`ClausesInWorlds`): the worlds in which judgments in numbers hold, and the valid clauses.
* `Layers.Holds`, `Layers.valid` (`MeaningsByInferences`): the inferences that give a judgment its meaning. It holds
  exactly if they prove it, from judgments of smaller rank that may be assumed and from judgments of the same rank.
* `Term.sorted_substitute`, `Scheme.sorted_fill` (`SortedInstances`): instances of schemes keep their sorts.
* `solve`, `solve_right` (`EquationsOfSchemes`): the terms for which the conclusion of an inference is a given judgment.
* `Reasoning.Proof.proves` (`ProofsByCases`): a Boolean function that checks proofs by cases and by induction. Every
  clause with a proof is valid (`Proof.valid`), and so are all clauses of a list, if each has a proof from the ones
  before it (`Reasoning.all_valid`).
* `Reasoning.all_valid_of_entries` (`StoredProofs`): the proofs for a long list are written down and checked in
  portions. `ProofTexts` reads them from texts that leave out most of the values. `ProofsByCasesExample` has a proof by
  cases, a proof by induction, and a clause that is false.
* `Semantics.ground` (`WorldsOfLogic`): the judgments of a logic hold in these worlds as they are derived.
* `Answering.holds`, `Answering.derived` (`AnswersInWorlds`): if all clauses of a kernel are valid, then what it answers
  holds, and an answer that is a judgment of the logic is derived by the logic from the lines of the file.
* `Answering.answered` (`KernelsInWorlds`): the same for a text and the text of its logic, as `Kernel.answered` says it
  for clauses with derivations. `answers_of_part`: a text with fewer inferences answers no more.

## What inferences do not look at

* `respected_of_derived` (`NamesInDerivations`): a derivation makes up no names.
* `answers_iff_of_alike` (`AlikeJudgments`): lines that differ only where no inference looks have the same answers.
* `holds_by_induction` (`InductionInNumbers`): an induction over the derivations of some judgments of a logic.
* `OneAnswer.unique` (`OneAnswer`): if a judgment is asked with some of its terms and tells the others, then what it
  tells is the same in every derivation. Most of what this needs is tested on the inferences in numbers.
* `definition_iff`, `Kernel.use` (`DefinitionsAtTerms`): a definition and an inference of a kernel at chosen terms.

## Finding derivations

`derivation?` and `outlined?` (`Search`) look for a derivation, the second one along an outline. `typedDerivation?`
(`TypedSearch`) does so in a logic whose equations have types. Nothing is claimed about these programs, because what
they find is checked. `evaluated%` (`WrittenValues`) writes a computed value down once, so that the kernel of Lean
compares with it and does not search.

## What is not proved here

An inference without a derivation can still be true of everything that the logic derives. A kernel that is right may
answer nothing: that it finds an answer, or that it stops, is not among the theorems.

## Related work

To prove a statement by a function on data that the kernel of a proof assistant evaluates is called computational
reflection (Boutin, *Using reflection to build efficient and certified decision procedures*, 1997). To use the clauses
of a definition also from the conclusion to the premises is called definitional reflection (Hallnäs and
Schroeder-Heister, *A proof-theoretic approach to logic programming*, 1990 and 1991). That the definitions are
stratified is a condition for cut elimination in a logic with definitions (McDowell and Miller, *Cut-elimination for a
logic with definitions and induction*, 2000).

`Logic.TierZero.Adequacy.MegalodonComputationSource.Files` applies this to the kernel of Megalodon, whose inferences
have derivations. In `Validation.Megalodon.KernelPage` a small file is checked, and an inference that is wrong has no
derivation. `Logic.TierZero.Adequacy.LeanComputationSource.Files` applies it to Lean's kernel, whose inferences are
valid clauses. In `Validation.Lean.KernelPage` one of them is not valid without its premises.
-/
