module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.OneInference
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ConditionOnVariables
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProofsOfAnOldSort
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NoSorts
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ProofSubstitution
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.RecordedEquality
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamesWithArguments
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.LibraryDefinitions
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedTests
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.StoredReadings
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TestsInPortions
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DerivableInferencesExample
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Articles
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NameEmbedding
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Worlds
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WaysBack
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Files
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenProofs
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.PagesAboutTrees
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

/-!
# A logic and its checker

A language definition of a logic says how its judgments are derived. It does not mention proofs. This theory computes a
second family of inferences from it, which does. The family has one more sort, for proofs, and one operation for each
inference. The operation takes the proofs of the premises, and those values that are still unknown when the premises are
read in their order. Every judgment gets a proof as one more argument. To check a proof is to derive its judgment in
this second family.

## The checker is right

* `Page.derives_iff` (`Provability`): a declared judgment is derivable exactly when it has a proof, for every way of
  writing the proofs.
* `Page.statement_unique` (`Statements`): a proof determines what it proves. `RecordedInstances` computes what has to be
  written down for this, and `Legible` says which ways of writing do it.
* `Page.accepted_iff` (`ComputedCheckers`): the computed family derives a sequent with some proof exactly when the logic
  derives it. Here the new sort and the new operations are part of the vocabulary, and `Conservativity` shows that they
  change nothing for the old judgments.
* `checked_iff` (`DefinitionCheckers`): the same for a whole definition, with its equations. It asks only that the
  inferences ask for declared judgments and equations, and a Boolean check, `fits`, computes whether they do.
* `everyReading_iff_portions` (`TestsInPortions`): for a long definition such a check can be made in portions, for some
  inferences at a time.

## Proofs that show their equalities

An inference may ask for an equation `l == r`. A proof for the checker above does not say why the equation holds, and to
find out can be a search without end. Equality can also be a judgment like the others, with proofs: one inference for
each equation of the definition, one for each of reflexivity, symmetry and transitivity, and one for each operation,
which respects it. Then a proof shows every inference that is used.

* `checkedInSteps_iff` (`RecordedEquality`): with such proofs too, a sequent has an accepted proof exactly when the
  definition derives it.
* `checkedInSteps_iff_checked`: so both checkers accept the same sequents.

## A program finds the statement

A checker that can be run is a function of the hypotheses and the proof. `Page.Operations.statement`
(`StatementProgram`) goes through the proof once and returns the judgment that it proves, with a list of the tests that
are left.

* `Page.Operations.derivable_iff`: a term proves a judgment exactly when the program finds this judgment and all tests
  that it leaves are derivable.
* `accepts_iff_equations`, `checked_iff_equations` (`ComputedStatements`): the same for the checker of a definition.
  Here the tests are the equations that the inferences ask for, each with its context and its hypotheses.
* `checkedByInferences_iff_approves`: if no inference asks for an equation, the program answers yes or no, and the
  checker accepts a sequent exactly when the answer is yes for some proof of it. A Boolean check, `untested`, computes
  whether this is so. With `fits` this says what the definition itself derives, without a library
  (`derivesOf_iff_approves`) and with one (`derivesOf_library_iff_approves`).
* `checkedInSteps_iff_approves`: the program also answers yes or no if the proofs show their equalities, for every
  definition.
* `checked_iff_approves`: and it does so for proofs that leave them out, if the equations that are left can be decided.
  The next two theorems give conditions for this.
* `checked_iff_approvesByUnfolding` (`EquationsByUnfolding`): the equations of the definition only say that an operation
  stands for a term. Then the program unfolds both sides of an equation a given number of times and compares them. A
  Boolean check, `equationsUnfold`, computes whether the definition is of this kind.
* `checked_iff_approvesByComparison` (`ComputedTests`): the program compares both sides in another way, for example by
  their normal forms. The conditions are that substitution preserves the equations that it approves, and that the
  definition derives no others and no new statement when it is given them all. The sides are compared without the proofs
  that a term of the checker can contain.
* `derivesWith_library_iff_approves`: with a library the program has the known theorems as hypotheses. The definitions
  of the library can be among the equations that it approves.
* `approvesFrom_eq` (`StoredReadings`): the answer is the same if the program takes the inferences from a table that is
  computed once. For a definition with many inferences this is the program to run.

## What a user adds

* `Page.derivesWith_lines_iff` (`Developments`), `checked_lines_iff`: closed statements, such as the types of
  constants, definitions and known theorems, are hypotheses for the checker. It does not change when a library grows.
* `Page.derivesWith_cut` (`ProofVariables`), `checked_cut`: a hypothesis that has an accepted proof can be left out.
* `Page.proof_composed` (`ProofSubstitution`), `accepts_composed`: the proof of a hypothesis can be put in the place of
  the variable for it, and the result is a proof again.
* `Page.library_adds_nothing` (`Developments`): so a library of theorems, each proved with the help of the earlier ones,
  proves nothing new.
* `Page.derivable_holds` (`DerivableInferences`): a lemma with unknowns, sort parameters and premises of its own is
  derived once. Then it holds at all sorts, at all values, open or closed, and under all hypotheses.
* `Page.library_of_lemmas_adds_nothing`: so a library of such lemmas can be used like further inferences of the page,
  each in the derivations of the later ones, and the page derives nothing new with them.
* `Page.definitions_add_nothing`, `Page.definitions_unfold` (`Definitions`), `checked_definitions_iff`
  (`LibraryDefinitions`): neither do definitions `k == t` of new names, and a new name can be replaced by its
  definition. This follows from a general theorem, `Page.derivesWith_read_iff`: a library adds nothing if its names can
  be read as terms for which all of its lines are derivable.
* `Page.Session.cites_iff` (`Sessions`): a session gets one line after another, as an assumption or with a derivation
  that can cite the lines before it. In the end everything is derivable from the assumptions alone.
* `Page.Publishing.checked_iff` (`Articles`): an article is a whole session as one term, where a published line binds
  its name in the rest. It is derivable exactly when it is the article of a session in which every step is accepted.
* `File.derived_line_by_line`, `File.derivesWith_back` (`Files`): the same for a file whose constants and lines have
  sort parameters, also if it is used with more sorts and operations than it was written in.

## Pages that compute

A page can be used beside a logic to compute in it. It has further judgments, and definitions say what they mean.

* `Page.closed_of_keeps` (`Meanings`): a meaning says which judgments hold where some judgments of the logic are
  assumed. If every inference of a page keeps it, then what the page derives holds.
* `Page.explained_upTo`, `Page.keeps_of_derivable` (`DefinedJudgments`): inferences that define new judgments, one for
  each and with smaller ones among their hypotheses, give them a meaning. Then every inference that is derivable with
  these definitions, used in both directions, keeps this meaning.
* `Page.told_adds_nothing` (`ToldSequents`): so a page whose inferences are derivable in this way adds nothing to the
  logic, whatever it is told that follows from the logic.
* `Page.closed_of_kept` (`Worlds`): a judgment can also speak of something else, for example of the values of its
  variables. Worlds say which judgments hold. If every inference of a page is kept there, then the sequents that are
  valid in all worlds are closed under the page. `Worlds.definitionsHold`: definitions hold in this set if they are
  explained in the worlds, too.
* `Page.derivesWith_back` (`WaysBack`): this includes new sorts and operations, if every new sort can go to an old one
  and every new operation to a closed term.

`CodedDerivations` lets the kernel of Lean check these conditions for a given text.

## The conditions are needed

* `ConditionOnVariables`: a premise that is not a judgment. `NoSorts`: no sort at all, neither in the definition nor
  from outside. In both cases the theorem is false.
* `ProofsOfAnOldSort`: with proofs of a sort that the definition already has, more equations can be derived. The
  computed checker has a new sort for them.
* `NamesWithArguments`: for the checker whose proofs show their equalities, a name of the frame that takes arguments.
* `OneInference`: a way of writing proofs for which a proof does not determine its statement.
* `DerivableInferencesExample`: an inference that is true of everything derivable, and is not derivable itself. Under a
  hypothesis it adds a statement.

## What is not proved here

Outside of the two cases above the program does not decide the equations that a proof leaves. An equation holds up to
the equations of the definition, and whether this can be decided depends on the definition. The programs of this folder
look for no proof, and whether a statement has one is not decided either. That proofs correspond one to one to
derivations is not among the theorems.

## Related work

In a logical framework a judgment is a type, and its proofs are the terms of this type (Harper, Honsell and Plotkin,
*A framework for defining logics*, 1993). Here a proof is one more argument of a judgment. What can be left out of a
proof, because a checker finds it again, was studied for such a framework by Necula and Lee (*Efficient representation
and validation of proofs*, 1998) and by Reed (*Redundancy elimination for LF*, 2004). `RecordedProofs.record` computes
it for an inference whose premises are read in their order. For a general class of type theories Felicissimo (*Generic
bidirectional typing for dependent type theories*, 2024) obtains a type checker from the definition of the theory, and
proves that it decides typing when computation terminates.

`Logic.TierZero.Adequacy.SystemCheckers` applies this to HOL Light, Megalodon, MM0 and Dedukti, and
`Logic.TierZero.Adequacy.LeanPages.Developments` to Lean. `Logic.TierZero.Adequacy.SystemPrograms` says what the program
decides for each of these systems.
-/