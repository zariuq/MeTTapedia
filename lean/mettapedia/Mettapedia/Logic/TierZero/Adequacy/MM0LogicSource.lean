module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Checked
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.EveryTable
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoControls
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTablePage
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.FreeSort

/-!
# The MM0 page is MM0

`MM0Logic.module` writes the logic of Metamath Zero as a language definition: one judgment, `theorem(p)`, and one
inference, conversion by definitions. A specification extends it by sorts, terms, definitions and axioms, one line for
each declaration; the theory `Peano` in the file is an example. The modules below compare the page with the kernel of
MM0 (`Languages/MM0/Kernel`), which has a table of declarations and the relation `Derives`.

The comparison is up to the names of bound variables. It is exact for theorems whose regular variables depend on no
bound variable and whose hypotheses mention none outside a binder. Each of the two conditions is used in one direction.
A theorem about `{x: nat} (p: wff x)` is derived if MM0 proves it (`derives_of_provable`), and a theorem with the
hypothesis `x = 0` is provable if the page derives it (`provable_of_derives`).

For every specification:

* `agreement`: take a table that MM0 admits, and a page that has its sorts and terms as sorts and operations, and its
  definitions, its axioms and its dummy variables as further inferences. The page derives the sequent of a theorem
  exactly when the theorem is provable.
* `table_agreement`: every table that has a sort and satisfies the conditions below has such a page.
* `execution_agreement`: the program that the general translation gives for the page answers the same sequents.

For the file:

* `Peano.language_eq`: the theory that Lean reads from the file, written out.
* `Peano.peano_agreement`: this theory derives the sequent of a theorem exactly when the theorem is provable from the
  axioms of `peano.mm0`. `Peano.peano_execution_agreement` says the same of the translated theory.
* `Peano.true_of_provable`: under the same conditions, what is provable from these axioms is true of the natural numbers.
  So MM0 does not prove every formula from the axioms of `peano.mm0`: it does not prove `0 = suc 0`
  (`Peano.zero_not_one`).

## What provable means

`Provable` has the steps of the kernel: hypotheses, axioms and theorems under admissible substitutions, and conversion.
It has the dummy variables that MM0 allows, and one step that MM0 does not have, the renaming of bound variables. The
page cannot tell `A. x x = 0` from `A. y y = 0`. MM0 can, and there a specification has to prove from its axioms that
one implies the other. If its axioms do not suffice for this, MM0 proves less than the page derives. The table in
`SmallTable` is an example (`SmallTable.provable_with_renaming`, `SmallTable.not_derived`).

## Conditions

The agreement has four conditions that MM0 does not impose. For three of them there is an example that shows that the
agreement is false without it.

* The regular variables of the theorem depend on no bound variable. This is used for what the page derives. A variable
  with an argument may be applied to any term on the page, and in MM0 it always stands with the same bound variable.
  The example is `SmallTable.ground_needed`.
* The hypotheses mention no bound variable outside a binder. This is used for what MM0 proves. A hypothesis of MM0
  holds for all values of its variables, and one of a sequent for the values that the conclusion has. The example is
  `Peano.closed_needed`.
* The bound arguments of terms do not have a free sort (`Admitted`). MM0 has no dummy variables of such a sort, and a
  closed term of the page may bind one. The example is `FreeSort.binders_needed`.
* No term declares that its result depends on a bound argument (`Admitted`). The page has no form for this.

The page speaks about proofs from the declarations of a table. That MM0 admits the declarations is a condition here and
not a judgment of the page. The definitions of `peano.mm0` that its axioms do not use are left out in the file, and so
they are in the table.

## The file that checks proofs

`MM0Proofs.module` defines the proofs in the binary files of MM0, and `Certification/Systems/MM0Proofs.lean` shows that
a stream of proof commands that is accepted proves its statement by the steps of the kernel. `derives_of_stream` is the
link: the page derives every theorem whose stream is accepted. For the converse it is missing that every provable
statement has a stream that is accepted. This is not proved.

## Examples

* `Peano.unfolded_provable`: a definition is unfolded below a quantifier, from `A. x suc x != 0` to
  `A. x ~ suc x = 0`. The page derives this, and so MM0 proves it.
* `Peano.not_generalized` and `Peano.page_not_generalized`: MM0 does not prove `x = 0 -> A. x x = 0`, and the page does
  not derive it. It is `p -> A. x p` (`ax_5`), where the declaration says that `p` does not depend on `x`.
* `SmallTable.provable_with_dummy` and `SmallTable.nothing_without_dummies`: a theorem of a table with three axioms that
  is provable with a dummy variable, and not without one.
-/

#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.execution_agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.table_agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.derives_of_stream
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.language_eq
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.peano_agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.peano_execution_agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.true_of_provable
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.zero_not_one
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.unfolded_provable
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.not_generalized
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.page_not_generalized
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable.provable_with_dummy
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable.nothing_without_dummies
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable.provable_with_renaming
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable.not_derived
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable.ground_needed
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.closed_needed
#print axioms Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.FreeSort.binders_needed
