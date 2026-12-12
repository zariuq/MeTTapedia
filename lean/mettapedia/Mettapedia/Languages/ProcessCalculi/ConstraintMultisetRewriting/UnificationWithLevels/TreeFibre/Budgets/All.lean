module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Budgets.Laws
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Budgets.Unifier
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Budgets.UnifierControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Budgets.OnTheStep

import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Budgets.Laws
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Budgets.Unifier
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Budgets.UnifierControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Budgets.OnTheStep
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Budgets as outcomes

* `Laws`: the budgeted decision procedure (`Procedure`: yes, no, exhausted, with laws 1 to 3 as fields; law 4 on a
  class, `AnsweredOn`); budget-indexed deciders and their first answer up to the budget (`Decider.procedure`); the
  search with no budget on the answered instances (`Decider.search`); the conversion check as an instance
  (`conversion`), and law 4 false without its hypothesis (`omega_undecided`).
* `Unifier`: the unifier's three remaining budgets as instances: the budget inside one round (`rounds`), the depth
  of phases (`phasesDepth`), the reader's depth (`readerDepth`).
* `UnifierControls`: their controls in the tree's tower, and where a canonical order of declarations does not remove
  the depth of phases.
* `OnTheStep`: exhaustion on the step: an observation beside the semantic step, never a refusal; the step's
  admission as an instance (`admission`).
-/

end
