module

public import Mettapedia.Machines.VariableCells.Branches
public import Mettapedia.Machines.VariableCells.Reached
public import Mettapedia.Machines.VariableCells.OwnEnvironments
public import Mettapedia.Machines.VariableCells.SharedStore
public import Mettapedia.Machines.VariableCells.OneBranch
public import Mettapedia.Machines.VariableCells.NumberedCells
public import Mettapedia.Machines.VariableCells.BindingVersionStore
public import Mettapedia.Machines.VariableCells.Constructs
public import Mettapedia.Machines.VariableCells.Costs
public import Mettapedia.Machines.VariableCells.CycleCheck
public import Mettapedia.Machines.VariableCells.WrittenOut
public import Mettapedia.Machines.VariableCells.WrittenOutCosts
public import Mettapedia.Machines.VariableCells.WrittenOutNumbers
public import Mettapedia.Machines.VariableCells.SmallTerms
public import Mettapedia.Machines.VariableCells.Controls
public import Mettapedia.Machines.VariableCells.WrittenOutControls

/-!
# When a variable can be a cell

A search that takes one alternative after the other needs one cell for each variable: a binding is one
write, and going back undoes the writes. Other searches have several branches side by side, and terms that
outlive the branch that made them. This folder says when a variable can be a cell, and what has to
happen when somebody else gets to see it.

* `Branches`: branches, operations and runs; what they mean, with an environment for every branch and
  every alternative; and the machine, with cells, a log, and versions for what goes out.
* `Reached`: what a term reaches, and the walk that finds it (`mem_reached`).
* `OwnEnvironments`: **both give the same answers**, for every sequence of operations of all branches
  (`every_branch_reads_its_own`, `every_alternative_finds_its_own`). Whoever goes back finds everything as it
  was (`back_finds_what_was_left`). To hand out a term and to hand out a copy read the same for everybody
  (`escape_reads_as_copy`, `replace_operations`).
* `SharedStore`: **nothing that others can read mentions a cell** (`shared_mentions_no_cell`), and whoever
  gets a term finds everything that it reaches in the version that comes with it
  (`reader_finds_everything`). The walk may stop at what has moved (`walk_stops_at_moved`).
* `OneBranch`: **one writer, one log.** A branch that hands out nothing but copies keeps all its variables in
  cells (`cells_give_the_environment`), and a machine that always copies does without the shared store
  (`always_copying`). Which records the log needs (`record_needed`), and that this is a comparison of two
  numbers (`older_iff`).
* `NumberedCells`: for variables numbered by age such a branch is the machine of `CellHeapTrail`.
* `Constructs`: **which goals never move a variable**, as a test on the text of the program
  (`all_in_cells`, `Program.quiet_all_in_cells`), and what happens to a term in each kind of construct. What a
  branch does when a term comes back, and which variables are then its own (`taken_back`,
  `three_ways_back`).
* `Costs`: the least that any store has to do, what cells cost, two alternatives in turn on one set of cells,
  on two and on versions, and copying against moving.
* `CycleCheck`: when a binding needs no check for cycles, and a test by numbers that are kept with cells and
  terms (`Levelled.no_check`, `no_cycle_in_any_run`, `no_cycle_in_the_cells`). A term that comes back closes no
  cycle (`take_back_acyclic`).
* `BindingVersionStore`: the versions of MeTTa bindings serve as the shared store.
* `Controls`: runs that show what is right and what goes wrong if something is left out. `SmallTerms`: the
  terms of the examples.

**A second way: nothing moves.** In the files above a variable that goes out moves into the shared store, and the
branch then reads it there. The branch may also keep all its cells, and write out what has changed when somebody gets
to look who lives on beside it.

* `WrittenOut`: **every branch reads what it would read with an environment of its own**
  (`everybody_reads_his_own`, `everybody_reads_his_own_from`), also if it goes back behind a look
  (`back_behind_a_look`). The law is that a version can stay the base of a branch as long as everything that may differ
  from it is known to have changed. An alternative keeps two numbers and no version.
* `WrittenOutCosts`: however often somebody looks, at most two entries for each variable and each binding
  (`at_most_twice`), and what alternatives cost that go on by themselves (`writes_in_a_run`). The version of a look has
  exactly the variables that are there (`size_after_a_look`).
* `WrittenOutNumbers`: the numbers for the check for cycles stand in the version, too. To bring one down is a change
  that has to be noted. Then whoever looks closes no cycle (`whoever_looks_closes_no_cycle`).
* `WrittenOutControls`: who has to look, with two readers for each case, and what goes wrong without each rule.
-/
