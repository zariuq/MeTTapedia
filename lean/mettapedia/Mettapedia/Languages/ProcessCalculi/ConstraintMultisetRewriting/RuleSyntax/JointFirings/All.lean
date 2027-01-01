module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Bags
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Singletons
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Members
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OneAfterAnother
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Knowledge
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Every
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.EveryControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Maximal
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.MaximalOneExtension
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.GuardDependencies
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Clashes
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Exec
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Independent
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SnapshotMaximal
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.GroupedCursors
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OccurrenceScan
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.BinderChoices
public import Mettapedia.Machines.Cursor.JointForced
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SynchronousUpdate
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OneActiveRow
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Runs
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.AllAtOnce
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Unique
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Collect
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.EmptyBag
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Tensor
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.AllocatedOpenings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.AdmissionProfiles
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.AtomicPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OccurrenceRenaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Election

/-!
# What one step commits: a bag of matches

The step of `RuleSyntax.Core` fires one rule, with one opening and one selection: one match. This folder
defines, over the same rules, states and firings, a step whose firing is a finite bag of matches at one
state, and compares the ways of choosing the bag.

## The general step and its readings

* `Bags`: members, bags, the joint selection and information, joint freshness, and three readings of
  joint admission: guards at the joint information (`Bag.Admits`), guards at each member's own
  information (`Bag.AdmitsOwn`), every member enabled on its own (`Bag.AdmitsSnapshot`). `bagStep` is an
  `Interface.Step.Standard` whose firings are bags with a member.
* `Clashes`: matches that want one row: refuse, take once at the entry state (`Bag.AdmitsAtEntry`), or a
  compatible part (`Bag.AdmitsPart`), separated at one state (`Shop.three_readings`).
* `Exec`: the reading of a store that is a set (`Bag.AdmitsAsSet`, `Bag.AdmitsEveryAsSet`).

## The candidates

* **One match**: `Singletons` (`succ_iff_single`: the step of the program is the bag step restricted to
  bags of one member).
* **Any compatible bag**: `bagStep`; `Tensor` (`admits_iff_tensor`: on ground rules a bag is one match of
  the tensor of its rules).
* **Every match**: `Every` (`Bag.AdmitsEvery`, `AdmitsEvery.keys_perm`, `every_same_label`),
  `EveryControls` (`every_not_box_one`, `every_not_dia_one`), `AllAtOnce` (`spendAll_made_rows`),
  `Collect` (what completeness asks, and what a collect query can say).
* **A maximal bag**: `Maximal` (`Bag.admitsMaximal_iff`, `MaximalControls.lone_not_maximal`).
  `MaximalOneExtension` relates hereditary admission to member-local guards and gives the one-key test.
* At fixed entry states, `local_guards` in `SnapshotGuards`
  projects information onto predicate, count and collection checks. In `SnapshotResources`
  and `SnapshotSteps`, an exclusive take conflicts with another take or explicit read.
  `Cut.Complete.any_bag` and `Cut.Complete.conflict_free` in `SnapshotMaximal` compare the
  graph with arbitrary openings for a complete match identity. `Plan.component_product`
  and `Plan.force` in `Machines.Cursor.JointChoices` separate the independent choices.
* At open entries, `Separation.local_iff` treats checks before and after the tells.
  `Table.product` compares the separate groups with every opening at the same cut.
  `Centers.connected` justifies connecting users of a row through one taker.
  `OccurrenceScan.partition_iff` computes these links from any ordering by occurrence
  with takers first. The scan emits at most one link per remaining entry.
  `no_inversion` suffices to skip sorting. `whole_iff` characterizes when the
  entire input is the sole maximal choice, so no search is needed.
  `Table.grouped` composes their enumeration with bounded, resumable cursors.
  `Binder.choices` and `Binder.cannot_filter` distinguish two counts in the presence
  of a contextual unknown under an abstraction.
* **Unique**: `Unique` (`Bag.AdmitsUnique`; `Neighbour`: a private neighbour switches `every`, `unique` and
  maximal bags off and leaves the one-match firing admitted).
* **The bag without members**: `EmptyBag`.

## When a bag is a run of single firings, and when it is not

* `Members`, `OneAfterAnother` (`peel`, `run_of_admitsOwn`, `admitsOwn_of_fixed`), `Independent`
  (`admitsOwn_iff_members`, `any_order`, `SharedUnknown`), `Runs` (`ownCorrespondence`,
  `jointCorrespondence`, `absence_breaks_forward`, `knowledge_breaks_forward`).
* `Knowledge` (`stopped_and_fires`: with guards at the joint information, a bag is admitted that no
  member can begin), `SynchronousUpdate` (`Synchronous.no_run_reaches`: absence judged at the entry state;
  `Between`: a neighbour sees the state between two members).
* `GuardDependencies` characterizes admissible populations in a tell-free dependency graph.
  Rotations give unbounded minimal firing sizes and defeat every fixed maximality lookahead.
* `OneActiveRow`: on the machine of the partial recursive functions, whose states have one row, the bag
  step is the step of the program (`Partrec.bag_halts_iff`).

## Comm, exec, match

* `Exec`: MM2's exec is one step of `every` over its kernel and its solution rules
  (`ExecStep.exec_is_every`); a bag that skips a solution is not a step (`ExecControls.skipping_not_every`);
  `MatchAll`: every match of a rule that only reads is one step, its answers made rows of the one world.
-/

@[expose] public section
