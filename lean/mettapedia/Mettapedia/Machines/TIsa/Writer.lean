module

public import Mettapedia.Machines.TIsa.Places.BitChoice
public import Mettapedia.Machines.TIsa.Places.RankedBank
public import Mettapedia.Machines.TIsa.Places.Fetch
public import Mettapedia.Machines.TIsa.RegionWords.FourExits
public import Mettapedia.Machines.TIsa.Funding.StepBudget
public import Mettapedia.Machines.TIsa.Hoisting.Sweep
public import Mettapedia.Machines.TIsa.Questions.SumControls

/-!
# From a scoped program to its observer on a physical machine

A use of a value can require its bits, a predicate on it, or a
different address at which to read it. Each occurrence of a statement
must supply the reads of its actual successors. Two occurrences need
not have the same assignments. At a join, every incoming edge must
establish one interpretation of the surviving values.

## The path through the proofs

* `RegionWords.Pressure.admits_iff` characterizes successful placement
  by assignment targets and temporary demand after substitution.
  It supplies a machine entry for every legal source store.
* `Places.Emits.compositional` threads a target through both exits of
  a paid body. `Places.compiled_iff` follows a scoped command through
  the resulting placement. `Places.Homes.build` supplies an assembly
  for every word tree, with a local implementation for each extension.
* `Places.Emits.replace` permits better choices for the given observer.
  `Places.Settlement.join` gives schedules of protected copies.
  `Places.Bases.coexist` connects the ranking of frame registers to
  the live operands already in the physical bank.
* `Places.Emits.terminal` connects a physical action to the unique
  terminal multiset of the associated Transform graph. It covers
  visible registers, memory, capabilities, debit and returned result.
* `Hoisting.selected` moves checks to loop entry under an invariant.
  `Hoisting.Sweep.runs` supplies the invariant for a typed scan with
  two possible debits and a guard that can stop the loop early.
* `Questions.placements` compares two images making private requests.
  `Questions.Sum.both` instantiates an integer sum with a checked word
  operation and an unbounded implementation. `Questions.published`
  gives the limit on restarting once an effect has been delivered.
* `Funding.StepBudget.possible` characterizes transporting a fresh,
  per-step allowance to an existing receipt with explicit payments.

The physical machine abstracts from instruction encoding and linking.
A specific target still has to implement the selected primitive
operations, including their clobbers and failure behavior. A receipt,
a bound on loads and a bound on fetch lines have different units.

The separation of value and control destinations follows
[Dybvig, Hieb and Butler](https://bernsteinbear.com/assets/img/ddcg.pdf).
For the complementary approach of checking assignments using equations
at program points see
[Rideau and Leroy](https://xavierleroy.org/publi/validation-regalloc.pdf).
-/
