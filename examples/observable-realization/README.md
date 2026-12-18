# What can an observer learn?

[Sharing knowledge without losing the source](perspectives/README.md) follows
one set of observations through rival interpretations, evidence withdrawal,
a joint decision and revision of a running program. It includes a
higher-order Transform race and a measured example of when counting
overlapping sources benefits from a smaller representation.

The [metatheory paper](../../papers/metatheory.tex), Section 8, asks
when a question has an implementation. The model distinguishes what
can be answered once, what can be answered without losing a future
option, and what requires a fresh starting state. These programs let
you change one of those conditions and see the difference.

For a first experiment without a MeTTa installation, use Python 3.10+
from this directory. The checks use only the standard library:

```sh
python3 -B check.py
python3 -B ledger.py
```

The [authority experiment](#what-survives-a-change-of-authority)
shows two programs that agree on all four verdicts but do different
work. The [ledger](#which-imports-will-be-allowed-later) lets you
test whether that difference can be recovered after an edit.
The [board](#what-if-two-people-can-ask-different-questions) shows
what changes when you pick the question after compression.

Start with [the first signal](first-signal.metta). A reusable archive
contains `0 0 1 1`. Its first signal points to position 2 on a specimen.
Reading one position destroys the rest. The scanner accepts a callback
which asks for that bit **twice**.

| Experiment | Observation | State of the specimen |
|---|---|---|
| Budget 2 | `pending` | Still full |
| Budget 4, shared | `(Confirmed 2 1 1)` | One recorded use at position 2 |
| Fresh specimen, unshared | `(Mismatch 2 1 0)` | The second read sees the cleared value |

This four-position instance uses ordinary tMeTTa binding, delay, force
and a Transform edit. In the mathematical model both tapes are infinite.
Each individual finite test has a sufficient listening horizon. No
total finite selector can pick the right address for the entire language.
The demonstration uses specimen indices; the formal interleaved interface
assigns specimen position `i` to logical address `2*i+1`.

Two other programs vary what a question can do:

- [Intervention](intervention.metta) searches for a sequence distinguishing
  two instruments. B may flip A. The first separator is A, B, A.
  Remove the middle probe and no information remains; duplicate it
  and the effect cancels. Edit the probe equations to try other worlds.
- [Feedback](feedback.metta) supplies a question as lambda syntax. Two
  agents may be known to disagree even when neither bit is known. A
  self-negating proposal is inconsistent, not undetermined. Editing a
  definition changes a fresh answer but not one read from a retained view.
  In the final calls, edit the truth table in input order 00, 01, 10, 11.
  The first-signal reader sees `(x, x*y)` instead of `(x, y)`, so it
  can publish the relation everywhere exactly when the first two
  entries agree. A report of 01 is impossible through that reader.

Run the tMeTTa examples with the command under **Live definitions**.

## Run the Lean functions

[Observers.lean](Observers.lean) uses the same clients, solvers and
decision procedures as the theorems. From the repository root:

```sh
cd lean/mettapedia
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverSpaces
lake env lean ../../examples/observable-realization/Observers.lean
```

In the first comparison, checking fixed worlds yields agreement.
The next two lines are the shortest complete scripts accepted in one
direction but not the other. On an instrument that toggles on a read,
the programs return 0 and 1. In the first-signal example, a zero
response code means pending. The successful code 6 is address 5 plus
bit 1: the scanner sees two reads while the specimen pays for one.
Changing the price from number of reports to an explicit price table
changes the parity plan from `[0]` to `[1, 2]`. The later examples
compare iteration with solving, and equal results with different
occurrence keys.

The line `(true, false, true)` asks when two observers can make
their **disagreement** public. One has a private bit; the other
flips it if a test succeeds. Neither bit is fixed. With full access
the test can just read specimen position 0. With first-signal access
that test fails: a silent archive masks the specimen. Change the
test to “archive starts with 1 **and** specimen starts with 1” and
the solver finds a publisher. The next line runs that synthesized
program on two inputs: 0 without touching the specimen, then 1 with
one recorded read. This answers a different question from disclosing
either observer's bit.

The static counterexample search records a partial assignment on a
path. It visits only four nodes of the repeated-question check at
address one million. This counts dialogue nodes, excluding the cost of
tree construction, allocation and lookups. The exhaustive witness and
menu searches are finite reference algorithms, not runtime defaults.

## Must both reports describe the same world?

[SharedWorlds.lean](SharedWorlds.lean) asks two questions of the same
binary stream. From the repository root:

```sh
cd lean/mettapedia
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.SharedWorldObservers
lake env lean ../../examples/observable-realization/SharedWorlds.lean
```

Read integers least-significant bit first and pad with zeros. Counting
from zero or one covers all eight three-bit prefixes in eight examples.
But only zero is silent forever. Two reports ask whether the first signal
is even or absent, and whether it is odd or absent. **Both** replies are
true only for zero. Numbers 0 and 8 look identical for three reads;
the code can still tell them apart because it supplies a checked bound
on where a set bit can occur.

The second experiment reads a bit; only a yes requires a second bit.
Could a yes be followed by a no? At one repeated address the answer
is no. At two different addresses the sparse solver returns a single
stream witnessing both replies. The displayed count measures tree
nodes visited, not construction or machine instructions. The last
two checks reify small questions as typed observer terms and invoke
their compiled dialogues.

## Can a MeTTa program change its mind during proof search?

Start with [focus-superposition.metta](focus-superposition.metta).
Four context patterns say where a rewrite can occur. One match joins a
unit equation, an orientation, a goal and a context. It returns the
substitution, path and child as ordinary MeTTa data. No separate program
walks the tree for these patterns. The patterns cover just the declared
positions, not arbitrary terms.

On the Opt executable tested at checkout `b73b66491`, the same query
gave the same **five candidates** in PeTTa, HE, HE-DTT and tMeTTa. In
that run tMeTTa returned the backward candidate first. This candidate
fails the chosen ordering. Do not stop at the first *proposal* if the
caller asked for the first *checked* step. The two identical subterms
of the twins goal yield two children, each changing a different position.

Run the four-way comparison and [PeTTa replay](focus-replay.metta) from
this directory with the Opt executable beside its examples:

```sh
python3 -B check_superposition.py --current "$CETTA"
```

This checks all five rows as a bag and checks the four acceptances
and one rejection. It loads the individual checker examples directly;
the Prime draft adapter is **not** required. Agreement on discovery
does not amount to agreement on replay. The PeTTa client checks a
fixed source equation and ordering. The old replay tests do not run
unchanged across all four dialects.

### Passing the remaining work to a different selector

[superposition.metta](superposition.metta) asks the selector for one
target and the remaining work. It discovers a rewrite using a unit
equation, checks the substitution, position, direction and child with
the existing CeTTa example checker, and checks whether a second unit
resolves the child to the empty clause.

For example, given `f(X) = g(X)`, `¬q(f(a))` and `q(g(a))`, the search
finds `X := a` and position `1`. Its first child is `¬q(g(a))`. It also
finds an independent use at position `1.1.1` with `X := b`.

From this directory, pass a CeTTa executable with the **Prime draft
adapter** and its `examples/atp/prime` files:

```sh
python3 -B check_superposition.py "$CETTA"
```

The Python driver checks the output, including MeTTa assertion results.
It performs no search. A build listing the dialect may still omit that
adapter. The example ran on the CeTTa checkout at `a9b3a8118`. The
checkers are MeTTa examples, not kernel primitives. A different dialect
can leave assertions unevaluated. Do not equate any of these runs with
the Lean semantics below.

* Keep selecting by weight: the second job has no proof in this search,
  with one job still waiting.
* Hand the **same residual queue** to an age selector: it finds the
  deeper proof instead. These are alternative uses of a data value,
  not a cloned execution handle.
* Recheck the two proofs after changing the Space. Unrelated news leaves
  both intact. Removing a named parent and replacing it by a different
  fact produce `MissingParent` and `Rejected` for one proof; the other
  still checks.

The program expects inert first-order data, unique names within each
role and ground targets. It covers one equation step followed by one
resolution step. An empty result here is not a satisfiability certificate.

There are two important limits on treating a shorter checker as the
same rule. A context must have **one** hole: changing both occurrences
in `Q(f(a), f(a))` cannot be one such step. And general KBO must check
all occurrences of every variable in the **whole** right side. The
draft helper can report `f(x,b) > g(x,x)` when the counts are 1 and 2.
Replacing x by `f(b,b)` changes the weights from 3:3 to 5:7. The code
here replays concrete ground instances; it is not evidence that the old
helper orders open terms correctly. See `UnitExample.two_positions`,
`one_hole_only` and `multiplicity` for Lean controls.

### Which order can a compiler change?

[GivenClause.lean](GivenClause.lean) runs the checked first-order
reference. From the Mettapedia root:

```sh
cd lean/mettapedia
lake build +Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionBranchExamples \
    +Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.SuperpositionChoices
lake env lean ../../examples/observable-realization/GivenClause.lean
```

The two 2:3 schedules disagree about whether there is a refutation at
turn two, but both reach one at turn three. Under the proved service
conditions they agree about **eventual** refutation on every input for
this ordering. A controller can even choose between the schedules
after inspecting each board: both protect the fourth turn in each
five-turn cycle. The turn number must keep advancing. In general two
fair schedules, mixed by an arbitrary caller, can starve a job.
See the [paper](../../papers/metatheory.tex), §6.1.

The last line is a separate **higher-order** example, not a clause
count. For `F(a) = a` in the source syntax, ask for `F(b)`.
Projection first gives `["b"]` at budget one; constant first gives
`["a"]`. With two turns the bags agree. `SuperpositionChoices` proves
this pair complete for that equation and the one-answer prefixes
incomplete. It uses the actual contextual assignment action.

To compare with separate programs, run from this example directory:

```sh
python3 -B prover_clocks.py "$VAMPIRE" "$EPROVER"
vampire --avatar off --function_definition_elimination none --forward_demodulation off --backward_demodulation off --age_weight_ratio 2:3 --proof tptp UnitSuperposition.p
eprover --tptp3-format --proof-object -H'(3*Clauseweight(ConstPrio,1,1,1),2*FIFOWeight(ConstPrio))' UnitSuperposition.p
```

The clock probe tests six quota pairs on a separate **equality-free**
fixture. After eight seeds and their rule, eight old heavy jobs compete
with eight new light ones. Both lanes have enough work for an
eight-choice comparison. Starting at turn ten, with 2:3, Vampire
5.0.1 (`72927f3a4`) yielded `WWAWAWWA`, E 3.3.3 (`37fde70d`)
`AWWWAAWW` (A: old, W: light). The script checks this setup before
classifying selections. These are black-box probes, not proofs of
queue identity. Do not mix the number of selections with the number
of activations in runs where selected clauses may be discarded.

[UnitSuperposition.p](UnitSuperposition.p) then isolates the light
contradiction. Both builds reported `Unsatisfiable`. In these runs
Vampire used superposition; E used rewriting. With its usual definition
elimination Vampire can solve this one during preprocessing instead.

In Lean, `UnitExample.rewrite_and_close` checks the substitution, parent
order and intermediate clause under the explicit predicate encoding
`Q(t) ≡ R(t,top) = top`. `UnitExample.searched` checks that the
scheduled loop reaches a refutation at turn five. This is a separate
computation on the corresponding clauses, not a TPTP parser or a
verification of either external search trace.

## Can two successful theorem provers give different answers?

Start in this directory with [Witness.p](Witness.p). It states
`valid(f(f(f(a))))`, derives `valid(b)` via `entry(b)`, and explicitly
distinguishes the two terms. The question asks for an `X` with `valid(X)`.

```sh
vampire --question_answering plain --age_weight_ratio 10:1 Witness.p
vampire --question_answering plain --age_weight_ratio 1:10 Witness.p
eprover --tptp3-format --answers=2 Witness.p
```

On Vampire 5.0.1 (72927f3a4), the first proof used the direct fact and
returned `f(f(f(a)))`; the second returned `b`. Both statuses are
`Theorem`. The two settings vary only how often the activation queue
uses age versus weight. E 3.3.3 returned two separate answer tuples. The
first witness can depend on the prover build: inspect the proof, not
just the status.

Now keep the inequality and the same question but assume only that
**one or both** terms work, as in [Disjunction.p](Disjunction.p).

```sh
vampire --question_answering plain --age_weight_ratio 10:1 Disjunction.p
eprover --tptp3-format --answers=1 Disjunction.p
```

Both provers put two alternatives **inside one answer**. In the tested
builds the first alternative differs. Neither is separately entailed:
one model makes only `b` valid; another accepts only `f(f(f(a)))`. A
caller can prove something by cases or ask for distinguishing evidence.
It may not treat either term as already verified. See
[Reger, §3.3](https://easychair.org/publications/paper/5L6q/open#page=7).

A stronger test is [Mixed.p](Mixed.p). Leave the input unchanged: it
asserts `valid(f(f(f(a))))` and also `valid(b) | valid(a)`. The three
terms are pairwise distinct. Hold AVATAR off in **both** Vampire runs:

```sh
vampire --question_answering plain --avatar off --age_weight_ratio 10:1 Mixed.p
vampire --question_answering plain --avatar off --age_weight_ratio 1:10 Mixed.p
vampire --question_answering plain --avatar off --age_weight_ratio 1:10 --question_answering_ground_only on Mixed.p
eprover --tptp3-format --answers=2 Mixed.p
```

On the tested builds the first setting gave the usable term `f(f(f(a)))`.
The second gave only the disjunction of `b` and `a`. Both runs reported
`Theorem`. E gave the disjunction first, then the individual witness.
Restricting Vampire to ground answers still allowed the disjunction:
[the check in the tested revision](https://github.com/vprover/vampire/blob/72927f3a4b340699d260afe7ede8a30d38abd7fd/Shell/AnswerLiteralManager.cpp#L42-L46)
tests each literal for variables, not the number of literals.
A caller requesting an individual certificate
must not stop on the first proof of existence alone. A caller mapping
both cases to one result may already have enough information.

[Witnesses.lean](Witnesses.lean) checks what can be concluded from
**every** model of each set of axioms. From the repository root:

```sh
cd lean/mettapedia
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.WitnessChoice
lake env lean ../../examples/observable-realization/Witnesses.lean
```

A model-specific test for validity of the direct witness is sufficient in
the second problem. A proof-search timeout is not such a test. The logic
is checked for the displayed signature; neither prover nor its parser
is part of that proof.

The last experiment watches the parity of the first signal. **0** means
“no first signal at an odd position has been seen by this deadline.”
It does not mean “there will be none.” The second trace changes to 1
at the sixth read because positions are numbered from zero. The program
for each finite deadline is a typed observer term.

Why expose a running flag? If somebody later establishes that a signal
occurred before a given deadline, the flag at that deadline now tells us
its parity. One fixed message computed by finitely many reads cannot
answer that question for all possible deadlines. The example uses a
stream of flag observations, not an infinitely informed bit.

## How much information makes a witness selectable?

Run [witness_messages.py](witness_messages.py) from this directory. A row is
`[public view, list of acceptable replies]`. The publisher knows the
actual row. The receiver knows the view, gets an extra message, and may
learn more facts before it has to choose. The aim is to select a justified
reply whenever **some** member of an offered list is guaranteed to work.

```sh
python3 -B witness_messages.py --offer '[1,2]' --check
python3 -B witness_messages.py --worlds '[[0,[0]],[1,[0,1]],[2,[0,2]]]'
```

The default three worlds have the same public view and accept `{0}`,
`{0,1}` and `{0,2}`. At first every justified menu contains 0. Now learn
that **some nonzero reply works**. The first world is excluded. Offering
`{1,2}` is newly justified, but neither answer is certain. The script
sends `0,0,1` respectively. This splits the two troublesome worlds. Upon
receiving the announcement and message 0, return 1; with message 1,
return 2. Without the announcement, 1 would be wrong in world 0. In
the second invocation the public view already separates them, so no
extra bits are needed.

The script uses bipartite matching to partition distinct reply sets
into chains of inclusions. After any further restriction, take the
smallest remaining set on your chain: each of its replies also works
in every larger set. The printed incompatible worlds certify a lower
bound: each pair has an answer accepted only on one side and another
accepted only on the other. The bound counts fixed-width bits sent,
not time, storage, or the work of testing replies. The independent
check enumerates all menus, later subsets and candidate message
assignments for three worlds and three replies under all five public
partitions. It compares minimum message counts, not arbitrary tie breaks.

## Which fixed point will we get?

[Strategies.lean](Strategies.lean) gives each participant the same
instruction: copy the other answer. Only the publication times and the
versions read vary. From the repository root:

```sh
cd lean/mettapedia
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverUpdates
lake env lean ../../examples/observable-realization/Strategies.lean
```

| Policy | First three states | What happened? |
| --- | --- | --- |
| Left first, then alternate | 01 → 11 → 11 | Both settled on 1. |
| Right first, then alternate | 01 → 00 → 00 | Both settled on 0. |
| Both use the current pair | 01 → 10 → 01 | Oscillation continues. |
| Both keep using the first pair | 01 → 10 → 10 | Stable display, but neither copying equation holds. |

The two successful executions have different winners. There is still a
question the program can answer without choosing a winner: **must the two
bits agree in a solution?** One equation suffices. No number of equations
will determine the first bit here. The next experiment uses a ring of
three: starting from `010`, two parallel rounds can select either `111` or
`000`. The checked lower bound rules out obtaining both solutions in one
round even if the local Boolean rules are replaced, as long as each
participant may consult only the next one.

The running tally uses a different reply type at each position. Cell
`i` can report any count from zero to `i+1`. Repeated fresh updates and a
single left-to-right pass on `101010` give `1 1 2 2 3 3`. Reusing only the
initial zero counts gives `1 0 1 0 1 0`, all well-typed and mostly wrong.
The two proofs at the end establish the fresh and one-pass results for
arbitrary input streams and starting guesses.

The proofs concern pointwise settling of typed read-only questions, not
termination of an arbitrary MeTTa search. Neither the order of the printed
rows nor the choice of a particular updater is a language default.

## Does a search strategy change the answer?

[Choices.lean](Choices.lean) runs three different calculations with the
existing Lean semantics. From the repository root:

```sh
cd lean/mettapedia
lake build +Mettapedia.Languages.MeTTa.AuthoredSearchFairness +Mettapedia.TypeTheory.ContextualMultiplicity +Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Programs.Settlement
lake env lean ../../examples/observable-realization/Choices.lean
```

* An authored three-clause query returns no proof by step 32, one by 64
  and two by 96. Both conclusions are `a`; the corresponding evidence
  trees differ. The final field stays false: search is still open.
* Two producers return the same bag of bits and leave the same bag of
  local states. The callback prints one copy if the bit and state differ
  and two copies if they agree. It gets **four versus two**. It doesn't
  have to print either bit to expose the difference.
* Two workers can each take a single job. Exploring both alternatives
  in isolation gives both receipts. On the shared store the first worker
  wins. Reversing the schedule reverses the winner.

Finally check the statements about settlement. Adding an option to pass
the job forever changes whether completion is guaranteed even though the
set of completed action sequences stays exactly the same. No finite
timeout can stand in for the proof.

## Can a finite experiment recover a program?

Give an iterator a transition table, a starting state and no access to the
outside world. Observe the final state. How many times was the table applied?
Try changing the size of the permitted instruments:

```sh
python3 -B iteration.py 3 15 --states 4
python3 -B iteration.py 3 15 --states 5
python3 -B iteration.py 12 omega --states 5 --verify
```

With four states no table can separate 3 from 15. With five, a counter
that stops at 4 reports 3 versus 4. The last experiment needs a clock
instead: it reports 2 versus 0. Here `omega` is the response that saturates
every finite counter and returns phase zero on every clock. It is not a
timeout. Each finite panel can be answered by an ordinary iteration count,
but no **one** count gives those answers on every panel.

A run eventually cycles. For a state budget d the exact key consists of a
counter capped at d−1 (zero for d=0) and residues modulo 1 through d.
There are max(0,d−1) + lcm(1,…,d) keys. The script constructs a smallest
separating instrument or reports that this budget is insufficient. This
minimizes **states**, not execution time. Shortening an iteration here
preserves the final state, not effects, elapsed work or intermediate states.
The optional check enumerates all 16,739 tables with a chosen initial
state through five states, simulating lengths 0–128 and a factorial power.

Run the checked examples [Iteration.lean](Iteration.lean) from the Lean project:

```sh
lake build +Mettapedia.Computability.FiniteIterationExperiments +Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.MaterialIteration
lake env lean ../../examples/observable-realization/Iteration.lean
```

## Four red pairs: which program ran?

```sh
python3 -B identify.py red red --policy renew --verify
python3 -B identify.py red red red red --policy share
python3 -B identify.py red blue --policy renew --limit 25
```

The first two runs exhibit exactly the same four pairs. No pair is
missing. An observer who knows which policy was used can invert either
operation. If both the policy and the producer are unknown, the only
collisions between different sources are n² copies of one value, shared,
versus n copies of that same value, renewed. This uses full, exact
multiplicities, **not** random samples, normalized probabilities or support.

One bit about the source's occurrence count resolves every collision.
For counts above one, replace the count by its integer square root and
toggle the bit, repeating until the count is at most one. A perfect
square of n (>1) therefore always sends the opposite bit from n.
The program recovers the source bag, not the policy on a singleton.

A device computing a sufficient bit from one pass over identical tokens
needs more memory. With source size at most N write m=floor(sqrt(N)).
For m≥2, m+1 states suffice exactly when the clock of that size can be
colored with two colors so each n from 2 to m differs from n² modulo
the clock size. Otherwise a capped counter with m+2 states works.
At N=784 the cycle 7 → 20 → 23 → 7 forces 30 states. With no source
bound no fixed finite device suffices. The bounded monitor may send
a different bit from the square-root algorithm.

`--verify` checks both possible sources against direct enumeration,
compares graph coloring to the odd-cycle criterion through m=128, and
enumerates all reachable unary machines up to relabeling and all final
bits through m=9. This counts reachable states; it does not price the
construction of a device or access to a precomputed length.

### A revision which changes the number of answers

From the Lean project:

```sh
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.LiveArity
lake env lean ../../examples/observable-realization/Identification.lean
```

[Identification.lean](Identification.lean) runs a second experiment:
make one demand, keep its answer, then change the next call to two
nested choices. The display gives (all halted, terminal states, distinct
selection receipts, first replies with a validity bit for each new
pair). At 2×3 there are six answers with the same old first reply.
At 0×3 one terminal marker yields no answer. The first demand is not
called again. A fixed polarized program with a total service returning
only data cannot change its number of branches this way. The positive
case installs a computation at the second call. This is a semantic
experiment, not a feature claim about any runtime.

## Which memory survives the next edit?

```sh
python3 -B memory.py --names 3 --show favor-0 --verify
python3 -B memory.py --names 2 --show count-bit
```

Here the information to maintain is the **side report** used with
the complete pair counts above. Each row says whether a finite search
found a counterexample to recovery and to maintaining a report after
one insertion, a renaming or a named restriction. The `invariant`
column asks whether renaming literally leaves the report unchanged.
The `rename` column only asks whether the new report can be computed
from the old one and the permutation. When an edit fails, `--show`
prints two populations, the edit and the two incompatible updates.

For example, with three possible names, `favor-0` sends three times
the first count minus the total. Both (0,0,1) and (0,1,0) send −1.
After swapping the first two names, the results are −1 and 2.
In contrast, `contrast` keeps counts relative to the last count and
can always be reindexed. `uniform` keeps the name and size until a
mixture occurs. Once mixed, insertions can never restore uniformity.

At finite alphabet sizes of at least two the minimal memories under
all renamings and insertions are size, contrast and uniform. For
infinitely many labels contrast recovers the whole finite bag; only
size and uniform remain minimal. If every named restriction is allowed
then all counts are forced. These are theorems about equality of
reports and the permitted updates, not bytes or times.

The first line exhibits two counts with identical finite-machine key
but opposite producer bits. Use `--depth` to change the instrument
budget or `--phase` to vary the prescribed clock residues. The
calculation uses finite numbers only.

Run [Memory.lean](Memory.lean) in the Lean project:

```sh
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.DemandMemory +Mettapedia.Languages.MeTTa.PrimeComparisons.IterationPerspectives
lake env lean ../../examples/observable-realization/Memory.lean
```

The first two readings differ for beta-conversion but both iterate
once. The next lines test a normal-spine reader before and after
normalizing two plus two. Finally, the recursive countdown exposes
one occurrence per predecessor. With a starting argument of four,
the target generates 4, 4 and 16 results under value, need and name.
For argument zero there is one terminal marker and no valid answer.

## Can you choose how to resume after you have paused?

Run [Review.lean](Review.lean) in the Lean project:

```sh
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPolicyCheck
lake env lean ../../examples/observable-realization/Review.lean
```

A single computation offers two articles. Each branch has already
asked for review once. One was admitted and one refused. Now change
the scope so neither old reply can be admitted. What should the
second result say? Read `1` as admitted, `0` as not admitted.

| Continuation | Pairs before the edit | Pairs if edited | Review receipts |
| --- | --- | --- | ---: |
| Cache the whole result | 11, 00 | 11, 00 | 2 |
| Revisit the chosen article | 11, 00 | 10, 00 | 4 |
| Renew the choice | 11, 10, 01, 00 | 10, 10, 00, 00 | 6 |

The baseline is revisit. Before the edit, caching preserves its pairs.
After the edit, renewal preserves the **set** of pairs but not their
multiplicities. Each branch also returns a native dependent term and
a witness. This test specializes its path to reflexivity: the submitted
motive and its expansion agree by conversion. A finite certificate
replays both reductions. The checker refuses the same template on an
open path. An observer that reads the submitted syntax still separates
the two branches even at reflexivity.

The counts are distinct machine receipts, not lengths of copied
histories. They exclude validation of the policy itself. The experiment
compares alternative pure simulations from a single checkpoint. It
provides no protocol for cloning real services or invoking a production
runtime continuation.

## What survives a change of authority?

In the Lean project:

```sh
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveRestoration
lake env lean ../../examples/observable-realization/Handoff.lean
```

[Handoff.lean](Handoff.lean) stops after choosing **functions**.
Only then does it supply an open identity-elimination program with
two candidate articles. It rechecks each returned term and witness.
Each output line gives the ordered pairs of submission tags, the
pairs of verdicts and the total number of review requests.

| Menu | Pairs of submission tags | Verdict pairs after revocation | Requests |
| --- | --- | --- | ---: |
| Share, Share | 00, 11, 00, 11 | four copies of 00 | 4 |
| Fresh | 00, 01, 10, 11 | four copies of 00 | 6 |
| Share, Fresh | 00, 11, 00, 01, 10, 11 | six copies of 00 | 8 |

A tag distinguishes the submitted motive parameter from its expanded
form. A verdict says whether the article is admitted under the supplied
authority. Revocation does not make the goal false. If the menu has
`s` Share and `r` Fresh rows, the answer count is `2s + 4r` and the
request count is `2s + 6r`. These two counts recover both multiplicities
even when the verdicts all coincide. The example also checks that a
pending selection cannot yet be used as a returned function.

The source of the comparison is an independent program that reads
its mode table and then looks up two labels. The correspondence is
on label pairs. The dependent program supplies the semantics of the
proof packets; it does not assume the source evaluator implements
identity elimination. The mathematical set interpretation is proved
in Lean, not executed by the example.

## Which imports will be allowed later?

```sh
python3 -B ledger.py
```

[ledger.py](ledger.py) starts with three independent contributions:
two requests for Share and one for Fresh. Re-importing the same
identifier leaves the ledger unchanged. The summary groups names by
the imports that can bring them in. The check compares all future
reports on small ledgers with a direct enumeration, and tests whether
a saved summary can be upgraded without seeing the original names.

With only a whole-ledger import, there are five summary states in
permanent revocation and six if restored authority can separate the
verdicts. An import of just the first name distinguishes all eight
subsets. These bounds count states, not storage bytes.

For each group, the two-Share/one-Fresh ambiguity is the exact
obstruction to upgrading **all** records. A particular record can
still be recoverable. The two implementations compute compatible
Fresh counts: four answers admit zero or one, seven are impossible
and eight require one. The Lean example above checks these cases,
and `LiveMotiveRestoration.diagnoses` proves both directions for every
finite inventory. An impossible total is an inconsistency with the
declared model, not a pending computation.

## Can you recover both the input and the program?

In the Lean project:

```sh
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.MenuIdentification +Mettapedia.GSLT.Dynamics.PolicyMixtureDecoding
lake env lean ../../examples/observable-realization/Menu.lean
```

[Menu.lean](Menu.lean) chooses a function, not just a label. A Share
function uses one selected occurrence twice. A Fresh function selects
twice. The function itself comes from a menu that may contain duplicates.
We hide that menu and the input bag. The only hint is the menu's size, 3.

From this directory, try the independent integer decoder:

```sh
python3 -B menu.py --check
python3 -B menu.py --menu-size 3 --rows '[["a","a",8],["a","b",2],["b","a",2],["b","b",3]]'
```

The two different labels in an off-diagonal pair tell us that a
Fresh call must have occurred. Counting the 15 pairs and their row
totals recovers two Share rows, one Fresh row and the input bag
`a,a,b`. Try removing one cell: the decoder checks the *entire*
predicted histogram and rejects the damaged one. It requires two
distinct observed labels and exact counts. Without a known menu size,
or for just one label, general uniqueness fails. These are counts of
all possible results, not estimates from a sample.

## What if two people can ask different questions?

A board is a batch of pending requests. A test resolves some cells;
renewing the choice is safe for the entire batch if every pending
cell is resolved. Answer order, names and duplicates are not observed.
The cells correspond to independently substitutable identity paths in
[OpenPathMemory](../../lean/mettapedia/Mettapedia/Languages/MeTTa/PrimeComparisons/OpenPathMemory.lean).

```sh
python3 -B paths.py --check
python3 -B paths.py --size 2 2 --batch 0 3 --cancellable 0
python3 -B paths.py --size 2 2 --batch 1 2 --cancellable 0
python3 -B paths.py --size 4 4 --test 0 1 4 5 --batch 0 4 5 6 --drop 6
```

Name cells from zero in row-major order. The first experiment allows a
row observer to withdraw the first *k* individual names per row. A
permanent request in a row makes the others in that row irrelevant.
Otherwise each cancellable name matters. The default 4 by 3 instance
has two cancellable names per row and exactly 625 possible keys. A key
can be updated directly. The example failure pair shows why a later
request to distinguish individual names may need the originals.

The second experiment reads the actual remaining batch. Now the two
observers have no withdrawal rights. One can tell which rows are
occupied and the other which columns. On the 2 by 2 board both
diagonals give the same reports. The default question asks whether
every pending cell lies on the main diagonal. The answers differ.

* If the question is known before compression, zero extra bits
  suffice exactly when its accepted cells form a rectangle. Otherwise
  one suffices: store that answer.
* If the question can be chosen later, the worst case is a report
  with every row and column occupied. On a 4 by 4 board 41,503
  originals give this report, so the extra fixed-width record still
  needs 16 bits. Lean proves no whole bit is saved for any square
  of side at least four.

[OpenPathCommunity](../../lean/mettapedia/Mettapedia/Languages/MeTTa/PrimeComparisons/OpenPathCommunity.lean)
and [OpenPathRefinement](../../lean/mettapedia/Mettapedia/Languages/MeTTa/PrimeComparisons/OpenPathRefinement.lean)
give the comparison and memory bounds. The Python check independently
enumerates small cases and uses inclusion-exclusion for larger boards.
These are zero-error capacities, not timing or heap measurements.

## When do you actually need another participant?

From this directory, the following studies use only the Python standard
library:

```sh
python3 -B alignment.py
python3 -B communities.py
python3 -B contexts.py
python3 -B branch_views.py
```

[alignment.py](alignment.py) gives six agents different local names for
the same three objects. It records only the two local names at each
encounter. Nine contacts on a rectangular grid still leave **two**
possible translations, even though contacts for each pair of labels
connect everybody. The program fixes a coordinate frame, enumerates
compatible dictionaries, and chooses the next question without seeing
the true dictionaries. The extra reply resolves the ambiguity. Repeating
the first contact does not.

Try changing the local permutations in `TRUTH` and inspecting
`grid_trial`. To compare contact patterns, `meetings(9)` schedules twelve
examples. Requiring every encounter to involve a designated hub takes
at least sixteen. These numbers count shared examples, not communication
time. The sharp results are for noiseless bijections with three labels;
see [ThreeNames](../../lean/mettapedia/Mettapedia/Logic/WorldModel/ThreeNames.lean).

[communities.py](communities.py) compares three independent questions:

- **Who knows?** A central controller can match both room demands if
  informed in time. Without the second reading, guessing cannot cover
  all nine cases.
- **Who can act?** Either guide can locate the prospective visitor's
  destination. Neither supplies the person's own decision. A missing
  reply is not a recorded refusal.
- **What motivates an action?** The same contingent strategy is
  credible for two different preferences. The Python check examines
  stationary deviations; the Lean bound covers arbitrary unilateral
  action streams.

[contexts.py](contexts.py) checks information counts by enumeration on
up to ten slots. Six anonymous replies with a known tally require one
bit to reveal one predetermined slot, but five bits to retain the ability
to reveal an arbitrary slot later. This does not grant permission to do so.

The second part of [contexts.py](contexts.py) asks only simulated price
questions. A threshold is the sum of a setting-specific reward, a
repayment-specific reward and an unknown weight times recipient benefit.
The benefit table is `((1,1),(1,2))`. Change the private rewards in
`thresholds` and ask `inquire` which comparisons still separate this
weight from zero. The procedure rechecks four prices whose diagonal
sums balance. Each stage is a fresh run. The first demonstration
certificate at stage four uses 36 queries that stage, 100 in total.
An inconclusive run never proves an absence of concern. These are
claims about the simulated response rule, not a way to judge a person.

[branch_views.py](branch_views.py) enumerates 404 small branching sources
and tests disclosure policies. Reporting two bags of terms and events
can hide their association. Reporting a bag of pairs retains that link
but can still hide order. Removing branches by name can reveal more
than either static report.

### Run the formal clients

From `lean/mettapedia`:

```sh
lake build +Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.AddressTransport
lake env lean ../../examples/observable-realization/Cooperation.lean
lake build +Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedPriceSearch +Mettapedia.CognitiveArchitecture.CollectiveAgency.VisitCoalition +Mettapedia.CognitiveArchitecture.CollectiveAgency.IndependentReadings
lake env lean ../../examples/observable-realization/Community.lean
```

[Cooperation.lean](Cooperation.lean) displays branch addresses and intents,
the filtered answers, whether capture was authorized, and whether the
frontier is empty. A lookup can have no matching result yet while
another branch has already produced a typed answer. Then two helpers
compare a key before and after a pair substitution. Either alone is
missing a permission. Together they detect a miss before substitution
and a hit after it. These are checked partial decisions; general
decidability of conversion is not assumed.

[Community.lean](Community.lean) runs the visit, shared-exposure and
price clients. The same sensor readings give opposite conclusions under
different failure-group assignments. The price client distinguishes
`not permitted`, `unresolved` and `positive certificate`. The examples
are models, not new runtime operations.


## Can a community share just vote counts?

Run `python3 -B catalogues.py`. Each four-digit word describes how a possible
world groups four symbols: equal digits mean the same thing. You may compare
any two symbols except positions 0 and 2, the pair you want to understand.

The search generates every partition of four positions. Among catalogues of
one, two and three such worlds it looks for identical vote counts on every
pair but different possibilities for learning the hidden answer. It checks
a minimum-depth questioning strategy independently against the obstruction:
two worlds that disagree on the target and agree on every allowed reply.

* With `0001 0100 0121`, ask whether positions 1 and 3 agree. Negate the reply.
* With `0000 0102 0123`, no permitted strategy can decide: the last two
  worlds are indistinguishable by these questions.

The totals are identical. Keeping only models satisfying `1 = 3` forces
opposite answers in the two catalogues. This concerns correlations among
judgments, not probabilities or the motives of voters. The Lean results are
in `BubbleCatalogueMarginals` and `TwoHypotheses`.

## When did the world choose?

Two machines give you one fair bit. One chooses it when armed. The other
chooses it when read. Can a program discover which is which?

From this directory, with Python 3.10+ and no third-party packages:

```sh
python3 discover.py
python3 experiment.py
python3 residuals.py
python3 check.py
python3 pricing.py
```

[discover.py](discover.py) reads finite transition tables. The ordinary client
can ask for a tick or wait, then vary its next action based on the answer.
No single history distinguishes the machines. Give the client a fork **of
a simulation** after arming and it discovers this test:

```text
tick -> silent acknowledgement
                  |
              fork state
              /        \
          tick = 0   tick = 0
```

The joint chance is 1/2 if the bit is already stored, 1/4 if each fork
draws afresh. Multiplying the marginal probabilities in both cases would
silently assume the second theory. Copying an external world, replaying
from the beginning and cloning a random seed are not part of this model.

Edit `machines()` to try a different automaton. Each nonempty row is a
uniform draw over **occurrences** of (letter, successor). Include an
explicit refusal letter if needed. The solver builds a basis of predictions
using exact fractions. It closes the basis under action/letter prefixing
and, only in copy mode, pointwise products. It returns an executable
distinguishing experiment, not necessarily the shortest one. The independent
checker compares against partition refinement on small random machines.

## Live definitions

For the optional source-language comparisons supply existing executables
by path. The tMeTTa build needs its tmetta library and both profiles;
the HE build needs the he-dtt profile. For PeTTa use a CeTTa build with
the extended profile and the work library. Omitted executables are not tested.

```sh
python3 check.py --tmetta /path/to/nik/cetta --he /path/to/opt/cetta --petta /path/to/opt/cetta
python3 check.py --tmetta /path/to/nik/cetta --sweep
```

The sweep exercises each of 16 four-bit archives with each of 16
specimens at each of five budgets, with and without sharing. Both
profiles must match the independent expected reply **and** the final
specimen for all 2,560 calls per profile. It also checks all 255 A/B
plans of length zero through seven against the parity law, comparing
both transcript bags (with multiplicities) and separation counts.
Finally, it checks disclosure of a private bit and of disagreement on
all 16 two-input tables, two interfaces and four reports: 256 queries
per profile, compared with direct projection of the truth table.

- [scientist.metta](scientist.metta) and [experiment.py](experiment.py)
  start with **repeatable** probes, a different experiment from the one-shot
  machines above. A retained fair bit and a fresh draw agree on one probe.
  Two probes can separate them. Under equal priors, a matching pair gives
  posterior mass 4/6 to retention and a mixed pair gives 0/2. Neither model
  accepts a bit 2. Edit the edges and try again. A new prediction need not
  change an old ledger entry. The tMeTTa counts assume equal path weights
  within each fixed query and hypothesis, as in these tables; the Python
  interpreter normalizes at each transition even with uneven branching.
- [residuals.metta](residuals.metta) retains syntax, an explicit argument,
  a snapshot and two suspended calls across a live edit. Stepping a saved
  yield point advances its index; re-running the start does not.
  [residuals.py](residuals.py) distinguishes that state description from
  a consumed handle. Neither opens a native continuation.
- [general.metta](general.metta) checks a fixed witness at A, its invalid
  generalization and a genuinely parameterized alternative. Here
  `%Undefined%` is the response to a well-typed equation, not proof search.
- [shadows.metta](shadows.metta) evaluates the same agreement question by
  enumeration, early rejection, independent products and a fused scan.
  Use `shared` modes before `fresh` modes to represent a single split.

## What does a pause keep?

[selector.metta](selector.metta) uses tMeTTa program values to select
what happens to a held call. Sharing a two-way choice produces two
diagonal pairs. Running the code twice produces four pairs. Choosing
the strategy itself produces **six** occurrences: each diagonal twice.
The second experiment edits a live definition from red to blue before
the first use, then from blue to green before the second.

| Read the definition | Answers |
|---|---|
| At binding | red, red |
| On first force, then share | blue, blue |
| At each use | blue, green |

The next report keeps both a method and an answer. After changing red
to blue, the answer is still red; running the saved method reads blue.
Suspending the *choice* produces four pairs even when the suspension
itself is shared. Suspending the *chosen value* gives only the diagonal.

The last two queries apply this idea to the strategy itself. Keeping a
strategy across two sessions yields `2² + 4² = 20` occurrences. Picking
again for each session yields `(2+4)² = 36`. A session always has its
own provider selection. Replace the two count queries with `!(keep)` and
`!(renew)` to see the pairs. The selector sweep checks the full bags for
all nonempty binary label lists of length at most four, including repeats,
and checks the counts for an empty source.

The Lean comparison `ProviderSurface` concerns the multiset source model
and the polarized Need machine. These executable tMeTTa tests are separate
controls, not a proof of runtime correspondence.

[literal-edits.metta](literal-edits.metta) uses only tMeTTa matching
counts and literal deletions to remove one identity. It stops after the
first hit. If the count is positive and neither spelling works, the
result is `pending`, not `absent`. A third spelling then succeeds.

[live-work.metta](live-work.metta) uses **PeTTa** instead. One handle
asks the same question twice. After taking the first answer, insert a
third clause. The already entered call still owes its second answer.
The next call sees all three. Check the two printed entry markers as
well as the answers. The test varies the cut and includes deletion,
duplicates, an unrelated edit, a pause before entry and cancellation.

The tests compare these executables, not arbitrary dialects. The
corresponding mathematical distinctions are in
`GSLT/Dynamics/ServiceFrontier`, `Machines/Specialization/ServicePlans`
and `Languages/MeTTa/PrimeComparisons` under `ResumingServices`,
`PlanScheduling`, `LiveDeclarations` and `AdaptiveRemoval`. A frontier
records branch-local intents, not a global trace of external writes.

## From two bits to a distribution

For a fixed hidden depth d, two k-bit futures share the first min(k,d)
bits and have independent fair tails. One trial cannot identify d. But the
whole likelihood of a given pair is determined by the length L of its
common prefix. For independent repetitions with the same d and k, keep
only the count and minimum L for likelihood queries. Keep a separate
ledger if individual trials can be withdrawn.

For populations of worlds the survival probabilities S(k) instead give
P(d > k) = 2 S(k+1) - S(k). The inversion in the demo takes exact
probabilities, not empirical frequencies. See the [paper](../../papers/metatheory.tex)
under “When did the world choose?” for the precise domains.

## Measure rather than assume

```sh
python3 bench.py --perf --samples 5
python3 measure_tmetta.py /path/to/nik/cetta --samples 5
python3 measure_pricing.py
```

These use Linux perf user-instruction counters and fresh processes. The
tMeTTa measurement uses GNU time for peak process RSS. Python measurements
use a separate tracemalloc run for peak workload allocations, not RSS.
Run bench.py without --perf for a portable smoke test. Never compare the
memory metrics across languages.

[contracts.py](contracts.py) compares four-call equality patterns under
renaming, weights after named edits, three-hop queries in irregular graphs
and agreement histograms. The large revision case omits enumeration;
incremental maintains a dense weight array and moments; adaptive retains
exceptions to a uniform background and moments. Pinning zero fixes its
name and changes the allowed permutations. Counting a class once is
incorrect without its multiplicity. On irregular graphs the focused
implementation only filters by the exact closing edge; it does not
infer an automorphism from a colour.

[pricing.py](pricing.py) uses a binary payoff table p on L = 0,...,k.
For d between 0 and k it returns the exact numerator of the prediction
over denominator 2**(k-d). Pack the first k entries into a binary integer
and keep the terminal bit separate. The prediction uses only a suffix.
The benchmark includes 4096 interleaved bit flips and queries. The final
two columns separate CPU time for setup and edits plus queries.

[Measurements](measurements.txt) are a local snapshot, not an engine
ranking. In particular simple products beat the fused scan for the
single agreement question; enumeration won on the irregular graph.

## Proof map and provenance

The comparison uses the existing Computational Trinity and extends, not
replaces, the existing resumption syntax. The following modules are under
[the Lean library](../../lean/mettapedia/Mettapedia):

- **Static questions.** The four-operation interface is in
  `TypeTheory/Calculi/SingleBaseSTLC/{ObserverRealization,UniformObservers}`.
  [Dialogue semantics](https://martinescardo.github.io/dialogue/dialogue.pdf)
  and [Stone representation](https://personalpages.manchester.ac.uk/staff/marcus.tressl/papers/StoneDualityBooleanAlgebras.pdf)
  supply the background. `Logic/Metaphysics/{ObservableReports,ObserverEvents,ObserverRepresentation}`
  characterizes the Boolean events and the countability boundary.
- **Evidence.** `ObserverSynthesis`, `ObservableTheories`,
  `ObserverFeedback` and `EquivariantReports` in that same folder
  compare feasibility, selection, transport and renaming. The feedback
  examples model Boolean equations; they do not assign a unique solution
  to every self-referential program.
- **Access.** `GSLT/Dynamics/{InteractiveReports,InterventionParity}`
  treats a probe as an action. `ObserverAccess`, `ObserverPolicies`,
  `ObserverBundles` and `FirstSignalService` derive the policy classification,
  show where Boolean observations alone lose information, and implement
  the maximal first-signal language. Compare
  [test spaces](https://arxiv.org/abs/quant-ph/0405178); here the
  incompatibility comes from an explicit classical resource law.
- **One typed client.** `FormationEmbedding` uses the existing dependent
  presentation. `Languages/MeTTa/PrimeComparisons/ObserverPrograms`
  follows actual singleton firings and provides the scanner and scientific
  experiment. `ObserverRealizability` relates the three interpretations.
  `ObserverSpaces` checks the reached lookups using the tMeTTa world
  interface. These are comparison results, not a chosen language design.

- **Repeated action.** `Computability/FiniteIteration{,Completion,Experiments}`
  and `SingleBaseSTLC/{FiniteIterationRealization,MaterialIteration}`
  connect finite tests, pure Church terms and set-theoretic function graphs.
  Background: [monogenic profinite completion](https://games-epit.labri.fr/GAMES-EPIT_JEP_Profinite.pdf#page=30)
  and [profinite lambda terms](https://arxiv.org/abs/2301.12475).
  The finite-state cost, explicit separators and material comparison here
  are for iteration, not arbitrary higher-order computation.
- **Hidden producers and late dispatch.** `DemandIdentification`,
  `FiniteOrbitColouring`, `SquareExperiments` and `BoundedDemandIdentification`
  give the inverse law and its state cost. `ScopedDemand`, `RevisedDemand`
  and `LiveArity` compare the constraint-multiset surface to the polarized
  machine. `PolarizedNeedOpaqueAnswers` isolates the control restriction;
  `PolarizedNeedDispatch` gives the exposed-call intervention.
- **Finite experiments.** GSLT/Dynamics: ExperimentalTransport,
  ForkExperiments, HiddenCommitment, PredictiveTests. Borrowed background:
  [probabilistic testing](https://www-verimag.imag.fr/PEOPLE/monin/Publis/Docs/fc19-probatesting_long.pdf)
  and [predictive state](https://proceedings.neurips.cc/paper/2001/hash/1e4d36177d71bbb3558e43af9577d70e-Abstract.html).
  Here these are combined with free resumptions, exact joint observations,
  and an explicit distinction between stopping and copying.
- **Depth and pricing.** Logic/Metaphysics: PairedShadows, CommitmentDepth,
  PersistentObservations, ShadowPrices. The experiment links the existing
  Cantor projections and tree action to likelihood, inversion and a packed
  price representation. Related: [hierarchical exchangeability](https://arxiv.org/abs/1301.1259).
- **DistinctDraws** in Combinatorics proves the collision correction by
  splitting injections. This uses ordinary counting; the provider example
  tests where anonymous counts cease to support a named edit.
- **Reusing computations.** GSLT/Dynamics/ResumptionFocus and
  Languages/MeTTa/PrimeComparisons/{FocusedExperiments,FutureExperiments}
  relate residual substitution, adaptive execution and learning. A client
  naming a bit breaks the anonymous compression even with all likelihoods.

- **Late arguments.** `SourceLanguage/{ReadOnlyDerivations,ReadOnlyRules}`
  turns backward derivations into the existing interleaving semantics.
  `LivePolicyOperand` combines the two source reads.
  `PolarizedNeedFunctionHandoff` stops and resumes actual method closures.
  `LiveFunctionHandoff` and `LiveMotiveComparison` compare the source
  with typed executions, the latter with dependent review and material
  replay. `LiveMotiveObservers` separates term, value and work observers.
- **Sharing information, sharing actions.** `Logic/TheoryModel/{Withdrawal,JointWithdrawal}`
  separates individual and pooled rights. `OpenPathMemory`,
  `OpenPathWithdrawal`, `OpenPathCommunity`, `OpenPathGrid` and
  `OpenPathRefinement` apply the results to the submitted identity
  eliminators and their future substitutions. `GSLT/Memo/ConditionalInformation`
  gives the fixed-width cost when the old report is known.
- **Restoring a review.** `GSLT/Dynamics/NamedMergeObservation`
  characterizes union by identifier. `LiveMotiveMerge` applies it to
  the two-stage program; `LiveMotiveRestoration` gives the uniform
  obstruction and exact range decoder. The separate `PolicyMixture`
  inversion problem asks for both the method and input counts.

The bounds concern these mathematical interfaces. No extraction theorem
connects the demonstration binaries or Python implementations to Lean.
