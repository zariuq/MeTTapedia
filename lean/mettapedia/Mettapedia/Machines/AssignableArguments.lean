module

public import Mettapedia.Machines.AssignableArguments.Store
public import Mettapedia.Machines.AssignableArguments.Simulation
public import Mettapedia.Machines.AssignableArguments.Collection
public import Mettapedia.Machines.AssignableArguments.NeededRecords
public import Mettapedia.Machines.AssignableArguments.ForgottenRegisters
public import Mettapedia.Machines.AssignableArguments.Compaction
public import Mettapedia.Machines.AssignableArguments.LastingStores
public import Mettapedia.Machines.AssignableArguments.Frontier
public import Mettapedia.Machines.AssignableArguments.Layers
public import Mettapedia.Machines.AssignableArguments.LayersOfLog
public import Mettapedia.Machines.AssignableArguments.ForgottenLayers
public import Mettapedia.Machines.AssignableArguments.CollectedLayers
public import Mettapedia.Machines.AssignableArguments.MachineLocations
public import Mettapedia.Machines.AssignableArguments.DecidedAtRetry
public import Mettapedia.Machines.AssignableArguments.CollectedRecords
public import Mettapedia.Machines.AssignableArguments.NewestStore
public import Mettapedia.Machines.AssignableArguments.ReadersAfter
public import Mettapedia.Machines.AssignableArguments.MarksOnCycles
public import Mettapedia.Machines.AssignableArguments.LostRecords
public import Mettapedia.Machines.AssignableArguments.WaitingGoals
public import Mettapedia.Machines.AssignableArguments.PostponedLocations
public import Mettapedia.Machines.AssignableArguments.DecidedByReading
public import Mettapedia.Machines.AssignableArguments.JointMove
public import Mettapedia.Machines.AssignableArguments.Indistinguishable
public import Mettapedia.Machines.AssignableArguments.ComparedStates
public import Mettapedia.Machines.AssignableArguments.ChangesTakenBack

/-!
# Terms with arguments that can be assigned

Prolog can change a term in place: `setarg/3` and `b_setval/2` assign an argument or a global
variable until backtracking, `nb_setarg/3` and `nb_setval/2` for good. Here a store of variables and
shared terms gets both without a new kind of cell. An argument that can be assigned is a variable of
the store, a *location*, and to assign it is to overwrite its content.

When every argument has a location, this is the usual heap of a Prolog machine: the arguments of a
term are variables next to each other (`State.locate_range`), and a collection that packs the
variables it keeps, in their order, leaves them next to each other if it keeps all of them
(`rank_block`). But only the terms that are assigned or compared need locations. The others can
share their arguments.

A program is a list of operations, and all that it learns is their outputs (`outs`). What it does
next can depend only on these, so equal outputs for every list of operations are equal behaviour for
every program. To copy, compare, print and unify terms are such programs. One operation tells which
of two free variables is the older, so a unifier can let the newer one refer to the older.

**The parts.** First the model, in which a retry takes back every undoable change since the save.
* `Store`: the definitions, and what holds of every program, whatever it stores for good: what a
  retry undoes and what it keeps (`undone_writes`, `lasting_writes`), when following variables ends
  (`following_ends`), and which tests made at a save may be used at the retry (`saved_tests`).
* `Simulation`: two states that run alike. The arguments of a functor need locations only if the
  program assigns or compares its terms (`names_only_where_needed`, `functors_that_need_locations`).
* `Collection`: what a collection may do. After it every program in the region goes on as it would
  have, later assignments to old locations included (`Collected`, `collected_runs_alike`).
* `NeededRecords`: which records a collection has to keep, exactly (`collected_runs_alike_iff`).
* `ForgottenRegisters`: a collection may start from the registers that the rest of the program
  mentions, the computation and each alternative from its own (`forgotten_runs_alike`).
* `Compaction`: a collection for every marking (`compact_runs_alike`, `exists_compact`), and any
  number of collections in one run (`collections_run_alike`).
* `LastingStores`: how a program stays in the region (`settled_by_construction`).

Then a machine that decides by comparing numbers.
* `Frontier`: which writes need a record, and how far a retry may set the frontier back. The machine
  has the frontier at each save, and one number for all alternatives, the *bar*, which goes up when a
  value is stored for good (`machine_runs_alike`, `Machine.Bounded.collected`,
  `Machine.next_after_branch`).
* `MachineLocations`: when that machine shows which terms have locations
  (`machine_names_only_where_needed`), and a rule for its bar with which it does not
  (`machine_hides_locations`).
* `DecidedAtRetry`: it may as well keep every record and decide at the retry which changes to take
  back (`late_outs`), by the marks and numbers that it has noted (`late_keeps`).
* `ChangesTakenBack`: the same said of the program that has run (`Late.retry_sets_back`), and so what
  a variable holds again (`Late.holds_at_retry`, `Late.undone_writes`), in a run with collections too
  (`Late.Run.after_retry`).
* `CollectedRecords`: collections while the decision is left to the retry (`late_run_outs`), what is
  enough to keep (`Machine.Suffices`, `Late.Noted.exists_compact`), and what else a retry may do
  (`Late.Noted.retryFrom`). The machine that drops records can be collected in the same way, before
  every operation (`Machine.exists_swept`).
* `NewestStore`: a retry may go back as far as the newest store for good whose term can still be read
  (`Late.Unread`, `Late.Noted.retryFrom_unread`).
* `LostRecords`: what a reader can pass on to an older one (`Layered.Has`, `Late.Noted.finds_again`),
  and so which records have to stay and which have to go (`Late.Noted.record_stays`,
  `Late.Noted.location_record_iff`), if no program is to notice the collection (`Late.Unnoticed`).
* `WaitingGoals`: when a goal that waits for a variable may go (`Late.Run.forget_goals`,
  `Late.Noted.goals_may_go_iff`).
* `DecidedByReading`: the same in the region, where a collector may go by what each reader reads
  (`late_runs_alike`, `Late.Bounded.renewed`).
* `MarksOnCycles`: which writes need a mark, so that every walk over a cyclic term ends (`marked_run`,
  `marked_run_walks_end`).
* `PostponedLocations`: a term may get its locations when the program first assigns one of its
  arguments, or whenever the machine likes (`Postponing.lazyOuts_eq`, `Postponing.Run.outs_eq`), and
  it may be collected while it waits (`Postponing.Fits.exists_compact`).

Much of this rests on a machine without a log.
* `Layers`: each open alternative says what its retry gives back. One relation serves for all in which
  two such machines may differ without a program noticing (`Carried`, `Carried.outs_eq`).
* `LayersOfLog`: a machine with a log is such a machine (`Machine.layered_outs`).
* `CollectedLayers`, `ForgottenLayers`: what a collector may do to it, and which registers it may
  forget, in every program (`Layered.Run.outs_eq`, `Layered.Forgotten.outs_eq`).
* `ReadersAfter`: what each reader can get at and finds after one operation
  (`Layered.Allocated.reach_free`, `Late.Run.allocated`).

And two parts on the time between two programs, when no alternative is open.
* `JointMove`: all values move together, and no later program notices (`joint_moves_unnoticed`,
  `machine_joint_moves_unnoticed`), also when each program is collected on the way
  (`late_queries_unnoticed`), or undone at its end (`late_undone_unnoticed`). So it is with all that
  the computation can read in the middle of a run (`Late.Run.moved`). When two paths lead to one
  location (`one_location_iff`), and that no collection changes it (`JointMove.sameLocations`,
  `Late.Run.sameLocations`).
* `Indistinguishable`: what programs can tell apart, exactly (`indistinguishable_iff`,
  `machine_indistinguishable_iff`, `late_indistinguishable_iff`), and which variables of two states
  correspond (`movesInOrder`).
* `ComparedStates`: a comparison that is computed, and that finds a difference exactly when some
  program does (`State.Idle.compared_iff_outs`, `Late.compared_iff_outs`).

**The region.** The theorems on collections in the model, and the one that the machine gives the
outputs of the model, speak of programs that store for good only what is settled: no part of the
value has a change that the retry of a live alternative would undo (`StoresSettled`). A machine
cannot test this on a log that has lost records, and need not. A value is settled if it is a term in
which no variable stands, not even a bound one, and no location; a free variable that is no location;
or a term that was just built from such values and new variables (`Storable`). So a copy made for the
purpose may be stored, as long as nothing was written and no alternative was retried since. Otherwise
copy again.

SWI-Prolog copies less. `nb_setarg/3` shares the old value where the new one contains it, and since
version 9.3.18, by the manual, so does `nb_setval/2`. Version 10.1.21 shares a value there that
`nb_linkval/2` had stored, and copies one that `nb_setval/2` had copied. Both store a free variable
itself. If it is newer than the argument, SWI-Prolog lets the variable refer to the argument from
then on, for good: after `T = f(0), nb_setarg(1,T,X), nb_setarg(1,T,5)` with a new `X`, `X` is 5.
`Op.assign` stores a reference to `X` instead and leaves `X` free. SWI-Prolog's answer is that of a
variable that is the argument of a term of its own (`Controls.lasting_newer`).

`nb_linkarg/3` and `nb_linkval/2` copy nothing. These four can store what is not settled
(`Controls.shared_unsettled`, `Controls.freed_unsettled`, `Controls.linked_outside`). A translator
that keeps the clause it is translating in a global variable is outside the region with
`nb_linkval/2`, as soon as a part of the clause was bound under an open alternative, and inside with
`b_setval/2` (`Controls.undone_inside`).

**Outside the region** a correct collection can be told from none (`Controls.settled_needed`), and
the machine from the model (`Controls.region_needed`). The manual of SWI-Prolog calls the semantics
of `nb_linkval/2` on backtracking poorly defined, and a `garbage_collect/0` on the way can change the
answer. With

    kept(V) :- ( T = f(X), ( X = a -> true ; true ), nb_linkval(k,T), fail ; nb_getval(k,V) ).

`V` is `f(_)`, and with a `garbage_collect` before the `nb_linkval/2` it is `f(a)`
(`Controls.collection_seen`). The alternative that the condition opens knows `X`, so `X = a` has a
record. At the store this alternative is cut, and no other one knows `X`. But as long as the record is
there the retry undoes `X = a`. (The goals here stand in a clause. In a query all variables are there
before the first goal, and any alternative knows them.)

The answer is fixed when every record that serves no alternative any more is gone by the next store
that raises the bar. So it is on a machine that drops such records at each cut, and on one that
decides at the retry (`late_outs`, `Machine.Swept.outs_eq_tidied`). So it is in SWI-Prolog, as far as
tests show, if a collection comes directly before each store for good and before each exception whose
ball is no atom. The answer is then this (`Late.retry_sets_back`, `Late.holds_at_retry`), whatever is
collected on the way (`Late.Run.after_retry`):

> A term that is linked for good keeps what its variables hold at the store, until they are assigned
> for good. There is one exception: the retry can take back changes that were made before the store.
> It takes back a change made since the save of the retried alternative, if no alternative that was
> open then has been retried in the meantime, and if the variable was there at one of these times: at
> this save; at a store for good before the change; at the save of another alternative that was open
> at the change and still is at a store for good after it. Such a variable gets back what it held
> before the first of these changes.

So what was there at the save, and was not assigned for good since, holds again what it held then
(`Late.undone_writes`, `Controls.save_comes_back`). And an assignment for good is lost when an earlier
change of the same place is taken back: `( setarg(1,T,b), nb_setarg(1,T,c), fail ; … )` leaves `T` as
it was (`Controls.undone_then_lasting`).

Only those stores count that raise the bar (`Rule`). In SWI-Prolog these are the stores of a term with
arguments, a string, a float or a big integer, that of a free variable in a global variable, a
`b_setval/2` that has to give its name a location first, and each exception whose ball is no atom. A
name has no location if it is unknown, or if its value is an atom, a number or a string, or was put
there by `nb_linkval/2`. An atom or a small integer that is stored does not count, nor does a free
variable that becomes an argument (`Controls.constant_between`, `Controls.free_argument_first`,
`Controls.ball_counts`). An `nb_linkval/2` of the very term that the name holds does nothing at all, so
it is no operation of the program here. But the first call of a library predicate counts, because it
loads the library: `T = f(X), empty_assoc(_), X = 1, nb_linkval(k,T), fail` leaves `X` free the first
time, and after that it is 1.

A binding gets no record if its variable is newer than every alternative that stands then, and newer
than the last store that raised the bar. Then it stays (`raised_keeps_content`,
`Controls.stored_list`, `Controls.bound_after_cut`). So it is in a translator that opens no
alternative on the way and stores its clause at the end. A parser that tries one rule after the other
makes bindings under alternatives that are cut by the time of the store. If their records are still
there, the retry of an older alternative takes them back (`Controls.keeps_stored_hypotheses`).

What holds of every program is in `Store`, and for the machine in `raised_keeps` and, as long as it
is not collected, in `machine_reads_allocated` and `machine_following_ends`.

**A machine that decides at the retry, and its collector.** The rules below are enough for the answer
above, in every program (`late_run_outs`), if the newer of two free variables refers to the older. An
`nb_setarg/3` that stores a newer free variable breaks this. So a translator first gives such a
variable a term of its own, and makes it refer to the argument (`Controls.lasting_newer_rule`). The
controls show what goes wrong without the rules. Let `m` and `b` be the mark and the number of the
alternative that is retried.
* *Every undoable change gets a record.* At each store that raises the bar the machine notes the
  place in the log with the frontier, and the mark and the number of each open alternative.
* *What the retry takes back.* A record above `m` whose variable lies below `b`, or below the number
  of a note that stands between `m` and the record (`takenBack`).
* *What it may take back besides.* Everything from the newest store for good on whose term can still
  be read, if the frontier goes back no further than to where it was then, or to `b` if this is
  higher (`Controls.back_to_first_store`, `Controls.back_to_inner_store`). Nothing that was done
  before that store (`Controls.undo_from_the_store`). If no such term can be read, everything, and
  the frontier goes back to `b` (`Controls.frontier_goes_back`). What can still be got at may not lie
  at or above the new frontier (`Controls.dangling`). So a machine that is not sure whether a term can
  be read has to say that it can. The frontier may always be higher.
* *The note of the retry.* It leaves one at `m`, with the bar (`Controls.note_of_retry`). A note with
  the frontier can be wrong (`Controls.noted_too_early`). If the frontier went back below the bar,
  then the bar goes down to it first, and notes with a higher number go (`Late.retryFrom`).
* *What has to stay of the notes.* Only the bar. At a collection the number of each open alternative
  goes up to it, and then all notes may go (`Controls.bar_is_kept`). It goes no higher, for a
  collection is no store (`Controls.collection_is_no_store`). This holds in the region too.
* *Which records stay.* Those that the retry would take back, if a newer reader can get at the
  variable. Of several such records of one variable that belong to one alternative the oldest is
  enough. Another one does not do in its place if a test tells their contents apart
  (`Controls.oldest_taken_back`). A record can be needed although the variable looks the same before
  and after (`Controls.comparison_shows`), and for a location it is even if the contents are the same
  (`Controls.same_content_has_to_stay`, `Late.Noted.location_record_iff`).
* *Which records go.* Those that the retry would not take back, if their variable lies below the bar
  or below the number of the alternative. The notes that said so are gone, and the oldest record that
  is left counts. Such a record has to go if the retry would take back no other one of the variable
  (`Controls.records_go_with_notes`, `Late.Noted.location_record_iff`), and beside another one if a
  test tells their contents apart (`Late.Noted.finds_again`). In the region they may stay.
* *Who can get at a variable.* Who reads it. And who comes after a reader that can get at it, if the
  variable lies below his number or below the bar (`Gets`), for the newer reader may link it for good.
  So it does not help that the alternative itself does not read it (`Controls.read_is_not_enough`,
  `Late.Noted.record_stays`), nor that the one that links it finds it only in a term that yet another
  one linked (`Layered.Has`, `Controls.passed_on_has_to_stay`). In the region only reading counts
  (`Controls.read_is_enough_in_region`).
* *Which waiting goals may go.* Those whose reader can get at no variable for which they wait
  (`Late.Run.forget_goals`). One has to stay if the program can bring its reader to such a variable
  (`Late.Noted.goal_wakes`). Each alternative has goals of its own, and its goal stays although the
  computation has bound the variable (`Controls.goal_stays_iff`). The terms of a goal count only if
  the goal stays. So the collector first leaves out all goals, and then takes in those that can still
  be woken, with all that they lead to, until there are no more (`Controls.go_together`,
  `Controls.one_stays`). A program that looks at the goals that are left counts as a reader of them
  (`Controls.asked_for`).
* *Which contents stay.* What a variable holds, if the computation can get at the variable. If only
  alternatives can, it may get at once what the newest of them will find in it, and the records that
  would have brought this back go (`Controls.early_reset`). A record that stays keeps its old content.
* *New places.* The variables keep their order, and the numbers of the alternatives go with them
  (`Places`).

**Values that move together.** Between two queries all values of global variables may move to new
places (`JointMove`). Nothing has to be settled for this. What is asked is one renaming for all, in
the order of the variables. Then the bar starts from the beginning again, and no note is left. For
the machine that decides at the retry this is one more collection (`JointMove.collected`,
`Controls.collected_and_moved`). A query may also be undone at its end, by a retry of an alternative
that was saved before its first goal. Then the kept values are left and what was assigned for good,
and everything else that was there is back as it was (`Late.undone_writes`). The machine may start
from the beginning again, with an empty log (`late_undone_unnoticed`, `Controls.query_undone`).
* Values that are moved one by one lose what they share (`Controls.moved_one_by_one`,
  `Controls.free_moved_one_by_one`).
* What is equal is not one, and may not become one (`Controls.equal_not_same`).
* Two free variables may not be exchanged (`Controls.order_shows`).
* A value has to move with the others although no query reads it for a while
  (`Controls.third_query`).

A bound variable that is no argument may give way to its value, and two of them may become one
(`Controls.bound_gives_way`, `Controls.two_become_one`). All others have to stay, each for itself
and in their order (`indistinguishable_iff`). A machine has this freedom too if the functor decides
which stores raise its bar (`machine_indistinguishable_iff`). A rule that looks for variables in the
whole term shows a bound one (`Controls.machine_tells_bound`). So a collector can be tried between
two programs: compare what it leaves with what it found (`State.Compared`), pair by pair, also
through cycles (`Controls.cycle_unrolled`).

What is assigned through one path is seen through another one exactly when the way from the second
location goes through the first (`change_seen_iff`). It need not be the same location. In
`T = f(V), S = g(V)` the argument of `S` refers to that of `T`. So what `nb_setarg/3` assigns in `T`
is seen in `S`, and what it assigns in `S` is not seen in `T` (`Controls.seen_in_another_location`).
Two locations are one exactly when each shows what is assigned to the other (`one_location_iff`).

**Locations.** The set of functors that get locations may grow while a program runs, as long as no
operation meets an older term that has none (`Controls.named_late`). When one does (`Out.unnamed`),
it is too late: which terms were one is no longer known (`Controls.names_needed`). The theorems on
this do not need the region (`Controls.named_unsettled`). It is enough that following variables ends
(`FollowingEnds`), and it does if the newer of two free variables refers to the older
(`followingEnds_of_newerToOlder`).

That is so in the model. In the machine, outside the region, a term with locations can raise the bar
where the same term without them does not. Then a retry undoes a binding in the one case and keeps
it in the other (`Controls.naming_shows`). Under the two conditions above, the machine can show
which terms have locations in this way only (`machine_names_only_where_needed`). It does not show
them when only constants leave its bar where it is and the functor decides which
(`machine_hides_locations`, `Controls.naming_hidden`). The rule of SWI-Prolog is of this kind.

It is never too late if the machine has left numbers free for the locations when it built the term.
Then it may fill them in at the first assignment, or at any other time. No program can tell, in the
region or outside, if following variables ends (`Postponing.lazyOuts_eq`, `Postponing.Run.outs_eq`).
The numbers have to be the next ones, no higher (`Controls.number_too_high`) and no lower
(`Controls.number_too_low`). While the term waits, it raises the bar as with its locations
(`Controls.bar_goes_up`), it is compared by its numbers (`Controls.compared_by_numbers`), and a
collector keeps and moves them as if the locations were there (`Controls.moved_while_waiting`). In the
end every reference to it gets the locations (`Controls.every_reference`), and there is no record of
this (`Controls.filled_for_good`).

**What a collection has to keep in the region.** Each clause of `Collected` is needed
(`Controls.all_needed`). Three things are easily missed.
* A record can be needed where every reader finds the same content. A later assignment that lasts is
  lost exactly where an older record stands (`ObservedUndoLog.replace_preserves_iff`,
  `Controls.record_needed`). For what the readers find now, a record is needed only where two of
  them find different contents (`ObservedUndoLog.can_project_iff`).
* The older of two variables stays the older. It decides which of two free variables refers to the
  other, and a later assignment shows that (`Controls.swapped_tells`). An argument that is bound
  counts as well, because a program can free it (`Controls.bound_argument_tells`).
* One term stays one, because `same_term/2` can ask (`Controls.one_term_stays_one`).

**Three rules that fail.** After a value was stored for good, an old alternative can reach variables
newer than itself. Then a variable that is newer than every alternative may need a record
(`Controls.newer_location_needs_record`), and a retry may not set the frontier back to where it was
at the save (`Controls.frontier_too_low`). `Machine` corrects both rules with its bar. A term in
which no variable and no location stands need not raise it. If a number did, a loop that counts with
`nb_setarg/3` and fails would keep every variable that it makes (`Controls.counting_ten`). And the
first content of a new variable may not be written as a binding with a record. A term that is built
under an alternative and linked for good would lose it at the retry
(`Controls.first_content_recorded`).

**Which variable is the argument.** In SWI-Prolog one occurrence of a new variable is the variable
itself, and the others refer to it. After `T = f(X), setarg(1,T,5), setarg(1,T,6)` `X` is 6, because
it occurs first in `T`. If a goal was called with `X` before, it is 5: the first assignment binds
`X`, and the second one replaces the argument. In a term that `copy_term/2`, `findall/3` or
`term_to_atom/2` makes, the built-in predicate decides which occurrence is the first. Here `Op.build`
says it. When a variable is passed on, its content goes on if it has one, and the variable itself
while it is free.

Where the argument is a free variable, `setarg/3` binds it and `nb_setarg/3` replaces it
(`Controls.setarg_free`, `Controls.second_term`). When an undone `setarg/3` stores a newer free
variable, SWI-Prolog departs from its manual, and the model does not (`Controls.undone_newer`). When
a lasting store takes a newer free variable, the two differ as well (`Controls.lasting_newer`).

**What is not covered.**
* An algorithm that marks what the readers read or can get at while an alternative is open. Between
  two programs `State.readSet` is one, and `ConstructorContextMarking` has one for another heap.
* Outside the region one condition on the records that is both enough and needed. What is enough also
  asks for the record of a bound variable that stands in a register only, and for the goals that wait
  for it, for the oldest of several records, and for all contents as they are, and not up to a
  matching.
* What programs can tell apart while an alternative is open. What a test of the reader that is served
  first can tell is known (`Late.Noted.finds_again`), and between two programs everything is
  (`indistinguishable_iff`).
* The room that terms take. Variables have numbers, which a retry and a collection free. A machine
  that also frees the room of terms at a retry has to keep every term that was stored for good, one
  without variables too.
* The difference between failure and an error: both are `Out.no`.
* Alternatives that are not retried newest first, exceptions other than as a cut and a retry, the soft
  cut, which removes an alternative and keeps the newer ones, and several threads.
* A collection in the middle of an operation, as when a unifier runs out of room.
* What `same_term/2` says of two constants. Here it is `Out.unnamed`. A system goes by how it stores
  them.
* Attributed variables, but for the goals that wait for them (`WaitingGoals`), and the names that a
  system prints for free variables.
* Outside the region, a collector that replaces a bound variable by its value while an alternative is
  open. In the region it may, if every reader that reaches the variable finds this value (`Collected`).
* An operation that forgets a kept value, as `nb_delete/1` does.
* Time and memory, and any implementation.

**Cyclic terms.** A term can be put into itself here, and then a walk over it ends only if each cycle
has a mark. A retry can close a cycle by itself (`MarkedCycles.Controls.cyclic_after_retry`). So the
rule for marks depends on what the retry takes back.
* `Machines.MarkedCycles` has the rule for a retry that undoes every record above its mark
  (`Marking.Step.safe`). For the machine that decides at the retry this rule is not enough
  (`MarkedCycles.Controls.plain_rule_fails`).
* `MarksOnCycles` has the rule for that machine, for every reader, with collections and with the
  freedom at the retry (`marked_run`, `marked_run_walks_end`).
* The simplest rule that a runtime can follow: every term with a variable gets a mark when it is
  written (`Late.Marks.of_all`). To give fewer marks, a runtime does this for the writes for good, and
  marks what a retry undoes only if the term leads back to the variable through contents without a mark
  (`Late.Marks.of_lasting`). The search for this stops at each mark.

A mark belongs to a content. A record keeps it, a retry brings it back, and a collector moves it along
(`MarkedCycles.Controls.mark_comes_back`). What a new variable holds needs none.

**Next to `Languages.MeTTa.CollectionsBetweenRetries`.** That file shows for a store of bindings
that each retry keeps the view that its alternative had when it was saved, up to substitution
passes, whatever was saved, retried, cut, copied and collected in between (`Step.keepsViews`,
`retry_keeps_view`). It has what is missing here: addresses in a heap, the substitution of the
current bindings into the saved roots, a collector that copies what the alternatives reach one after
the other (`Config.KeepsViews.oldest_first_step`), and a shortest log
(`Config.KeepsViews.minimum_history`). There the store changes without a record only where no
alternative reads, and nothing is kept over a retry, so the three rules above hold. Here an
assignment that lasts goes to locations that every alternative may read. And it is not enough to
find the same view at the retry, since a view does not show whether a record stands. So the
comparison here is with every later program.

**Next to `Logic.Prolog.RuntimeControl` and `Logic.LP`.** They define `nb_setval/2`, `nb_getval/2`
and `nb_delete/1` on a heap of cells. A store installs a copy at the end of the heap and raises one
floor for all alternatives, below which a retry frees nothing (`persistentHeapFloor`). The bar of
`Machine` is such a floor for variables. `Controls.newer_location_needs_record` shows of programs
what `RuntimeProtectedUndo.a_filter_for_the_earlier_floor_cannot_be_reused_after_growth` shows of a
store. New here are assignments inside terms, lasting assignments to old locations, values that
raise nothing, and equal behaviour of every later program after collections.

## References

The parts name the literature on tidying a trail (`DecidedAtRetry`), on collectors for Prolog that
copy or reset early (`CollectedLayers`, `JointMove`), and on full abstraction (`Indistinguishable`).

* K. Pauwels, T. Schrijvers and S.-C. Mu, *Handling local state with global state*, Mathematics of
  Program Construction (MPC 2019), LNCS 11825, 18–44, 2019. §4.3 defines an assignment that a
  backtrack restores from one that it does not, and observes that such an assignment of the value
  that is already there can be told from no assignment at all by a plain one after it: the record of
  an unchanged value counts. §5.5 replaces every assignment by the restoring one; programs that mix
  the two, and dropping records, are outside that translation.
* G. Morrisett, M. Felleisen and R. Harper, *Abstract models of memory management*, Functional
  Programming Languages and Computer Architecture (FPCA 1995), 66–77, 1995. Definitions 2.2 and 2.3:
  garbage is what can be removed so that the program still has the same result. Theorem 3.3: what
  the free variables do not reach is garbage. Theorem 3.4: collections at any time during the
  evaluation do not change the result; `collections_run_alike` is its counterpart for several
  readers with an undo log.
* *SWI-Prolog Reference Manual*, as it comes with version 10.1.21 (it calls itself 10.1.9), §4.21.1
  (`setarg/3`, `nb_setarg/3`, `nb_linkarg/3`, `duplicate_term/2`, `same_term/2`) and §4.33
  (`b_setval/2`, `nb_setval/2`, `nb_linkval/2`, `nb_delete/1`). The answers in the controls are
  those of version 10.1.21.
-/
