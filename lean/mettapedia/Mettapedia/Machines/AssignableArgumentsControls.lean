module

public import Mettapedia.Machines.AssignableArguments
public import Mettapedia.Machines.AssignableArguments.StoreControls
public import Mettapedia.Machines.AssignableArguments.SimulationControls
public import Mettapedia.Machines.AssignableArguments.CollectionControls
public import Mettapedia.Machines.AssignableArguments.CompactionControls
public import Mettapedia.Machines.AssignableArguments.LastingStoresControls
public import Mettapedia.Machines.AssignableArguments.FrontierControls
public import Mettapedia.Machines.AssignableArguments.DecidedAtRetryControls
public import Mettapedia.Machines.AssignableArguments.ChangesTakenBackControls
public import Mettapedia.Machines.AssignableArguments.WaitingGoalsControls
public import Mettapedia.Machines.AssignableArguments.PostponedLocationsControls
public import Mettapedia.Machines.AssignableArguments.JointMoveControls

/-!
# Controls for assignable arguments

Examples and counterexamples for `Machines.AssignableArguments`: the definitions against a real
system, and each condition against a program that shows the difference without it.

* `StoreControls`: goals with the answers of SWI-Prolog 10.1.21 (`Answers`), the two in which the
  answers differ (`undone_newer`, `lasting_newer`), and each hypothesis of the theorems on writes,
  on following variables and on tests made at a save.
* `SimulationControls`: which terms need locations, and that the others need none, also where
  something is stored for good that is not settled (`names_needed`, `naming_example`, `named_late`,
  `named_unsettled`).
* `CollectionControls`: each clause of `Collected` against a state that meets all the others
  (`all_needed`), where two of them ask for more than is needed (`extra_record_harmless`,
  `order_asks_for_more`), which records are needed (`record_needed`, `record_missing`), and what may
  be forgotten (`forgotten_is_garbage`, `forgets_alone`).
* `CompactionControls`: which record of a variable to keep (`oldest_record_needed`), why the places
  are in the order of the variables (`swapped_tells`, `bound_argument_tells`), what the order alone
  does not give (`order_does_not_keep_together`), and a collection of any size (`real_collection`),
  which is one of the smallest (`smallest_collection`).
* `LastingStoresControls`: what the rule for lasting stores allows and what it leaves out
  (`copy_by_rule`, `pushes_by_rule`, `shared_unsettled`, `freed_unsettled`), and a program outside
  the region that one other operation brings inside (`linked_outside`, `undone_inside`).
* `FrontierControls`: how far the frontier may go back (`frontier_back`, `frontier_too_low`), what
  the numbers save (`machine_saves`) and allow (`machine_tests`), what the machine frees in loops
  (`counting_ten`, `collected_every_turn`), what lowers the bar (`bar_comes_down`), and what the
  machine does outside the region (`outside_the_region`, `stored_list`, `bound_after_cut`,
  `keeps_stored_hypotheses`, `naming_shows`, `naming_hidden`).
* `DecidedAtRetryControls`: which changes a retry takes back when it decides by the notes
  (`collection_seen`, `store_between`, `constant_between`, `collection_too_late`, `swept_answer`,
  `retried_again`, `note_of_retry`), how far it may go (`frontier_goes_back`, `back_to_first_store`,
  `back_to_inner_store`, `dangling`, `undo_from_the_store`, `noted_too_early`), and what a collection
  has to keep then (`read_is_not_enough`, `read_is_enough_in_region`, `record_has_to_stay`,
  `comparison_shows`, `same_content_has_to_stay`, `passed_on_has_to_stay`, `bar_is_kept`,
  `records_go_with_notes`, `collection_is_no_store`, `oldest_taken_back`) and may change
  (`collected_on_the_way`, `collection_found`, `collected_and_moved`, `early_reset`), if a program
  that follows variables without end does not count (`circle_shows_frontier`).
* `ChangesTakenBackControls`: the same changes, found from the program that has run (`store_decides`,
  `inner_retry_counts`), what a variable holds again (`linked_stays`, `save_comes_back`,
  `holds_at_retry_hypotheses`), and after a collection (`seen_after_collection`).
* `WaitingGoalsControls`: goals that go together (`go_together`, `one_stays`), the goal of an
  alternative, which stays as long as somebody can wake it (`goal_stays_iff`, `linked_wakes`,
  `cut_wakes`), and a program that looks at a goal without waking it (`asked_for`).
* `PostponedLocationsControls`: terms that wait for their locations unseen (`waits_unseen`,
  `compared_by_numbers`, `moved_while_waiting`), and what shows if the numbers are not the next ones
  (`number_too_high`, `number_too_low`, `age_shows`), if the bar goes up too late (`bar_goes_up`,
  `bar_goes_up_at_once`), or if the locations are not filled in as they should (`every_reference`,
  `filled_for_good`).
* `JointMoveControls`: values that move together (`joint_move`, `moved_in_between`, `first_numbers`),
  also after a query that is undone (`query_undone`), and what shows if they do not, or not in order
  (`moved_one_by_one`, `free_moved_one_by_one`, `equal_not_same`, `order_shows`, `third_query`,
  `joint_move_in_circle`); when two terms are one and stay one (`one_box_stays_one`,
  `one_box_in_the_machines`), and a change that is seen in another location
  (`seen_in_another_location`); and what programs can tell apart (`exchanged_do_not_match`,
  `matches_itself`, `cycle_unrolled`), so which bound variables they cannot tell from their values
  (`bound_is_not_found`, `bound_gives_way`, `two_become_one`, `machines_do_not_tell`,
  `machine_tells_bound`).

**What is not covered.** The weakest form of the clauses of `Collected`; one condition on the records
that is both enough and needed for programs that store what is not settled; and how SWI-Prolog
reaches its answers.
-/
