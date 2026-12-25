module

public import Mettapedia.Machines.AssignableArguments.MachineLocations
public import Mettapedia.Machines.AssignableArguments.CompactionControls
public import Mettapedia.Machines.AssignableArguments.LastingStoresControls
public import Mettapedia.Machines.AssignableArguments.SimulationControls

/-!
# Controls: the frontier and the machine

**The frontier.** After a branch that stored nothing for good it may go back to where it was at the
save (`frontier_back`). It may not go below a variable that is read (`frontier_too_low`), nor below
one that is only recorded (`frontier_recorded`).

**What the machine does.**
* It records nothing where there is no alternative, and a failed branch gives its variables back
  (`machine_saves`). Tests that were made at a save serve it at the retry (`machine_tests`).
* A value with a variable that is stored for good raises the bar, and it has to (`bar_raised`). A
  collection lowers it again (`bar_comes_down`).
* A loop that stores a number for good and fails keeps no variable, and one that stores a new
  variable keeps them all, until a collection (`counting_ten`). Between the two stands a term like
  `count(3)`: it depends on the rule for the bar.
* The counter of `real_collection` needs one variable, and with a collection after each turn at most
  two records, however long it counts (`machine_turns`, `collected_every_turn`).

**Outside the region** the machine can give other outputs than the model (`region_needed`). It
still reads allocated variables only, and following them ends (`outside_the_region`).
* A value that is stored for good keeps the bindings that have no record (`stored_list`,
  `bound_after_cut`), and need not keep the others (`keeps_stored_hypotheses`).
* The rule for the bar decides which bindings get a record. That of SWI-Prolog (`swi`) lets a free
  variable become an argument (`free_argument_first`, `newer_argument`), and atoms and small integers
  be stored, but no string, and of the balls of exceptions only the atoms (`string_between`,
  `ball_counts`).
* It can show whether a term has locations, although nothing is assigned (`naming_shows`). It does
  not where the bar goes up at the same operations (`naming_hidden_by_bar`), and never under a rule
  that goes by the functor (`naming_hidden`). That only constants pass is not enough
  (`rule_by_locations`), and the other hypotheses are needed (`machine_naming_hypotheses`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

universe u

variable {F : Type u}

/-! ## The frontier -/

/-- `( setarg(1,A,1), B = f(_), fail ; true )`. -/
def dropped : List (Op String) :=
  [const "1", .assign true 1 0 (some 2), .build true "f" [none]]

/-- **After a branch that stored nothing for good the frontier may go back.** The branch made a
variable, and its number may be used again. No program in the region sees it. -/
theorem frontier_back (rest : List (Op String)) (settled : StoresSettled {} (count0 ++ rest)) :
    let c := after {} count0
    let d := after c (.save :: dropped ++ [.retry])
    c.next = 1 ∧ d.next = 2 ∧ outs c rest = outs {d with next := 1} rest := by
  refine ⟨rfl, rfl, undone_branch count0 dropped rest 1 settled ?_ (stays_of_along
    ⟨List.suffix_refl _, List.suffix_refl _, List.suffix_refl _, List.suffix_refl _⟩) rfl
    (Nat.le_refl 1)⟩
  simp [dropped, const, Op.Lasting]

/-- `A = count(0), ( nb_setarg(1,A,f(_)), fail ; true )`. -/
def storedNew : List (Op String) :=
  count0 ++ [.save, .build true "f" [none], .assign false 1 0 (some 3), .retry]

/-- **After one that did, it may not.** The variable in `A` lies above the old frontier. If the next
new variable gets its number, the two are one. -/
theorem frontier_too_low :
    let c := after {} storedNew
    let later := [.fresh, .arg 1 0, .arg 3 0, .same 2 4]
    StoresSettled {} storedNew ∧ (after {} count0).next = 1 ∧ c.next = 2 ∧
    outs c later = [.ok, .ok, .ok, .no] ∧ outs {c with next := 1} later = [.ok, .ok, .ok, .ok] :=
  ⟨storesSettled_of_settles (n := 9) rfl, rfl, rfl, rfl, rfl⟩

/-- `A = f(X), ( nb_linkarg(1,A,g(0)), fail ; true )` makes `X` lead to `g(0)`. Then
`( setarg(1,X,5), nb_setarg(1,A,5), … ; … )`: nobody can get at `g` any more, and the log has a
record of its argument, the variable 1. -/
def recordedOnly : List (Op String) :=
  [.build true "f" [none], .save, const "0", .build true "g" [some 2], .assign false 1 0 (some 3),
    .retry, const "5", .save, .assign true 0 0 (some 2), .assign false 1 0 (some 2)]

/-- **Nor below a variable that is only recorded.** No reader reads a variable but the 0. Use the
number 1 again for a new variable, store that for good, and the retry gives it an old content of
another. When the alternative is cut, the record serves nobody, and every program may use the number
again (`frontier_runs_alike`). -/
theorem frontier_recorded :
    let c := after {} recordedOnly
    let cut := after {} (recordedOnly ++ [.cut 1])
    let later := [.fresh, .assign false 1 0 (some 3), .retry, .arg 1 0, .look 3]
    StoresSettled {} (recordedOnly ++ later) ∧ c.next = 2 ∧
    (∀ a ∈ readers c, ∀ v, Reads a.1 (.var v) → v < 1) ∧
    outs c later = [.ok, .ok, .ok, .ok, .free] ∧
    outs {c with next := 1} later = [.ok, .ok, .ok, .ok, .term "0" 0] ∧
    ∀ ops, StoresSettled {} (recordedOnly ++ [.cut 1] ++ ops) →
      outs cut ops = outs {cut with next := 1} ops := by
  have constant : (Ref.located "5" []).Within (· < 1) (· < 1) := .located nofun
  have regs : ∀ r ∈ (after {} recordedOnly).regs, r.Within (· < 1) (· < 1) :=
    List.forall_mem_cons.2 ⟨.var Nat.zero_lt_one, List.forall_mem_cons.2
      ⟨.located fun v mem => by cases List.mem_singleton.1 mem; exact ⟨by decide, by decide⟩,
        List.forall_mem_singleton.2 constant⟩⟩
  have closed : ∀ σ : ℕ → Option (Ref String), σ 0 = some (.located "5" []) →
      ∀ v r, v < 1 → σ v = some r → r.Within (· < 1) (· < 1) := fun σ zero v r lt found => by
    obtain rfl := Nat.lt_one_iff.1 lt
    exact Option.some.inj (zero.symm.trans found) ▸ constant
  have reads : ∀ d : State String, d.regs = (after {} recordedOnly).regs → (∀ k, d.kept k = none) →
      d.heap.store 0 = some (.located "5" []) → ∀ v, Reads d (.var v) → v < 1 := by
    rintro d same kept zero v (⟨r, mem, reaches⟩ | ⟨k, r, found, _⟩)
    · cases reaches.within (closed _ zero) (regs r (same ▸ mem)) with
      | var lt => exact lt
    · rw [kept] at found; cases found
  have nobody (e : Choice String) : e ∉ (after {} (recordedOnly ++ [.cut 1])).live :=
    List.not_mem_nil
  exact ⟨storesSettled_of_settles (n := 9) rfl, rfl, List.forall_mem_cons.2 ⟨reads _ rfl
      (fun _ => rfl) rfl, List.forall_mem_singleton.2 (reads _ rfl (fun _ => rfl) rfl)⟩, rfl, rfl,
    fun ops settled => frontier_runs_alike _ ops 1 settled (List.forall_mem_cons.2 ⟨reads _ rfl
      (fun _ => rfl) rfl, List.forall_mem_map.2 fun e mem => (nobody e mem).elim⟩)
      fun e mem => (nobody e mem).elim⟩

/-! ## The machine -/

/-- To see that the machine binds the newer variable to the older all the time, run the program. -/
theorem machine_downward {m : Machine F} {ops : List (Op F)}
    (ok : everyFrom Machine.step (fun m => downward m.toState) m ops = true) :
    ∀ first op rest, ops = first ++ op :: rest → NewerToOlder (m.after first).toState op :=
  of_everyFrom (P := fun m => NewerToOlder m.toState) (fun m => newerToOlder_of_downward m.toState) ok

/-- Then following ends. -/
theorem machine_followingEnds_of_downward {rule : Rule F} {ops : List (Op F)}
    (ok : everyFrom Machine.step (fun m => downward m.toState) {rule := rule} ops = true) :
    Machine.FollowingEnds {rule := rule} ops :=
  machine_followingEnds_of_newerToOlder ops (machine_downward ok)

/-- **What the numbers save.** Without an alternative the machine records nothing, where the model has
a record. A branch that does not raise the bar gives its variables back when it fails
(`Machine.next_after_branch`), where the model keeps them. One that raises it does not. -/
theorem machine_saves :
    let assigned := count0 ++ [const "1", .assign true 1 0 (some 2)]
    let m : Machine String := Machine.after {} count0
    ((after {} assigned).heap.log.length = 1 ∧ (Machine.after {} assigned).heap.log = []) ∧
    ((after {} (count0 ++ (.save :: dropped ++ [.retry]))).next = 2 ∧
      (m.after (.save :: dropped ++ [.retry])).next = m.next) ∧
    (m.after [.save, .build true "f" [none], .assign false 1 0 (some 2), .retry]).next =
      m.next + 1 := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, ?_⟩, rfl⟩
  have checked := of_everyFrom (next := Machine.step) (s := Machine.after {} (count0 ++ [.save]))
    (check := fun d op => decide (0 < d.live.length ∧ d.raises op = false))
    (P := fun d op => 0 < d.live.length ∧ d.raises op = false) (fun _ _ => of_decide_eq_true)
    (ops := dropped ++ [.retry]) rfl
  refine Machine.next_after_branch (Machine.Bounded.empty.toNested.after count0) dropped
    (fun first last split => ?_) rfl fun first op rest split => ?_
  · cases last with
    | nil => exact (checked first .retry [] (by rw [split, List.append_nil])).1
    | cons op last =>
      exact (checked first op (last ++ [.retry]) (by rw [split, List.append_assoc]; rfl)).1
  · exact (checked first op (rest ++ [.retry]) (by rw [split, List.append_assoc]; rfl)).2

/-- `A = f(0), ( nb_linkarg(1,A,count(0)), arg(1,A,B), setarg(1,B,1), fail ; … )`. -/
def storedLocation : List (Op String) :=
  [const "0", .build true "f" [some 0], .save, .build true "count" [some 0],
    .assign false 1 0 (some 2), .arg 1 0, const "1", .assign true 3 0 (some 4)]

/-- **What is stored for good raises the bar.** At the save the frontier is 1. In `storedLocation`
the location 1 lies above it, and gets a record because the bar is 2. After `storedNew` the frontier
stays above the variable that `A` leads to. With the bar at 0 both would go wrong. A constant that
is stored for good raises nothing, and neither does an assignment that fails. -/
theorem bar_raised :
    let low (m : Machine String) : Machine String := {m with bar := 0}
    let count : Machine String := Machine.after {} (count0 ++ [.save])
    let later := [.retry, .arg 1 0, .arg 2 0, .look 3]
    let fresh := [.retry, .fresh, .arg 1 0, .arg 3 0, .same 2 4]
    (count.after [const "5", .assign false 1 0 (some 2)]).bar = 0 ∧
    (count.after [.fresh, .assign false 1 1 (some 2)]).bar = 0 ∧
    (Machine.after {} storedLocation).own = [1] ∧ (Machine.after {} storedLocation).bar = 2 ∧
    (Machine.after {} storedLocation).outs later = [.ok, .ok, .ok, .term "0" 0] ∧
    ((low (Machine.after {} (storedLocation.take 5))).after (storedLocation.drop 5)).outs later =
      [.ok, .ok, .ok, .term "1" 0] ∧
    (count.after (dropped.drop 2 ++ [.assign false 1 0 (some 3)])).outs fresh =
      [.ok, .ok, .ok, .ok, .no] ∧
    (low (count.after (dropped.drop 2 ++ [.assign false 1 0 (some 3)]))).outs fresh =
      [.ok, .ok, .ok, .ok, .ok] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `( new(_), nb_linkval(k,g(_)), fail ; true )`. -/
def keptAbove : List (Op String) := [.save, .fresh, .build true "g" [none], .put 0 2, .retry]

open Mettapedia.Machines.CellHeapPacking (rank rank_mono retained_rank_lt_of_lt) in
/-- **What the bar holds up, a collection takes down.** The store raised the bar, so the machine has
two variables after the retry. Only the argument of `g` is read. The collection that such a machine
always has (`Machine.Bounded.exists_compact`) leaves this one, and lowers the bar. Every program goes
on as in the model. -/
theorem bar_comes_down :
    let m : Machine String := Machine.after {} keptAbove
    (m.next = 2 ∧ m.bar = 2) ∧ ∃ m' : Machine String, m'.next ≤ 1 ∧ m'.bar ≤ 1 ∧
      ∀ ops, StoresSettled {} (keptAbove ++ ops) → m'.outs ops = outs (after {} keptAbove) ops := by
  intro m
  have settled : StoresSettled {} keptAbove := storesSettled_of_settles (n := 9) rfl
  obtain ⟨collecting, bounded⟩ := (Machine.Run.of_run {} keptAbove []).collecting .empty .empty settled
  have reads (v : ℕ) (read : Reads m.toState (.var v)) : v = 1 := by
    rcases read with ⟨r, mem, _⟩ | ⟨_ | k, r, found, reaches⟩
    · cases mem
    · obtain rfl : .located "g" [1] = r := Option.some.inj found
      cases reaches.within (reads := (· = 1)) (assigns := (· = 1))
        (fun w r at_w found => by subst at_w; cases found)
        (.located fun w mem => ⟨List.mem_singleton.1 mem, List.mem_singleton.1 mem⟩) with
      | var eq => exact eq
    · cases found
  obtain ⟨retained, keeps, back, collected, read, _⟩ :=
    bounded.exists_compact (collecting.runs_alike .empty settled).2.1 Ref.var
  have card : retained.card ≤ 1 := (Finset.card_le_card (t := {1}) fun v mem => by
    obtain ⟨a, reader, read⟩ := read v mem
    obtain rfl := List.mem_singleton.1 reader
    exact Finset.mem_singleton.2 (reads v read)).trans_eq (Finset.card_singleton 1)
  refine ⟨⟨rfl, rfl⟩, m.moved (m.compact keeps (rank retained) back retained.card) (rank retained),
    card, (Finset.card_filter_le ..).trans card, fun ops settled => ?_⟩
  have last := Machine.Run.of_run (m.moved (m.compact keeps (rank retained) back retained.card)
    (rank retained)) ops []
  rw [List.append_nil] at last
  have run := (Machine.Run.of_run {} keptAbove ops).trans (.collect collected
    (fun _ _ => rank_mono retained) (fun _ _ => retained_rank_lt_of_lt) (Finset.card_filter_le ..)
    last)
  exact List.append_cancel_left ((machine_runs_alike _ _ _ settled run).trans (outs_append ..))

/-- `A = f(0), ( T = g(X), X = 1, nb_linkarg(1,A,T), fail ; true )`. -/
def linkedNew : List (Op String) :=
  [const "0", .build true "f" [some 0], .save, .build true "g" [none], const "1", .bind 2 4,
    .assign false 1 0 (some 3), .retry]

/-- **`machine_outs` needs the region.** What is stored here for good is not settled. The model has
a record of the binding of `X`, and the retry frees it; the machine has none, because `X` is newer
than the alternative. (SWI-Prolog has none either, and leaves `f(g(1))`.) -/
theorem region_needed :
    let later := [.arg 1 0, .arg 2 0, .look 3]
    outs {} (linkedNew ++ later) = List.replicate 10 .ok ++ [.free] ∧
    Machine.outs {} (linkedNew ++ later) = List.replicate 10 .ok ++ [.term "1" 0] ∧
    ¬ StoresSettled {} linkedNew := by
  have apart : Machine.outs {} (linkedNew ++ [.arg 1 0, .arg 2 0, .look 3]) ≠
      outs {} (linkedNew ++ [.arg 1 0, .arg 2 0, .look 3]) := by decide
  exact ⟨rfl, rfl, fun settled => apart (machine_outs _ (settled.append
    (storesSettled_of_none (by simp [Op.stores]) _)))⟩

/-- **The tests that were made at the save serve the machine too**, if they met no location, whatever
its rule (`machine_saved_tests`). One that met a location need not (`stale_inside`). -/
theorem machine_tests (rule : Rule String) :
    let failed := called ++ (.save :: branch ++ [.retry])
    (Machine.after {rule := rule} failed).outs testOutside = outs (after {} called) testOutside ∧
    (Machine.after {} failed).outs testInside ≠ outs (after {} called) testInside :=
  ⟨machine_saved_tests called branch testOutside (storesSettled_of_settles (n := 9) rfl)
    (stays_of_along ⟨List.suffix_refl _, List.suffix_refl _, List.suffix_refl _⟩) rfl
    stale_inside.2.2.2.2.1, by decide⟩

/-- **Two things hold outside the region too, whatever the rule.** After `linkedNew` the computation
reads the variable that the failed branch made, and its number is not used again
(`machine_reads_allocated`). And following ends for every reader (`machine_following_ends`). -/
theorem outside_the_region (rule : Rule String) :
    let m : Machine String := Machine.after {rule := rule} linkedNew
    1 < m.next ∧ ∀ a ∈ readers m.toState, ∀ r, ∃ l t, Leads a.1.heap.store r l t := by
  intro m
  have read : Reads m.toState (.var 1) := .inl ⟨.located "f" [0], .tail _ (.head _),
    .cell (.head _) (.bound (r := .located "g" [1]) rfl (.cell (.head _) .here))⟩
  refine ⟨?_, machine_following_ends linkedNew (machine_downward rfl)⟩
  cases (machine_reads_allocated linkedNew).1 _ read with
  | var lt => exact lt

/-! ## What a value keeps that is stored for good -/

/-- **A value that is stored for good keeps the bindings that have no record.** This is the
translator of `linked_outside`:
`( L = [a|T], T = [], nb_linkval(k,clause(L,_)), fail ; nb_getval(k,C), arg(1,C,L), arg(2,L,X) )`
gives `X = []` in the machine and in SWI-Prolog, because `T` is newer than the alternative, and
nothing was stored for good before it was bound. The model has a record of the binding, and frees
`T`. -/
theorem stored_list :
    let ops := parsed ++ [.put 0 5, .retry, .get 0, .arg 0 0, .arg 1 1, .look 2]
    Machine.outs {} ops = List.replicate 12 .ok ++ [.term "[]" 0] ∧
    outs {} ops = List.replicate 12 .ok ++ [.free] ∧
    (Machine.after {} (parsed ++ [.put 0 5, .retry])).heap.store 0 =
      (Machine.after {} parsed).heap.store 0 := by
  have newest : (Machine.after {} parsed).newest 0 = 0 := rfl
  have run := raised_keeps_content (m := Machine.after {} parsed) (op := .put 0 5) (v := 0)
    (e := ⟨0, []⟩) (older := []) (Machine.Allocated.empty.after parsed).toNested rfl
    (show 0 < 2 by decide) [] (fun first last split => ?_) rfl
    (fun record mem => machine_unrecorded parsed (by simp [parsed]) newest.le record
      (List.mem_of_mem_drop mem)) fun first op last split => ?_
  · exact ⟨rfl, rfl, run⟩
  · rcases List.singleton_eq_append_iff.1 split with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact .head _
  · rcases List.singleton_eq_append_iff.1 split with ⟨rfl, same⟩ | ⟨_, none⟩
    · cases same; exact nofun
    · cases none

/-- **So it is after a cut, if the variable was newer than what stood when it was bound**
(`Machine.unrecorded_of_newer`). In
`( T = f(X), ( true -> true ; true ), X = 1, nb_linkval(k,T), fail ; nb_getval(k,K), arg(1,K,Y) )`
the inner alternative has gone before `X = 1`. The binding has no record, and `Y` is `1`. -/
theorem bound_after_cut :
    let before := [.save, .fresh, .build true "f" [some 0], .save, .cut 1, const "1", .bind 0 2]
    Machine.outs {} (before ++ [.put 0 1, .retry, .get 0, .arg 0 0, .look 1]) =
      List.replicate 11 .ok ++ [.term "1" 0] ∧
    (Machine.after {} (before ++ [.put 0 1, .retry])).heap.store 0 =
      (Machine.after {} before).heap.store 0 := by
  intro before
  have newer := of_everyFrom (next := Machine.step) (s := ({} : Machine String)) (ops := before)
    (P := fun m op => written m.toState op = some (0, true) → m.newest 0 ≤ 0)
    (check := fun m op => decide (written m.toState op = some (0, true) → m.newest 0 ≤ 0))
    (fun _ _ => of_decide_eq_true) rfl
  refine ⟨rfl, raised_keeps_content (m := Machine.after {} before) (op := .put 0 1) (v := 0)
    (e := ⟨0, []⟩) (older := []) (Machine.Allocated.empty.after before).toNested rfl
    (show 0 < 2 by decide) [] (fun first last split => ?_) rfl
    (Machine.unrecorded_of_newer {} before newer) fun first op last split => ?_⟩
  · rcases List.singleton_eq_append_iff.1 split with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact .head _
  · rcases List.singleton_eq_append_iff.1 split with ⟨rfl, same⟩ | ⟨_, none⟩
    · cases same; exact nofun
    · cases none

/-- **The hypotheses of `raised_keeps_content` are needed.** In each of these programs the retry
gives a variable another content than it had at the store.
* `older`: `X` is older than the alternative, so `X = 1` has a record.
* `cut`: `X = 1` was made under an alternative that is cut before the store. `X` is newer than every
  alternative there, and still the binding has a record.
* `assigned`: another number is assigned for good after the store.
* `again`: the alternative is retried, `X = 1` is bound where none is open, and the same state is
  saved again. The alternative at the end is equal to the one at the store, but it did not stay.
* `nested`: after `X = 1` a second alternative is saved, and the retry takes that one.
* `constant`: what is stored is the constant that `X` is bound to then. It does not raise the bar.
* `later`: the variable 1 is not there at the store.

A binding also gets a record if something else was stored for good between the variable and it
(`naming_shows`). -/
theorem keeps_stored_hypotheses :
    let zero : Ref String := .located "0" []
    let one : Ref String := .located "1" []
    let content (v : ℕ) (ops : List (Op String)) := (Machine.after {} ops).heap.store v
    let older := [.fresh, .save, .build true "f" [some 0], const "1", .bind 0 2]
    let cut := [.save, .fresh, .build true "f" [some 0], .save, const "1", .bind 0 2, .cut 1]
    let assigned := [.save, const "0", .build true "f" [some 0]]
    let another := [.put 0 1, const "1", .assign false 1 0 (some 2), .retry]
    let early := [.fresh, const "1", .build false "f" [some 0], .save]
    let late := [.save, .fresh, const "1", .build false "f" [some 0]]
    (content 0 older = some one ∧ content 0 (older ++ [.put 0 1, .retry]) = none) ∧
    ((Machine.after {} cut).newest 0 = 0 ∧ content 0 cut = some one ∧
      content 0 (cut ++ [.put 0 1, .retry]) = none) ∧
    (content 0 assigned = some zero ∧ content 0 (assigned ++ another) = some one) ∧
    (content 0 early = none ∧
      (Machine.after {} (early ++ [.put 0 2, .retry, .bind 0 1, .save])).live =
        (Machine.after {} early).live ∧
      content 0 (early ++ [.put 0 2, .retry, .bind 0 1, .save, .retry]) = some one) ∧
    (content 0 late = none ∧ content 0 (late ++ [.put 0 2, .bind 0 1, .save, .retry]) = some one) ∧
    (Machine.raises (Machine.after {} late) (.put 0 1) = false ∧
      content 0 (late ++ [.put 0 1, .bind 0 1, .retry]) = some one) ∧
    ((Machine.after {} late).next = 1 ∧ content 1 late = none ∧
      content 1 (late ++ [.put 0 2, .fresh, .bind 3 1, .retry]) = some one) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-! ## What raises the bar in Prolog -/

/-- Only constants pass, all of them. -/
def constants : Rule F := .byFunctor (fun _ _ => true) false

/-- **The rule of SWI-Prolog.** The constants that `small` allows may be stored for good, atoms and
small integers, and a free variable may as an argument that is no older. The ball of an exception
goes to the place `ball`, where only `atom` may pass. An `nb_linkval/2` of the very term that the name
holds does nothing there, so it is no operation here. -/
def prolog (atom small : F → Bool) (ball : ℕ) : Rule F := .byFunctor (fun op => match op with
  | .put k _ => if k = ball then atom else small
  | _ => small) true

/-- `prolog` with the atom `a`, the small integer `0`, and the ball at the place 9. -/
def swi : Rule String := prolog (· == "a") (fun f => f == "a" || f == "0") 9

/-- What `Y` is at the end of `( T = f(V), S = g(a), …, V = a, nb_linkval(k,T), fail ;
nb_getval(k,T), arg(1,T,Y) )`, with `between` in place of the dots. The variables `W` and `Z` are
made there too, in the order `V`, `W`, the argument of `S`, `Z`. If `between` raises the bar, `V = a`
gets a record, and `Y` is free. If not, `Y` is `a`. -/
def boundAfter (rule : Rule String) (between : List (Op String)) : Option (Out String) :=
  (Machine.outs {rule := rule} ([.save, .fresh, .build false "f" [some 0], .fresh,
    .build false "a" [], .build true "g" [some 3], .fresh] ++ between ++
      [.bind 0 3, .put 0 1, .retry, .get 0, .arg 0 0, .look 1])).getLast?

/-- **A free variable that becomes an argument for good**, `nb_linkarg(1,S,W)`. SWI-Prolog lets it
pass, and `Y` is `a`. Under a rule that lets only terms without variables pass the bar goes up. -/
theorem free_argument_first :
    let linked := [.assign false 4 0 (some 2)]
    boundAfter swi linked = some (.term "a" 0) ∧ boundAfter {} linked = some .free ∧
    boundAfter constants linked = some .free ∧ boundAfter constants [] = some (.term "a" 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The variable `Z` is newer than the argument of `S`.** An argument that refers to it raises the
bar under this rule too. In Prolog `nb_linkarg(1,S,Z)` makes the newer refer to the older. These are
two operations: the argument is free again, for good, and `Z` is bound to it. The bar stays. -/
theorem newer_argument :
    boundAfter swi [.assign false 4 0 (some 5)] = some .free ∧
    boundAfter swi [.assign false 4 0 none, .arg 4 0, .bind 5 6] = some (.term "a" 0) :=
  ⟨rfl, rfl⟩

/-- **The integer `0` raises the bar when it is thrown**, and not when it goes into a global
variable. An atom raises it in neither. -/
theorem ball_counts :
    boundAfter swi [.build false "0" [], .put 9 6] = some .free ∧
    boundAfter swi [.build false "0" [], .put 8 6] = some (.term "a" 0) ∧
    boundAfter swi [.put 9 3] = some (.term "a" 0) := ⟨rfl, rfl, rfl⟩

/-- **A string raises it**, though it has no arguments, and a free variable in a global variable
does. -/
theorem string_between :
    boundAfter swi [.build false "a string" [], .put 8 6] = some .free ∧
    boundAfter constants [.build false "a string" [], .put 8 6] = some (.term "a" 0) ∧
    boundAfter swi [.put 8 2] = some .free := ⟨rfl, rfl, rfl⟩

/-! ## Locations show in the machine -/

/-- `( T = f(X), nb_linkval(j,g(a)), X = a, nb_linkval(k,T), fail ; nb_getval(k,T), arg(1,T,Y) )`.
The argument of `g` has a location or not. -/
def storedBetween (named : Bool) : List (Op String) :=
  [.save, .fresh, const "a", .build named "g" [some 1], .build true "f" [some 0], .put 0 2,
    .bind 0 1, .put 1 3, .retry, .get 1, .arg 0 0, .look 1]

/-- **Outside the region the machine can show which terms have locations.** With a location in
`g(a)` the store raises the bar, and `X = a` gets a record. Without one it does not. Nothing is
assigned here, and following ends, so the model gives the same for both
(`names_only_where_needed`). -/
theorem naming_shows :
    Machine.outs {} (storedBetween true) = List.replicate 11 .ok ++ [.free] ∧
    Machine.outs {} (storedBetween false) = List.replicate 11 .ok ++ [.term "a" 0] ∧
    outs {} (storedBetween true) = List.replicate 11 .ok ++ [.free] ∧
    outs {} (storedBetween false) = List.replicate 11 .ok ++ [.free] ∧
    Machine.raised {} (storedBetween true) ≠ Machine.raised {} (storedBetween false) :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- **Under a rule that goes by the functor it does not show**: `g(a)` raises the bar in both. This
is what SWI-Prolog answers. -/
theorem naming_hidden :
    let start : Machine String := {rule := swi}
    start.outs (storedBetween false) = start.outs (storedBetween true) ∧
    start.outs (storedBetween false) = List.replicate 11 .ok ++ [.free] :=
  ⟨machine_hides_locations _ _ (storedBetween false) (machine_followingEnds_of_downward rfl)
    (by decide), rfl⟩

/-- A rule that lets constants pass, but only if they were built without locations. -/
def sharedOnly : Rule String where
  exempt _ r := match r with
    | .shared _ args => args.isEmpty
    | _ => false

/-- **It is not enough that only constants pass.** Under this rule the constant `b` raises the bar
when it was built with locations, though it has none, and not when it was built without. So the
binding of `V` shows which it was. The other two conditions of `machine_hides_locations` hold. -/
theorem rule_by_locations :
    let start : Machine String := {rule := sharedOnly}
    let stored (named : Bool) : List (Op String) :=
      [.save, .fresh, .build named "f" [some 0], .build named "b" [], .put 1 2, .build named "a" [],
        .bind 0 3, .put 0 1, .retry, .get 0, .arg 0 0, .look 1]
    start.FollowingEnds (stored false) ∧ Out.unnamed ∉ start.outs (stored false) ∧
    (stored false).map (Op.name fun _ => true) = stored true ∧
    start.outs (stored false) = List.replicate 11 .ok ++ [.term "a" 0] ∧
    start.outs (stored true) = List.replicate 11 .ok ++ [.free] :=
  ⟨machine_followingEnds_of_downward rfl, by decide, rfl, rfl, rfl⟩

/-- **Nor does it show where the bar goes up at the same operations**, also outside the region. In
`linkedOpen` the store of `f(X)` raises the bar, whether `f` has a location or `X` stands there
itself. The machine keeps `X = a`, and the model does not. -/
theorem naming_hidden_by_bar :
    Machine.outs {} (linkedOpen false) = Machine.outs {} (linkedOpen true) ∧
    Machine.outs {} (linkedOpen false) = List.replicate 9 .ok ++ [.term "a" 0] ∧
    outs {} (linkedOpen false) = List.replicate 9 .ok ++ [.free] :=
  ⟨machine_names_only_where_needed (linkedOpen false) (machine_followingEnds_of_downward rfl)
    (by decide) rfl, rfl, rfl⟩

/-- **The other hypotheses are needed too**, for every machine. An assignment that meets an argument
without a location tells that it has none. And in a cycle of variables following stops at one that
depends on how many there are (`askCyclic`). -/
theorem machine_naming_hypotheses :
    let start : Machine String := {rule := constants}
    (let assigned := [const "0", .build false "count" [some 0], .assign false 1 0 none]
     start.FollowingEnds assigned ∧ start.outs assigned = [.ok, .ok, .unnamed] ∧
      start.outs (assigned.map (Op.name fun _ => true)) = [.ok, .ok, .ok]) ∧
    ¬ start.FollowingEnds askCyclic ∧ Out.unnamed ∉ start.outs askCyclic ∧
      start.outs askCyclic ≠ start.outs (askCyclic.map (Op.name fun _ => true)) := by
  intro start
  have named : Out.unnamed ∉ start.outs askCyclic := by decide
  have apart : start.outs askCyclic ≠ start.outs (askCyclic.map (Op.name fun _ => true)) := by
    decide
  exact ⟨⟨machine_followingEnds_of_downward rfl, rfl, rfl⟩,
    fun ends => apart (machine_hides_locations _ _ askCyclic ends named), named, apart⟩

/-! ## A loop that counts -/

/-- `A = count(0), ( between(1,n,K), …, nb_setarg(1,A,T), fail ; … )`. Each turn makes `width` new
variables, from register 2 on, and then the number `K`; `build` may make `T` from them, and register
`x` holds it. -/
def loop (width : ℕ) (build : List (Op Symbol)) (x n : ℕ) : List (Op Symbol) :=
  [const (.num 0), .build true .count [some 0], .save] ++ (List.range n).flatMap fun k =>
    .save :: (List.replicate width .fresh ++ const (.num (k + 1)) :: build ++
      [.assign false 1 0 (some x), .retry])

/-- **Ten turns with five new variables each.** The model has 51 variables after them. The machine
has one, when each turn stores the number `K` or a term `count(K)`: the bar stays where it was. When
it stores `count(X)` with a new variable, the bar goes with the frontier, and nothing comes back
without a collection. When only constants may pass, `count(K)` keeps them all too. When nothing may,
even the number does. -/
theorem counting_ten :
    let numbers := loop 5 [] 7 10
    let terms := loop 5 [.build false .count [some 7]] 8 10
    let news := loop 5 [.build false .count [some 2]] 8 10
    ((after {} numbers).next = 51 ∧ (Machine.after {} numbers).next = 1) ∧
    ((after {} terms).next = 51 ∧ (Machine.after {} terms).next = 1) ∧
    ((after {} news).next = 51 ∧ (Machine.after {} news).next = 51) ∧
    ((Machine.after {rule := constants} numbers).next = 1 ∧
      (Machine.after {rule := constants} terms).next = 51) ∧
    (Machine.after {rule := {exempt := fun _ _ => false}} numbers).next = 51 ∧
    Machine.outs (Machine.after {} numbers) [.arg 1 0, .look 2] = [.ok, .term (.num 10) 0] ∧
    Machine.outs (Machine.after {} terms) [.arg 1 0, .look 2, .arg 2 0, .look 3] =
      [.ok, .term .count 1, .ok, .term (.num 10) 0] := by
  decide +kernel

/-! ## The counter that is assigned under an open alternative -/

/-- The machine with the counter `count(n)` at the variable 0. The one alternative was saved with
the frontier at 1. -/
def counterMachine (n : ℕ) (old : List ℕ) : Machine Symbol :=
  {counterState 1 0 n n old with own := [1], bar := 0}

/-- A branch that only makes a variable leaves the machine as it was. -/
theorem machine_drop (m : Machine F) (free : m.heap.store m.next = none) (bar : m.bar ≤ m.next) :
    m.after [.save, .fresh, .retry] = m := by
  show ({after m.toState [.save, .fresh, .retry] with
    next := max m.next m.bar, own := m.own, bar := m.bar, rule := m.rule} : Machine F) = m
  rw [after_drop _ free, Nat.max_eq_left bar]

/-- A turn makes one record and leaves no variable. -/
theorem machine_turn (n : ℕ) (old : List ℕ) :
    (counterMachine n old).after (turn n) = counterMachine (n + 1) (old ++ [n]) := by
  rw [turn, Machine.after_append, machine_drop _ (counterState_free n n old Nat.zero_lt_one)
    (Nat.zero_le _)]
  exact congrArg (fun c : State Symbol => ({c with own := [1], bar := 0} : Machine Symbol))
    (after_count n old Nat.zero_lt_one)

/-- **The machine frees the variables of the failed branches by itself**: after `n` turns it has one
variable, where the model has `n + 2`, and the records of the counter. -/
theorem machine_turns (n : ℕ) :
    Machine.after {} (start ++ turns n) = counterMachine n (List.range n) := by
  induction n with
  | zero =>
    rw [show start ++ turns 0 = [.save, .fresh, .retry] ++
      [const (.num 0), .build true .count [some 0], .save] from rfl, Machine.after_append,
      machine_drop _ rfl (Nat.le_refl 0)]
    rfl
  | succ n ih =>
    rw [turns, ← List.append_assoc, Machine.after_append, ih, machine_turn, List.range_succ]

/-- **The machine collected after every turn.** It is a run with collections, so it gives the
outputs of the model without them. A turn leads from one variable and one record to one variable and
two records, and the collection takes the newer record away. (There are more registers after each
turn, because only a retry gives a register back.) -/
theorem collected_every_turn (n : ℕ) :
    let ops := start ++ turns (n + 1)
    Machine.Run {} ops (outs {} ops) (counterMachine (n + 1) [0]) [] ∧
    (counterMachine (n + 1) [0]).after (turn (n + 1)) = counterMachine (n + 2) [0, n + 1] := by
  refine ⟨?_, machine_turn (n + 1) [0]⟩
  suffices ∀ rest, ∃ out,
      Machine.Run {} (start ++ turns (n + 1) ++ rest) out (counterMachine (n + 1) [0]) rest by
    obtain ⟨out, run⟩ := this []
    rw [List.append_nil] at run
    exact machine_runs_alike _ out _ (storesSettled_of_none (stores_turns _) _) run ▸ run
  induction n with
  | zero => exact fun rest => ⟨_, machine_turns 1 ▸ Machine.Run.of_run {} (start ++ turns 1) rest⟩
  | succ n ih =>
    intro rest
    obtain ⟨out, run⟩ := ih (turn (n + 1) ++ rest)
    have turned := Machine.Run.of_run (counterMachine (n + 1) [0]) (turn (n + 1)) rest
    rw [machine_turn] at turned
    have collect : Machine.Run (counterMachine (n + 2) [0, n + 1]) rest []
        (counterMachine (n + 2) [0]) rest :=
      .collect (boundary := id) (collected_counter 1 0 (n + 2) (n + 2) 0 [n + 1] Ref.var)
        monotone_id (fun v b stay lt => Nat.lt_of_le_of_lt (Nat.zero_le v) lt) (Nat.le_refl 1) .done
    have next := run.trans (turned.trans collect)
    rw [← List.append_assoc, List.append_assoc start] at next
    exact ⟨_, next⟩

end Mettapedia.Machines.AssignableArguments.Controls
