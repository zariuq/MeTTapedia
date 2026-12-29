module

public import Mettapedia.Machines.EventPump

/-!
# Ordered selection, repeated observations and independent receives

A peek returns the first payload accepted by a fixed test. A take also
removes its occurrence. These observations need different information.
A search that has exhausted a prefix can read just an appended suffix
if its test remains fixed. For an effectful matcher that changes its
own test this premise needs separate justification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SelectiveReceive

universe u v

section Lists

variable {α : Type u}

theorem suffix_after_miss (xs ys : List α) (test : α → Bool)
    (miss : xs.find? test = none) :
    (xs ++ ys).find? test = ys.find? test := by
  rw [List.find?_append, miss]
  rfl

/-- Exact condition for resuming at the old end of a queue, allowing
withdrawal of arbitrary occurrences and changes to the test. Each old
occurrence kept by the new queue must still rule out a hit. -/
theorem resume_iff {previous retained : List α} {oldTest : α → Bool}
    (miss : previous.find? oldTest = none) (withdrawals : retained.Sublist previous)
    (test : α → Bool) :
    (∀ tail : List α, (retained ++ tail).find? test = tail.find? test) ↔
      ∀ a ∈ retained, test a = true → oldTest a = true := by
  constructor
  · intro resume
    have still : retained.find? test = none := by simpa using resume []
    exact fun a ha hat => (List.find?_eq_none.mp still a ha hat).elim
  · intro stable tail
    apply suffix_after_miss
    exact List.find?_eq_none.mpr fun a ha hat =>
      List.find?_eq_none.mp miss a (withdrawals.subset ha) (stable a ha hat)

/-- The old test need only dominate the new one on the retained prefix. -/
theorem resume_after_withdrawals {xs ys : List α} {test : α → Bool}
    (miss : xs.find? test = none) (withdrawals : ys.Sublist xs)
    (tail : List α) : (ys ++ tail).find? test = tail.find? test :=
  (resume_iff miss withdrawals test).mpr (fun _ _ h => h) tail

theorem widening_can_reveal_older_message :
    [1].find? (fun n : Nat => n == 2) = none ∧
    ([1] ++ [2]).find? (fun n : Nat => 0 < n) ≠ [2].find? (fun n : Nat => 0 < n) := by
  decide

theorem hit_survives_filter (xs : List α) (test keep : α → Bool) (x : α)
    (hit : xs.find? test = some x) :
    (xs.filter keep).find? test = some x ↔ keep x = true := by
  constructor
  · intro retained
    exact (List.mem_filter.mp (List.mem_of_find?_eq_some retained)).2
  · intro retained
    obtain ⟨ok, before, after, rfl, skip⟩ := List.find?_eq_some_iff_append.mp hit
    refine List.find?_eq_some_iff_append.mpr
      ⟨ok, before.filter keep, after.filter keep, ?_, ?_⟩
    · simp [List.filter_append, retained]
    · exact fun a h => skip a (List.mem_filter.mp h).1

/-- A prefilter preserves all first-match observations precisely when
it retains every possible witness. Keys need only refute a match. -/
theorem prefilter_iff (test keep : α → Bool) :
    (∀ xs : List α, (xs.filter keep).find? test = xs.find? test) ↔
      ∀ x, test x = true → keep x = true := by
  constructor
  · intro same x matched
    apply (hit_survives_filter [x] test keep x (by simp [matched])).mp
    rw [same]
    simp [matched]
  · intro safe xs
    cases h : xs.find? test with
    | none =>
      exact List.find?_eq_none.mpr fun x hx =>
        List.find?_eq_none.mp h x (List.mem_filter.mp hx).1
    | some x =>
      exact (hit_survives_filter xs test keep x h).mpr
        (safe x (List.find?_eq_some_iff_append.mp h).1)

/-- Select the earlier of two proposed witnesses. -/
def earlier (stamp : α → Nat) : Option α → Option α → Option α
  | none, b => b
  | a, none => a
  | some a, some b => if stamp a ≤ stamp b then some a else some b

/-- Two ordered views can independently find their first witnesses.
The older witness is the first in the disjunction. No disjointness
hypothesis is needed. -/
theorem first_union (stamp : α → Nat) (a b : α → Bool) (xs : List α)
    (sorted : xs.Pairwise (fun i j => stamp i < stamp j)) :
    earlier stamp (xs.find? a) (xs.find? b) = xs.find? (fun x => a x || b x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp sorted
    cases ha : a x <;> cases hb : b x
    · simpa only [List.find?_cons, ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        using ih rest
    · cases h : xs.find? a with
      | none => simp [ha, hb, h, earlier]
      | some y =>
        have lt := before y (List.mem_of_find?_eq_some h)
        simp [ha, hb, h, earlier, Nat.not_le.mpr lt]
    · cases h : xs.find? b with
      | none => simp [ha, hb, h, earlier]
      | some y =>
        have lt := before y (List.mem_of_find?_eq_some h)
        simp [ha, hb, h, earlier, Nat.le_of_lt lt]
    · simp [ha, hb, earlier]

/-- At each cursor, merge the matching-key and unclassified streams.
Any refinement, including checks whose keys collide, is performed on
the actual payload. -/
theorem classified_receive {κ : Type v} [DecidableEq κ]
    (stamp : α → Nat) (key : α → Option κ) (want : κ) (test : α → Bool)
    (sound : ∀ x, test x = true → key x = some want ∨ key x = none)
    (xs : List α) (sorted : xs.Pairwise (fun i j => stamp i < stamp j)) :
    earlier stamp
      ((xs.filter fun x => decide (key x = some want)).find? test)
      ((xs.filter fun x => decide (key x = none)).find? test) =
      xs.find? test := by
  rw [List.find?_filter, List.find?_filter, first_union stamp _ _ xs sorted]
  apply congrArg (fun p => xs.find? p)
  funext x
  cases h : test x with
  | false => simp
  | true =>
    rcases sound x h with rigid | unknown
    · simp [rigid]
    · simp [unknown]

theorem exact_first_can_skip_an_older_wildcard :
    let xs : List (Nat × Option Nat) := [(1, none), (2, some 4)]
    xs.find? (fun x => x.2 == some 4) ≠ xs.find? (fun _ => true) := by decide

variable [DecidableEq α]

/-- Every single selective peek factors through first occurrences. -/
theorem peek_first_occurrences (xs : List α) (test : α → Bool) :
    xs.eraseDups.find? test = xs.find? test := by
  match xs with
  | [] => rfl
  | a :: tail =>
    rw [List.eraseDups_cons, List.find?_cons, List.find?_cons]
    cases h : test a with
    | true => rfl
    | false =>
      change (tail.filter (fun b => !(b == a))).eraseDups.find? test = tail.find? test
      rw [peek_first_occurrences, List.find?_filter]
      have eq : (fun b => decide ((!(b == a)) = true ∧ test b = true)) = test := by
        funext b
        by_cases same : b = a
        · simp [same, h]
        · simp [same]
      rw [eq]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Conversely peeks distinguish any difference in first-occurrence
order. Later copies become observable when consumption is permitted. -/
theorem all_peeks_iff (xs ys : List α) :
    (∀ test : α → Bool, xs.find? test = ys.find? test) ↔
      xs.eraseDups = ys.eraseDups := by
  constructor
  · intro same
    have heads := same (fun _ => true)
    match xs, ys with
    | [], [] => rfl
    | [], _ :: _ => simp at heads
    | _ :: _, [] => simp at heads
    | a :: left, b :: right =>
      have ab : a = b := by simpa using heads
      subst b
      rw [List.eraseDups_cons, List.eraseDups_cons]
      apply congrArg (List.cons a)
      apply (all_peeks_iff _ _).mp
      intro test
      rw [List.find?_filter, List.find?_filter]
      simpa only [List.find?_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
        false_and, decide_false] using
        same (fun b => decide ((!(b == a)) = true ∧ test b = true))
  · intro h test
    rw [← peek_first_occurrences xs, ← peek_first_occurrences ys, h]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

end Lists

/-- Faithful repeated takes force the entire sequence, including
multiplicity. Intermediate states may have many representations. -/
theorem take_distinguishes {α : Type u} {σ : Type v} (rep : σ → List α → Prop)
    (take : σ → Option (α × σ))
    (empty : ∀ s, rep s [] → take s = none)
    (step : ∀ s a xs, rep s (a :: xs) → ∃ t, take s = some (a,t) ∧ rep t xs)
    {s : σ} {xs ys : List α} (left : rep s xs) (right : rep s ys) :
    xs = ys := by
  induction xs generalizing s ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      obtain ⟨_, h, _⟩ := step _ _ _ right
      rw [empty s left] at h
      contradiction
  | cons a as ih =>
    obtain ⟨t, h, ha⟩ := step _ _ _ left
    cases ys with
    | nil => rw [empty s right] at h; contradiction
    | cons b bs =>
      obtain ⟨u, g, hb⟩ := step _ _ _ right
      rw [h] at g
      cases g
      exact congrArg (List.cons a) (ih ha hb)

open EventPump

/-- The state visible to a receiver. Only its journal is restricted.
The durable mailbox still owns all messages and their phases. -/
def visible (s : Inbox) (test : Event → Bool) : Inbox :=
  { s with journal := s.journal.filter test }

theorem visible_pending (s : Inbox) (test : Event → Bool) :
    pending (visible s test) = (pending s).filter test := by
  simp [pending, visible, List.filter_filter, Bool.and_comm]
  rfl

theorem park_exactly_on_miss (s : Inbox) (test : Event → Bool) (ticket : WaitTicket) :
    (park (visible s test) ticket).sleeping = true ↔
      ticket.owner = s.owner ∧ ticket.epoch = s.epoch ∧ firstMatching s test = none := by
  simp only [park, decide_eq_true_iff, visible_pending, List.filter_eq_nil_iff,
    firstMatching, List.find?_eq_none]
  rfl

theorem visible_send (s : Inbox) (test : Event → Bool) (e : Event)
    (matchEvent : test e = true) :
    visible (record s e) test = record (visible s test) e := by
  by_cases ok : e.owner = s.owner ∧ s.phase e.serial = none <;>
    simp [visible, record, ok, matchEvent]

/-- A matching arrival cannot be lost on either side of the check
that puts one receiver to sleep, even with unmatched messages queued. -/
theorem matching_arrival_wakes (s : Inbox) (test : Event → Bool) (e : Event)
    (fresh : e.owner = s.owner ∧ s.phase e.serial = none) (matchEvent : test e = true) :
    (park (visible (record s e) test) (arm s)).sleeping = false ∧
    (record (park (visible s test) (arm s)) e).sleeping = false := by
  rw [visible_send s test e matchEvent]
  exact ⟨arrival_between_arm_and_park_is_not_lost (visible s test) e fresh,
         arrival_after_park_wakes (visible s test) e fresh⟩

/-- A new message may satisfy a blocked receiver, but cannot displace
a pending match under the same test. -/
theorem first_after_send (s : Inbox) (event : Event) (test : Event → Bool)
    (all : accounted s) (fresh : event.owner = s.owner ∧ s.phase event.serial = none) :
    firstMatching (record s event) test =
      (firstMatching s test).or (if test event then some event else none) := by
  unfold firstMatching
  rw [FiniteBurst.record_pending_append s event all fresh, List.find?_append]
  cases h : test event <;> simp [h]

abbrev deliver (s : Inbox) (e : Event) := settle (claim s e.serial) e.serial

private theorem queued {s : Inbox} {accept : Event → Bool} {e : Event}
    (h : firstMatching s accept = some e) : s.phase e.serial = some .queued :=
  of_decide_eq_true (List.mem_filter.mp (List.mem_of_find?_eq_some h)).2

/-- A selected witness remains first after another delivery precisely
when those observations spend distinct occurrence identities. -/
theorem witness_survives_iff {s : Inbox} {a b : Event → Bool} {x y : Event}
    (hx : firstMatching s a = some x) (hy : firstMatching s b = some y) :
    firstMatching (deliver s x) b = some y ↔ y.serial ≠ x.serial := by
  unfold firstMatching deliver
  rw [event_disposition_removes_only_its_pending_serial s x.serial (queued hx),
      hit_survives_filter _ _ _ y hy, decide_eq_true_iff]

/-- Two successful independent takes from one mailbox leave the
same remaining order. The receipts can still record different orders. -/
theorem disjoint_deliveries {s : Inbox} {a b : Event → Bool} {x y : Event}
    (hx : firstMatching s a = some x) (hy : firstMatching s b = some y)
    (distinct : x.serial ≠ y.serial) :
    firstMatching (deliver s x) b = some y ∧
    firstMatching (deliver s y) a = some x ∧
    pending (deliver (deliver s x) y) = pending (deliver (deliver s y) x) ∧
    (deliver (deliver s x) y).receipts.Perm (deliver (deliver s y) x).receipts := by
  have y' := (witness_survives_iff hx hy).mpr (Ne.symm distinct)
  have x' := (witness_survives_iff hy hx).mpr distinct
  refine ⟨y', x', ?_, ?_⟩
  · unfold deliver
    rw [event_disposition_removes_only_its_pending_serial _ _ (queued y'),
        event_disposition_removes_only_its_pending_serial _ _ (queued x'),
        event_disposition_removes_only_its_pending_serial _ _ (queued hx),
        event_disposition_removes_only_its_pending_serial _ _ (queued hy),
        List.filter_filter, List.filter_filter]
    simp [Bool.and_comm]
  · have appended (r : Inbox) (v : Event) (h : r.phase v.serial = some .queued) :
        (deliver r v).receipts = r.receipts ++ [v.serial] := by simp [deliver, claim, h, settle]
    rw [appended _ _ (queued y'), appended _ _ (queued x'), appended _ _ (queued hx),
        appended _ _ (queued hy), List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.swap _ _ [])

theorem same_peeks_different_consumption :
    (∀ test : Nat → Bool, [4,2,4].find? test = [4,2].find? test) ∧
    [4,2,4].tail.tail ≠ [4,2].tail.tail :=
  ⟨(all_peeks_iff _ _).mpr (by decide), by decide⟩

end Mettapedia.Machines.SelectiveReceive
