module

public import Mettapedia.Machines.IncrementalAnswers

/-!
# New answers at a publication boundary

A table has one row per answer key. Each call variant has its own table.
The key includes all the variable restrictions visible to a client. A
proof that is still open cannot be reported by an ordinary truth event.

There are two ways to obtain the newly published rows. One marks the
old keys in the new index and walks it in publication order. The other
can resume an effectful consumer at a stored cursor, provided that every
step since that cursor merely extended the ordered prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IncrementalNotifications

open IncrementalAnswers

variable {Key Event State : Type*}

section Membership

variable [DecidableEq Key]

/-- A membership index built by marking the keys from the earlier table. -/
def mark (seen : Key → Bool) (x y : Key) : Bool := seen y || decide (x = y)

theorem marked (seen : Key → Bool) (old : List Key) (x : Key) :
    old.foldl mark seen x = true ↔ seen x = true ∨ x ∈ old := by
  induction old generalizing seen with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    simp only [mark, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, or_assoc,
      eq_comm (a := a) (b := x)]

def additions (old next : List Key) : List Key :=
  let seen := old.foldl mark (fun _ => false)
  next.filter fun k => !seen k

theorem in_additions (k : Key) (old next : List Key) :
    k ∈ additions old next ↔ k ∈ next ∧ k ∉ old := by
  simp only [additions, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
    marked, Bool.false_eq_true, false_or]

theorem at_most_once (old next : List Key) (orderedSet : next.Nodup) :
    (additions old next).Nodup := orderedSet.filter _

/-- The proof need not know which of several proofs produced a row. The
new index fixes the order of the surviving keys. -/
theorem index_order (old next : List Key) :
    additions old next = next.filter (fun k => decide (k ∉ old)) := by
  dsimp only [additions]
  congr 1
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, marked, Bool.false_eq_true,
    false_or, decide_eq_true_eq]

theorem additions_extension (old more : List Key) (unique : (old ++ more).Nodup) :
    additions old (old ++ more) = more := by
  rw [index_order, List.filter_append]
  have seen : old.filter (fun k => decide (k ∉ old)) = [] := by
    rw [List.filter_eq_nil_iff]
    exact fun k hk => by simp [hk]
  rw [seen, List.nil_append, List.filter_eq_self]
  intro k hk
  exact decide_eq_true fun present => (List.nodup_append.mp unique).2.2 k present k hk rfl

/-- Accept the complete batch or explicitly decline. This test precedes
dispatch of the first ordinary event. -/
def prepare (certain : Key → Bool) (old next : List Key) : Option (List Key) :=
  let fresh := additions old next
  if fresh.all certain then some fresh else none

theorem publish_iff (certain : Key → Bool) (old next xs : List Key) :
    prepare certain old next = some xs ↔
      xs = additions old next ∧ ∀ x ∈ next, x ∉ old → certain x = true := by
  have ready : (additions old next).all certain = true ↔
      ∀ x ∈ next, x ∉ old → certain x = true := by
    simp [List.all_eq_true, in_additions]
  unfold prepare
  dsimp only
  rw [← ready]
  split
  · rename_i h
    rw [Option.some.injEq, and_iff_left h]
    exact eq_comm
  · rename_i h
    simp [h]

end Membership

/-- Only consecutive appends justify carrying the cursor between versions. -/
inductive Extends : List Key → List Key → Prop
  | start (xs) : Extends xs xs
  | step {xs ys} (prior : Extends xs ys) (batch) : Extends xs (ys ++ batch)

theorem Extends.split {old next : List Key} (history : Extends old next) :
    next = old ++ next.drop old.length := by
  induction history with
  | start => simp
  | @step ys prior batch ih =>
    have size : old.length ≤ ys.length := by
      have h := congrArg List.length ih
      rw [List.length_append] at h
      omega
    rw [List.drop_append_of_le_length size, ← List.append_assoc, ← ih]

theorem cursor_refines [DecidableEq Key] (old next : List Key)
    (history : Extends old next) (unique : next.Nodup) :
    next.drop old.length = additions old next := by
  have h := history.split
  have distinct : (old ++ next.drop old.length).Nodup := h ▸ unique
  exact (additions_extension _ _ distinct).symm.trans (congrArg (additions old) h.symm)

/-- Entry effects appear exactly once. No commutation of event effects or
idempotence of the consumer is needed. -/
theorem resume_effects [DecidableEq Key] (op : State → Event → State)
    (s : Subscription Key Event) (initial : State) (old next : List Key)
    (history : Extends old next) (unique : next.Nodup) :
    deliver op s ((stream s old).foldl op initial) (additions old next) =
      (stream s next).foldl op initial := by
  rw [← cursor_refines old next history unique, extend, ← history.split]

/-- A claim is retired before reentry. Requests for another version cannot
take it. The state already includes any earlier observer effects. -/
def claim (id : ℕ) (events : List Event) (op : State → Event → State)
    (work : Bool × State) (request : ℕ) : Bool × State :=
  if work.1 && request == id then (false,events.foldl op work.2) else work

theorem claimed_once (id : ℕ) (events : List Event) (op : State → Event → State)
    (requests : List ℕ) (pending : Bool) (initial : State) :
    requests.foldl (claim id events op) (pending,initial) =
      if pending = true ∧ id ∈ requests then (false,events.foldl op initial)
      else (pending,initial) := by
  induction requests generalizing pending initial with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    cases pending
    · simp [claim, ih]
    · by_cases hit : x = id
      · subst x
        simp [claim, ih]
      · simp [claim, hit, Ne.symm hit, ih]

namespace Controls

theorem count_without_history_skips_a_row :
    [3, 4].drop [1, 2].length ≠ additions [1, 2] [3, 4] := by decide

theorem duplicate_proofs_need_set_admission :
    additions [1] [1, 2, 2] ≠ [2] := by decide

theorem rejected_batch :
    prepare (fun x : ℕ => x != 3) [1] [1, 2, 3] = none := by decide

theorem order_and_reentry :
    [8, 7, 7].foldl (claim 7 [4, 2] (fun xs x => xs ++ [x])) (true,[1]) =
      (false,[1,4,2]) := by decide

end Controls

end Mettapedia.Machines.IncrementalNotifications
