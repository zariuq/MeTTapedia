module

public import Mettapedia.Logic.LP.ClauseSpace

/-!
# Reading retired syntax without reviving an occurrence

A live database read observes occurrences in clause order. A reference
can also request the syntax of an erased occurrence. Both use a single
birth identity, independently of the payload. Reclamation separates the
live sequence from the extra syntax required by outstanding references.
A client with an earlier view can supply an extra retired row after a
collection. That row still has no position in the live sequence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RetainedClauseSyntax

open RuntimeDatabase ClauseSpace

variable {V : Type*}

abbrev Interest := ClauseRef → Bool

def select (p : Interest) (rows : List (Row V)) : List (Row V) :=
  rows.filter fun row => p row.2.1

def lookup (k : ClauseRef) : List (Row V) → Option V
  | [] => none
  | (_,j,v) :: xs => if k = j then some v else lookup k xs

theorem lookup_select (p : Interest) (k : ClauseRef) (rows : List (Row V)) :
    lookup k (select p rows) = if p k then lookup k rows else none := by
  induction rows with
  | nil => simp [select, lookup]
  | cons row rest ih =>
    obtain ⟨e,j,v⟩ := row
    by_cases h : k = j
    · subst j
      cases hp : p k <;> simp [select, hp, lookup] at ih ⊢
      exact ih
    · cases hp : p j <;> simpa [select, hp, lookup, h] using ih

theorem select_twice (p q : Interest) (rows : List (Row V)) :
    select p (select q rows) = select (fun k => p k && q k) rows := by
  simp [select, List.filter_filter]

def retired (live keep : Interest) (k : ClauseRef) := keep k && !live k

def rebuild (live keep : Interest) (xs : List (Row V)) :=
  select live xs ++ select (retired live keep) xs

theorem lookup_append (k : ClauseRef) (xs ys : List (Row V)) :
    lookup k (xs ++ ys) = (lookup k xs).orElse (fun _ => lookup k ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨e,j,v⟩ := x
    by_cases h : k = j <;> simp [lookup,h,ih]

/-- Every outstanding reference finds its own syntax. The same row
never needs to be in both parts of the new store. -/
theorem lookup_rebuild (live keep : Interest) (xs : List (Row V)) (k : ClauseRef) :
    lookup k (rebuild live keep xs) =
      if live k || keep k then lookup k xs else none := by
  rw [rebuild, lookup_append, lookup_select, lookup_select]
  cases h : live k <;> cases j : keep k <;> cases lookup k xs <;>
    simp [retired, h, j]

theorem live_rows (live keep : Interest) (xs : List (Row V)) :
    select live (rebuild live keep xs) = select live xs := by
  have append : ∀ a b : List (Row V), select live (a ++ b) = select live a ++ select live b :=
    fun a b => List.filter_append a b
  rw [rebuild, append, select_twice, select_twice]
  have same : (fun k => live k && live k) = live := by funext k; simp
  have disjoint : (fun k => live k && retired live keep k) = fun _ => false := by
    funext k
    cases h : live k <;> simp [retired, h]
  rw [same, disjoint]
  simp [select]

/-- Front assertions, rear assertions and duplicates retain their
relative positions. Extra syntax is never an executable clause. -/
theorem ordered_read (live keep : Interest) (xs : List (Row V)) :
    observe (select live (rebuild live keep xs)) =
      (observe xs).filter (fun pair => live pair.1) := by
  rw [live_rows]
  simp only [observe, select, plan, order_filter]
  rw [List.filter_map]
  rfl

theorem second_collection (live keep later held : Interest) (xs : List (Row V))
    (noRevival : ∀ k, (later k || held k) = true → (live k || keep k) = true)
    (k : ClauseRef) :
    lookup k (rebuild later held (rebuild live keep xs)) =
      lookup k (rebuild later held xs) := by
  rw [lookup_rebuild, lookup_rebuild, lookup_rebuild]
  cases h : later k || held k
  · simp
  · rw [ite_eq_left (noRevival k h)]

/-- A new reference from an old cursor may need a row which the
last rebuild had no reason to retain. Delivery restores exactly that
row, still outside the ordinary predicate. -/
theorem pinned_delivery (live keep : Interest) (xs : List (Row V))
    (row : Row V) (dead : live row.2.1 = false) :
    lookup row.2.1 (row :: rebuild live keep xs) = some row.2.2 ∧
    select live (row :: rebuild live keep xs) = select live xs := by
  obtain ⟨e,k,v⟩ := row
  change live k = false at dead
  constructor
  · simp [lookup]
  · simpa [select, dead] using live_rows live keep xs

theorem same_payload_new_birth :
    let rows : List (Row Nat) := [(.rear,3,7),(.front,4,7)]
    let live := fun k => decide (k = 4)
    let held := fun k => decide (k = 3)
    let kept := rebuild live held rows
    lookup 3 kept = some 7 ∧ lookup 3 (select live kept) = none ∧
      observe (select live kept) = [(4,7)] ∧ lookup 3 (select live rows) ≠ lookup 3 kept := by
  decide

end Mettapedia.Logic.LP.RetainedClauseSyntax
