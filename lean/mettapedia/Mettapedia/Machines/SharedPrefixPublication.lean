module

public import Mettapedia.Machines.SharedPrefixes

/-!
# Shared and private prefix resolution

A shared reader saves each result it builds. A private reader need
not publish any of them. The two readers visit the same component
addresses, in the same order, and return the same value. With a
prefix-closed initial cache the shared reader preserves closure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SharedPrefixes

open ReadOnlyQuery (Program)
open VariableCells (answer addresses)

universe u v
variable {A : Type u} {V : Type v}

def save (i : Nat) (v : V) (m : Cache V) : Cache V :=
  fun j => if j = i then some v else m j

variable (s : Shape V) (extend : V → A → V) (data : Nat → A) (cache : Cache V)

/-- Read the predecessor with the same cache, then install the
extended result in the cache returned by the predecessor. -/
def publish (i : Nat) : Program Nat A (V × Cache V) :=
  match cache i with
  | some v => .pure (v, cache)
  | none =>
    match s.row i with
    | .inl v => .pure (v, cache)
    | .inr j =>
      .read i fun a => ReadOnlyQuery.map (fun r =>
        let v := extend r.1 a
        (v, save i v r.2)) (publish j.val)
termination_by i
decreasing_by exact j.isLt

private theorem answer_map {B C : Type v} (f : B → C) (prog : Program Nat A B) :
    answer data (ReadOnlyQuery.map f prog) = f (answer data prog) := by
  simp [answer, ReadOnlyQuery.run_map]

private theorem addresses_map {B C : Type v} (f : B → C) (prog : Program Nat A B) :
    addresses data (ReadOnlyQuery.map f prog) = addresses data prog := by
  simp [addresses, ReadOnlyQuery.run_map]

theorem same_reads (i : Nat) :
    addresses data (publish s extend cache i) = addresses data (resolve s extend cache i []) := by
  rw [reads]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [publish, needed]
    cases cache i with
    | some v => simp
    | none =>
      cases s.row i with
      | inl v => simp
      | inr j => simp [addresses_map, ih j.val j.isLt]

theorem publishes (ok : Valid s extend data cache) (i : Nat) :
    let r := answer data (publish s extend cache i)
    r.1 = value s extend data i ∧
    ∀ j, r.2 j = if j ∈ needed s cache i then some (value s extend data j) else cache j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    dsimp only
    rw [publish, needed]
    cases hit : cache i with
    | some v => simp [ok i v hit]
    | none =>
      have atRow := value.eq_1 s extend data i
      cases row : s.row i with
      | inl v => simp [atRow, row]
      | inr k =>
        obtain ⟨prior, sets⟩ := ih k.val k.isLt
        simp only [VariableCells.answer_read, answer_map, prior, List.mem_cons]
        constructor
        · rw [atRow, row]
        · intro j
          by_cases eq : j = i
          · subst j; simp [save, atRow, row]
          · simp [save, eq, sets]

theorem worker_agrees (ok : Valid s extend data cache) (i : Nat) :
    (answer data (publish s extend cache i)).1 = answer data (resolve s extend cache i []) := by
  rw [(publishes s extend data cache ok i).1, correct s extend data cache ok]
  rfl

theorem valid_after (ok : Valid s extend data cache) (i : Nat) :
    Valid s extend data (answer data (publish s extend cache i)).2 := by
  intro j v hit
  rw [(publishes s extend data cache ok i).2] at hit
  split at hit
  · exact Option.some.inj hit
  exact ok j v hit

theorem after_iff (ok : Valid s extend data cache) (closed : Closed s cache) (i j : Nat) :
    (answer data (publish s extend cache i)).2 j ≠ none ↔
      cache j ≠ none ∨ j ∈ components s i := by
  rw [(publishes s extend data cache ok i).2]
  by_cases fresh : cache j = none
  · have free : ¬ Covered s cache j := fun h => closed j h fresh
    have mem : j ∈ needed s cache i ↔ j ∈ components s i :=
      (needed_iff s cache closed i j).trans (and_iff_left free)
    by_cases h : j ∈ needed s cache i
    · simp [fresh, h, mem.mp h]
    · simp [fresh, h, mt mem.mpr h]
  · split <;> simp [fresh]

theorem closed_after (ok : Valid s extend data cache) (closed : Closed s cache) (i : Nat) :
    Closed s (answer data (publish s extend cache i)).2 := by
  rintro j ⟨k, v, hit, part⟩
  apply (after_iff s extend data cache ok closed i j).mpr
  have known := (after_iff s extend data cache ok closed i k).mp (by simp [hit])
  rcases known with earlier | fresh
  · obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.mp earlier
    exact .inl (closed j ⟨k, v, h, part⟩)
  · exact .inr ((path_of_member s i k fresh).2 part)

theorem second_reads_none (ok : Valid s extend data cache) (closed : Closed s cache) (i : Nat) :
    let next := (answer data (publish s extend cache i)).2
    addresses data (publish s extend next i) = [] := by
  dsimp only
  rw [same_reads, reads, needed]
  cases row : s.row i with
  | inl v => split <;> rfl
  | inr k =>
    have present := (after_iff s extend data cache ok closed i i).mpr
      (.inr (by rw [components, row]; simp))
    split <;> simp_all

end Mettapedia.Machines.SharedPrefixes
