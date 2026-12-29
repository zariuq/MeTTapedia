module

public import Mettapedia.Machines.TermBlocks
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup

/-!
# Repeated scalar leaves in a delivered list

Only the value of an immutable scalar can be observed. Each position in
the containing list is a separate occurrence. During reconstruction a
slot can suggest a leaf, including one in a different block. Collisions
are harmless to values. If the slot map separates the values that
actually occur, the number of new leaves is exactly the number of
distinct values, regardless of block boundaries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SharedScalarDelivery

open Mettapedia.Machines.TermBlocks

variable {A K : Type*} [DecidableEq A] [DecidableEq K]

structure Leaf (A : Type*) where
  value : A
  serial : Nat

structure State (A K : Type*) where
  slots : K → Option (Leaf A)
  fresh : Nat
  cells : List (Leaf A)

def initial : State A K := ⟨fun _ => none, 0, []⟩

def issue (key : A → K) (x : A) (s : State A K) : State A K :=
  let leaf := Leaf.mk x s.fresh
  ⟨Function.update s.slots (key x) (some leaf), s.fresh + 1, leaf :: s.cells⟩

def push (key : A → K) (x : A) (s : State A K) : State A K :=
  match s.slots (key x) with
  | none => issue key x s
  | some l => if l.value = x then {s with cells := l :: s.cells} else issue key x s

def build (key : A → K) (xs : List A) : State A K := xs.foldr (push key) initial

theorem push_values (key : A → K) (x : A) (s : State A K) :
    (push key x s).cells.map Leaf.value = x :: s.cells.map Leaf.value := by
  unfold push
  split
  · rfl
  · split
    next h => simp [h]
    · rfl

theorem values (key : A → K) (xs : List A) :
    (build key xs).cells.map Leaf.value = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (push key x (build key xs)).cells.map Leaf.value = _
    rw [push_values, ih]

theorem delivery (key : A → K) (blocks : Chain A) (tail : List A) :
    (build key (contents blocks)).cells.map Leaf.value ++ tail =
      materialize id blocks tail := by
  rw [values, materialize_exact, List.map_id]

theorem lookup (key : A → K) (x : A) (s : State A K) (k : K) :
    ((push key x s).slots k).map Leaf.value =
      if k = key x then some x else (s.slots k).map Leaf.value := by
  unfold push
  split
  next miss => by_cases h : k = key x <;> simp [issue,h]
  next l found =>
    split
    next same =>
      by_cases h : k = key x <;> simp [h,found,same]
    · by_cases h : k = key x <;> simp [issue,h]

theorem slots_of_build (key : A → K) (xs : List A) (k : K) :
    ((build key xs).slots k).map Leaf.value =
      xs.find? (fun x => decide (k = key x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((push key x (build key xs)).slots k).map Leaf.value = _
    rw [lookup, ih]
    by_cases h : k = key x <;> simp [List.find?, h]

theorem new_count (key : A → K) (x : A) (s : State A K) :
    (push key x s).fresh = if (s.slots (key x)).map Leaf.value = some x
      then s.fresh else s.fresh + 1 := by
  unfold push
  split
  next miss => simp [miss, issue]
  · split <;> simp_all [issue]

theorem collision_free_count (key : A → K) (xs : List A)
    (sep : Set.InjOn key {x | x ∈ xs}) :
    (build key xs).fresh = xs.toFinset.card := by
  induction xs with
  | nil => simp [build, initial]
  | cons x xs ih =>
    have tail : Set.InjOn key {a | a ∈ xs} := fun a ha b hb =>
      sep (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
    have hit : xs.find? (fun z => decide (key x = key z)) = some x ↔ x ∈ xs := by
      constructor
      · exact List.mem_of_find?_eq_some
      · intro hx
        cases h : xs.find? (fun z => decide (key x = key z)) with
        | none =>
          have fail := List.find?_eq_none.mp h x hx
          simp at fail
        | some a =>
          have ha := List.mem_of_find?_eq_some h
          have same := List.find?_some h
          simp only [decide_eq_true_eq] at same
          rw [sep List.mem_cons_self (List.mem_cons_of_mem _ ha) same]
    change (push key x (build key xs)).fresh = _
    rw [new_count, slots_of_build, ih tail, if_congr hit rfl rfl, List.toFinset_cons]
    by_cases h : x ∈ xs
    · simp [h]
    · simp [h]

theorem different_bytes :
    (build (fun x : Nat => x % 256) [1,257,1]).fresh = 3 ∧
    (build (fun x : Nat => x % 256) [1,1,1]).fresh = 1 ∧
    (build (fun x : Nat => x % 256) [1,1,1]).cells.length = 3 := by
  decide

theorem unchecked_collision :
    let k := fun x : Nat => x % 256
    ((build k [257]).slots (k 1)).map Leaf.value ≠ some 1 := by
  decide

end Mettapedia.Machines.SharedScalarDelivery
