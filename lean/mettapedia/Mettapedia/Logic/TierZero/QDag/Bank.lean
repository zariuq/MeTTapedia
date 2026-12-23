module

public import Std

/-!
# Least vacant allocation for a live set

A bank is a finite initial segment of slot numbers. A vacancy in that segment
is distinct from a failed computation stored as a value. The length records
the largest simultaneous demand since the bank was empty. These equations
specify the observable addresses without prescribing an allocator.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag

abbrev Bank (α : Type) := List (Option α)

namespace Bank
variable {α β : Type}

def firstFree : Bank α → Nat
  | [] | none :: _ => 0
  | some _ :: xs => firstFree xs + 1

def save (a : α) : Bank α → Bank α
  | [] => [some a]
  | none :: xs => some a :: xs
  | some b :: xs => some b :: save a xs

def lookup (b : Bank α) (i : Nat) : Option α := b[i]?.join

def release (b : Bank α) (i : Nat) : Bank α := b.set i none

def live (b : Bank α) : Nat := b.countP Option.isSome

def map (f : α → β) (b : Bank α) : Bank β := List.map (Option.map f) b

theorem vacant (b : Bank α) : lookup b (firstFree b) = none := by
  induction b with
  | nil => rfl
  | cons h t ih => cases h <;> simp [firstFree, lookup] at * <;> assumption

theorem below {b : Bank α} {i : Nat} (h : i < firstFree b) :
    ∃ a, lookup b i = some a := by
  induction b generalizing i with
  | nil => simp [firstFree] at h
  | cons x xs ih =>
    cases x with
    | none => simp [firstFree] at h
    | some a =>
      cases i with
      | zero => exact ⟨a, rfl⟩
      | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem saved (b : Bank α) (a : α) : lookup (save a b) (firstFree b) = some a := by
  induction b with
  | nil => rfl
  | cons x xs ih => cases x <;> first | rfl | exact ih

theorem untouched (a : α) (b : Bank α) (i : Nat) (ne : firstFree b ≠ i) :
    lookup (save a b) i = lookup b i := by
  induction b generalizing i with
  | nil => cases i <;> simp_all [firstFree, save, lookup]
  | cons x xs ih =>
    cases x <;> cases i <;> first | rfl | exact ih _ (by simpa [firstFree] using ne)
                                   | exact absurd rfl ne

theorem released (b : Bank α) (i : Nat) : lookup (release b i) i = none := by
  by_cases h : i < b.length
  · simp [release, lookup, List.getElem?_set_self h]
  · have hh : (b.set i none).length ≤ i := by simpa using Nat.le_of_not_lt h
    simp [release, lookup, List.getElem?_eq_none hh]

theorem release_other (b : Bank α) {i j : Nat} (h : i ≠ j) :
    lookup (release b i) j = lookup b j := by
  simp [lookup, release, List.getElem?_set_ne h]

theorem live_le (b : Bank α) : live b ≤ b.length := List.countP_le_length

theorem live_save (a : α) (b : Bank α) : live (save a b) = live b + 1 := by
  induction b with
  | nil => rfl
  | cons h t ih => cases h <;> simp [save, live] at * <;> omega

theorem live_release {a : α} {b : Bank α} {i : Nat} (h : lookup b i = some a) :
    live (release b i) + 1 = live b := by
  induction b generalizing i with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    cases i with
    | zero =>
      cases x with
      | none => contradiction
      | some _ => simp [live, release]
    | succ i =>
      have t := ih (i := i) h
      cases x <;> simp [release, live] at * <;> omega

/-- Least free allocation needs exactly the previous high-water mark or
the new live count, whichever is larger. -/
theorem width_save (a : α) (b : Bank α) :
    (save a b).length = max b.length (live (save a b)) := by
  induction b with
  | nil => rfl
  | cons h t ih =>
    have := live_le t
    cases h <;> simp [save, live] at * <;> omega

@[simp] theorem firstFree_map (f : α → β) (b : Bank α) :
    firstFree (map f b) = firstFree b := by
  induction b with
  | nil => rfl
  | cons h t ih => cases h <;> simp_all [firstFree, map]

theorem map_save (f : α → β) (a : α) (b : Bank α) :
    map f (save a b) = save (f a) (map f b) := by
  induction b with
  | nil => rfl
  | cons h t ih => cases h <;> simp_all [save, map]

theorem map_release (f : α → β) (b : Bank α) (i : Nat) :
    map f (release b i) = release (map f b) i := by
  simp [release, map, List.map_set]

theorem lookup_map (f : α → β) (b : Bank α) (i : Nat) :
    lookup (map f b) i = (lookup b i).map f := by
  simp only [map, lookup, List.getElem?_map]
  cases b[i]? with
  | none => rfl
  | some v => cases v <;> rfl

end Bank
end Mettapedia.Logic.TierZero.QDag
