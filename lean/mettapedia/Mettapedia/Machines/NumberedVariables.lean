module

public import Mettapedia.Machines.OrderedAliasPartition

/-!
# Reading variable names after resolving the store

Variables that belong to a numbered frame carry their ages. Earlier
variables still need the least representative of each alias class.
After resolving references, the equations of the remaining partition
involve earlier variables only. This allows a reader to postpone asking
for the partition until it encounters the first earlier variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.NumberedVariables

open OrderedCellHeap OrderedAliasPartition Relation

universe u
variable {T : Type u} {h : Heap T} {R : Nat → Nat → Prop} {cut i j : Nat}

/-- The partition is formed after following bindings to their visible roots. -/
def Earlier (cut : Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ x y, R x y → x < cut ∧ y < cut

theorem separate_classes (early : Earlier cut R) (xy : EqvGen R i j) :
    i = j ∨ i < cut ∧ j < cut := by
  induction xy with
  | rel x y e => exact .inr (early x y e)
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ _ _ _ left right =>
    rcases left with rfl | ⟨lx, ly⟩
    · exact right
    rcases right with rfl | ⟨_, ry⟩
    · exact .inr ⟨lx, ly⟩
    exact .inr ⟨lx, ry⟩

theorem isolated_root (rep : Represents h R) (early : Earlier cut R)
    (numbered : cut ≤ i) (live : i < h.top) : derefFuel h h.top i = some i := by
  refine rep.find_iff.mpr ⟨live, .refl _, fun y path => ?_⟩
  rcases separate_classes early path with rfl | ⟨lt, _⟩
  · exact Nat.le_refl _
  · exact False.elim (Nat.not_lt_of_ge numbered lt)

/-- A numbered coordinate carries the frame identity and a local
offset. The other coordinates are positions in the earlier frames. -/
inductive Name where
  | old (i : Nat)
  | slot (frame offset : Nat)
  deriving DecidableEq

def position (frame cut : Nat) : Name → Nat
  | .old k => k
  | .slot f k => if f = frame then cut + k else k

def quick (frame cut : Nat) : Name → Option Nat
  | .old _ => none
  | .slot f k => if f = frame then some (cut + k) else none

theorem direct_read {frame : Nat} {x : Name} (hit : quick frame cut x = some i) :
    position frame cut x = i ∧ cut ≤ i := by
  cases x with
  | old => cases hit
  | slot f k =>
    by_cases same : f = frame
    · simp [quick, same] at hit
      subst i
      exact ⟨by simp [position, same], Nat.le_add_right _ _⟩
    · simp [quick, same] at hit

/-- On a miss the lookup function supplies the representative. The
second result records whether the batch asked for that function. -/
def read (frame cut : Nat) (index : Nat → Option Nat) :
    List Name → List (Option Nat) × Bool
  | [] => ([], false)
  | x :: xs =>
    let tail := read frame cut index xs
    match quick frame cut x with
    | some k => (some k :: tail.1, tail.2)
    | none => (index (position frame cut x) :: tail.1, true)

theorem class_reads (rep : Represents h R) (early : Earlier cut R) (frame : Nat)
    (xs : List Name) (live : ∀ x ∈ xs, position frame cut x < h.top) :
    (read frame cut (derefFuel h h.top) xs).1 =
      xs.map (fun x => derefFuel h h.top (position frame cut x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => live y (List.mem_cons_of_mem _ hy))
    cases hit : quick frame cut x with
    | none => simp [read, hit, tail]
    | some k =>
      obtain ⟨eq, bound⟩ := direct_read hit
      have inside := live x List.mem_cons_self
      rw [eq] at inside
      simp [read, hit, eq, tail, isolated_root rep early bound inside]

/-- Ranking and printing can observe the entire ordered vector, including
duplicate variables and ties between names of the same class. -/
theorem ordered_output {A : Type} (observe : List (Option Nat) → A)
    (rep : Represents h R) (early : Earlier cut R) (frame : Nat)
    (xs : List Name) (live : ∀ x ∈ xs, position frame cut x < h.top) :
    observe (read frame cut (derefFuel h h.top) xs).1 =
      observe (xs.map (fun x => derefFuel h h.top (position frame cut x))) :=
  congrArg observe (class_reads rep early frame xs live)

theorem never_requests_index (frame cut : Nat) (index : Nat → Option Nat) (xs : List Name) :
    (read frame cut index xs).2 = false ↔ ∀ x ∈ xs, (quick frame cut x).isSome := by
  induction xs with
  | nil => simp [read]
  | cons x xs ih =>
    cases hit : quick frame cut x <;> simp [read, hit, ih]

theorem young_names (index : Nat → Option Nat) :
    read 7 3 index [.slot 7 1, .slot 7 0, .slot 7 1] =
      ([some 4, some 3, some 4], false) := by rfl

theorem mixed_names :
    read 7 3 (fun _ => some 0) [.slot 7 1, .old 1, .slot 7 0] =
      ([some 4, some 0, some 3], true) := by decide

/-- A raw slot which can still lead to an earlier alias cannot supply
its own rank. The bindings have to be resolved before the shortcut. -/
theorem unresolved_alias :
    let heap := (Heap.empty (Term := Nat)).allocate.allocate.write 1 (.alias 0)
    quick 7 1 (.slot 7 0) = some 1 ∧ derefFuel heap heap.top 1 = some 0 := by decide

theorem other_frame :
    quick 7 3 (.slot 6 1) = none ∧
    read 7 3 (fun _ => some 0) [.slot 6 1] = ([some 0], true) := by decide

end Mettapedia.Machines.NumberedVariables
