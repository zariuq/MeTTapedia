module

public import Mettapedia.Machines.OrderedHeadChoices
public import Mettapedia.Machines.ScopedCommit
public import Mathlib.Tactic

/-!
# What a caller can observe at entry and on retry

A declared output cannot exclude an occurrence at entry. The full
match still checks that position. Excluding it early can change when
cleanup runs. A conditional introduced inside an alternative likewise
delimits only its own choice. For a repeated word argument a length
equation proves uniqueness before assigning either argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedCallObservations

open OrderedHeadChoices

variable {A R S W : Type}

def inputs (selected output : Nat → Bool) (i : Nat) : Bool := selected i && !output i

theorem input_admission (selected output agrees : Nat → Bool) (fields : List Nat) :
    admits (inputs selected output) agrees fields = true ↔
      ∀ i ∈ fields, selected i = true → output i = false → agrees i = true := by
  simp [retained_iff, inputs]

/-- A supplied output still participates in the final match. -/
theorem full_match (rows : List R) (fields : R → List Nat)
    (selected output : Nat → Bool) (agrees : R → Nat → Bool) :
    (rows.filter (fun r => admits (inputs selected output) (agrees r) (fields r))).filter
        (fun r => admits selected (agrees r) (fields r)) =
      rows.filter (fun r => admits selected (agrees r) (fields r)) := by
  apply prefilter_exact
  intro i h
  exact (Bool.and_eq_true_iff.mp h).1

def marked (selected : Nat → Bool) : OrderedHeadChoices.Observation Nat Nat :=
  expose (([true, false].filter fun ok => admits selected (fun _ => ok) [0]).map
    fun ok => .ok (if ok then [1] else []))

theorem excluded_output_changes_retry :
    marked (inputs (fun _ => true) (fun _ => true)) = ([(1, true)], none) ∧
    marked (fun _ => true) = ([(1, false)], none) := by decide

/-- The extra alternative must still run after the first success
of the expanded operand, carrying the world of that success. -/
theorem once_in_choice (body outside : ScopedCommit.Body S W) (s : S) (world : W) :
    ScopedCommit.run (.choice (ScopedCommit.once body) outside) s world =
      let first := ScopedCommit.run (ScopedCommit.once body) s world
      let rest := ScopedCommit.run outside s first.2
      (first.1 ++ rest.1, rest.2) := by
  exact ScopedCommit.scope_locality _ _ _ _

theorem capture_changes_result (x : A) (w : W) :
    ScopedCommit.run (.choice (.commit .done) .done) x w ≠
      ScopedCommit.run (.choice (ScopedCommit.once .done) .done) x w := by
  simp [ScopedCommit.run, ScopedCommit.once, ScopedCommit.andThen, ScopedCommit.eval,
    ScopedCommit.collect, ScopedCommit.finish]

def half (xs : List A) : List A := xs.take (xs.length / 2)

theorem same_split (xs ys : List A) :
    ys ++ ys = xs ↔ xs.take (xs.length / 2) = xs.drop (xs.length / 2) ∧ ys = half xs := by
  constructor
  · rintro rfl
    have eq : (ys.length + ys.length) / 2 = ys.length := by omega
    simp [half, eq]
  · rintro ⟨eq, rfl⟩
    unfold half
    conv => lhs; rhs; rw [eq]
    exact List.take_append_drop _ _

theorem at_most_one_split (xs ys zs : List A) (y : ys ++ ys = xs) (z : zs ++ zs = xs) :
    ys = zs := by
  exact ((same_split xs ys).mp y).2.trans ((same_split xs zs).mp z).2.symm

theorem distinct_inputs_need_retry (a : A) :
    ∃ x y u v : List A, x ++ y = [a] ∧ u ++ v = [a] ∧ x ≠ u :=
  ⟨[], [a], [a], [], by simp⟩

/-- A local grant is measured above a parked prefix. A nested call
is subject to its enclosing limit. An independent owner is charged
only for the region it controls. -/
def ceiling (independent : Bool) (outside owner enclosing : Nat) : Nat :=
  if independent then outside + owner else min (outside + owner) enclosing

theorem frame_admission (independent : Bool) (outside owner enclosing descriptor
    source compiled cell : Nat) :
    outside + descriptor + max source compiled * cell ≤ ceiling independent outside owner enclosing ↔
      descriptor + source * cell ≤ owner ∧ descriptor + compiled * cell ≤ owner ∧
      (independent = false → outside + descriptor + max source compiled * cell ≤ enclosing) := by
  have join : max source compiled * cell = max (source * cell) (compiled * cell) := by
    rcases le_total source compiled with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right _ h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right _ h)]
  rw [join]
  cases independent <;> simp [ceiling] <;> omega

theorem smaller_parent :
    10 + 20 ≤ ceiling true 10 20 15 ∧ ¬10 + 20 ≤ ceiling false 10 20 15 := by decide

theorem erased_equations_still_count :
    1 + 1 * 8 ≤ 10 ∧ ¬1 + max 2 1 * 8 ≤ 10 := by decide

end Mettapedia.Machines.OrderedCallObservations
