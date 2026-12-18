module

public import Mettapedia.Logic.Supervaluation

/-!
# Membership with partially checked comparisons

A single supported positive decides presence. Absence requires a checked
negative for every stored occurrence. Combining reports is independent of
traversal order, even when the comparisons themselves can be incomplete.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.PartialMembership

open Supervaluation

variable {X : Type*} (check : X → Option Bool)

def scan : List X → Option Bool
  | [] => some false
  | x :: xs => kleeneOr (check x) (scan xs)

theorem any_hit (xs : List X) :
    scan check xs = some true ↔ ∃ x ∈ xs, check x = some true := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    have step : ∀ a b, kleeneOr a b = some true ↔ a = some true ∨ b = some true := by
      intro a b
      rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> decide
    simp [scan,step,ih]

theorem all_miss (xs : List X) :
    scan check xs = some false ↔ ∀ x ∈ xs, check x = some false := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    have step : ∀ a b, kleeneOr a b = some false ↔ a = some false ∧ b = some false := by
      intro a b
      rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> decide
    simp [scan,step,ih]

/-- A list may stand for the full ledger without disclosing any
    ordering, provided the referenced support is exhaustive. -/
theorem equivalent {xs ys : List X} (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    scan check xs = scan check ys := by
  have pos : scan check xs = some true ↔ scan check ys = some true := by
    simp only [any_hit,same]
  have neg : scan check xs = some false ↔ scan check ys = some false := by
    simp only [all_miss,same]
  cases hx : scan check xs with
  | none =>
    rcases hy : scan check ys with _|(_|_) <;> simp [hx,hy] at pos neg ⊢
  | some b =>
    cases b
    · exact ((neg.mp hx)).symm
    exact (pos.mp hx).symm

theorem sound (backs : X → Prop)
    (safe : ∀ x b, check x = some b → (backs x ↔ b = true))
    {xs : List X} {answer : Bool} (got : scan check xs = some answer) :
    (∃ x ∈ xs, backs x) ↔ answer = true := by
  cases answer
  · have no := (all_miss check xs).mp got
    exact iff_of_false (by
      rintro ⟨x,mem,y⟩
      exact (by decide : false ≠ true) ((safe x false (no x mem)).mp y)) (by decide)
  obtain ⟨x,mem,hit⟩ := (any_hit check xs).mp got
  exact iff_of_true ⟨x,mem,(safe x true hit).mpr rfl⟩ rfl

theorem refines {later : X → Option Bool}
    (keep : ∀ x b, check x = some b → later x = some b)
    {xs : List X} {answer : Bool} (got : scan check xs = some answer) :
    scan later xs = some answer := by
  cases answer
  · rw [all_miss] at got ⊢
    exact fun x mem => keep x _ (got x mem)
  rw [any_hit] at got ⊢
  obtain ⟨x,mem,hit⟩ := got
  exact ⟨x,mem,keep x _ hit⟩

/-- No ordering or multiplicity is needed for a single membership
    question, but removing the only copy of a key is observable. -/
theorem tests_iff {xs ys : List X} :
    (∀ p : X → Option Bool, scan p xs = scan p ys) ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  classical
  refine ⟨?_,fun h p => equivalent p h⟩
  intro all x
  have cmp := congrArg (· = some true) (all (fun y => some (decide (y = x))))
  simpa [any_hit] using cmp

/-- Adding a missing occurrence is *not* an increase of the budget on
    a fixed collection. A negative answer need not persist. -/
theorem changed_scope :
    scan (fun b => some b) [false,false] = some false ∧
    scan (fun b => some b) [false,true] = some true ∧
    scan id [none,some false] = none ∧
    scan id [none,some true] = some true := by decide

end Mettapedia.Logic.WorldModel.PartialMembership
