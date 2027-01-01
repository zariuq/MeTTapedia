module

public import Mettapedia.Machines.ImageAgreement

/-!
# A comparison that can answer no

A failed positive shortcut does not show a difference. Here a pair of
finished views has canonical identifiers. Different identifiers, or a
different rigid head after exposure, establish a syntactic mismatch.
Insufficient stack space or work gives neither answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

variable {V T L K : Type}

structure Terminal (M : Machine T V L) (K : Type) where
  key : V → Option K
  exactKey : ∀ {x y a b}, key x = some a → key y = some b →
    (a = b ↔ M.read x = M.read y)

namespace Terminal

variable {M : Machine T V L} (tag : Terminal M K) [DecidableEq K]
  {x y : V} {tail work next : List (V × V)}

/-- In this single step, none means a witnessed difference. Resource
limits are imposed by the caller, outside the step. -/
def compare (x y : V) : Option (List (V × V)) :=
  match tag.key x, tag.key y with
  | some a, some b => if a = b then some [] else none
  | _, _ => M.expand x y

theorem reduced (step : tag.compare x y = some next) :
    (M.Matches next ↔ M.read x = M.read y) ∧ M.cost next < M.nodes (M.read x) := by
  rw [compare] at step
  cases left : tag.key x with
  | none => exact M.expand_valid (by simpa only [left] using step)
  | some a =>
    cases right : tag.key y with
    | none => exact M.expand_valid (by simpa only [left, right] using step)
    | some b =>
      simp only [left, right] at step
      split at step
      · rename_i eq
        cases step
        exact ⟨iff_of_true (by simp [Machine.Matches]) ((tag.exactKey left right).mp eq),
          M.positive x⟩
      · contradiction

theorem different (step : tag.compare x y = none) : M.read x ≠ M.read y := by
  intro same
  obtain ⟨_, value⟩ := M.expand_complete same
  rw [compare] at step
  cases left : tag.key x with
  | none => simp [left, value] at step
  | some a =>
    cases right : tag.key y with
    | none => simp [left, right, value] at step
    | some b => simp [left, right, (tag.exactKey left right).mpr same] at step

/-- Unsupported observations can decline before exposing a layer. -/
def inspect (allows : V → V → Bool) (space : Nat) :
    Nat → List (V × V) → Option Bool
  | _, [] => some true
  | 0, _ :: _ => none
  | steps + 1, (x, y) :: rest =>
    if allows x y then
      match tag.compare x y with
      | none => some false
      | some new =>
        if new.length + rest.length ≤ space then inspect allows space steps (new ++ rest)
        else none
    else none

theorem decided {allows : V → V → Bool} {space steps : Nat} {b : Bool}
    (result : tag.inspect allows space steps work = some b) :
    b = true ↔ M.Matches work := by
  induction steps generalizing work with
  | zero =>
    cases work with
    | nil => cases result; simp [Machine.Matches]
    | cons h => cases h; contradiction
  | succ steps ih =>
    cases work with
    | nil => cases result; simp [Machine.Matches]
    | cons h rest =>
      rcases h with ⟨a, c⟩
      rw [inspect] at result
      split at result
      · cases step : tag.compare a c with
        | none =>
          simp only [step, Option.some.injEq] at result
          subst b
          simp [M.cons, tag.different step]
        | some more =>
          simp only [step] at result
          split at result
          · rw [ih result, M.append, M.cons, (tag.reduced step).1]
          · contradiction
      · contradiction

theorem total {space steps : Nat} (room : M.cost work ≤ space) (time : M.cost work ≤ steps) :
    ∃ b, tag.inspect (fun _ _ => true) space steps work = some b := by
  induction steps generalizing work with
  | zero =>
    have len := Nat.le_trans (M.stack_size work) time
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)]
    exact ⟨true, rfl⟩
  | succ steps ih =>
    cases work with
    | nil => exact ⟨true, rfl⟩
    | cons h rest =>
      rcases h with ⟨a, c⟩
      rw [inspect]
      cases step : tag.compare a c with
      | none => exact ⟨false, rfl⟩
      | some more =>
        have decreased : M.cost (more ++ rest) < M.cost ((a, c) :: rest) := by
          rw [M.cost_append, M.cost_cons]
          exact Nat.add_lt_add_right (tag.reduced step).2 _
        have fits := Nat.le_trans (Nat.le_of_lt decreased) room
        have len := Nat.le_trans (M.stack_size _) fits
        rw [List.length_append] at len
        simpa only [ite_true, ite_eq_left len] using ih fits (by omega)

theorem final {allows : V → V → Bool} {space steps : Nat} {b : Bool}
    (result : tag.inspect allows space steps [(x, y)] = some b) :
    (b = true ↔ M.read x = M.read y) ∧ (b = false ↔ M.read x ≠ M.read y) := by
  have yes : b = true ↔ M.read x = M.read y := by
    simpa [Machine.Matches] using tag.decided result
  exact ⟨yes, by rw [← not_iff_not, Bool.not_eq_false, not_not, yes]⟩

end Terminal

end Mettapedia.Machines.ImageAgreement
