module

public import Mettapedia.Languages.Lean.Spec.LevelInferences
import all Lean.Level

/-!
# Comparing maxima without expanding guards

A maximum is unchanged if its operands are regrouped, reordered or
repeated. This only uses the two directions of an upper-bound test.
One may compare the summands recursively under successor and under
each argument of `imax`. Flattening stops at these two constructors.

`recognize` is a sufficient test. `compare` has the same meaning for
every depth, including zero, because it retains general sign splitting.
The scope check precedes both comparisons.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LevelJoins

open Lean4Lean (VLevel)

/-- Collect the operands of the outer join. In particular a guarded
maximum remains a single operand. -/
def leaves : VLevel → List VLevel
  | .max u v => leaves u ++ leaves v
  | a => [a]

theorem eval_le (ls : List Nat) (n : Nat) (l : VLevel) :
    l.eval ls ≤ n ↔ ∀ a ∈ leaves l, a.eval ls ≤ n := by
  induction l with
  | max u v hu hv => simp only [leaves, VLevel.eval, Nat.max_le, List.forall_mem_append, hu, hv]
  | _ => simp [leaves]

/-- Every operand has a matching operand. A match may be reused. -/
def covered (test : VLevel → VLevel → Bool) (x y : VLevel) : Bool :=
  (leaves x).all fun a => (leaves y).any (test a)

theorem covered_le {test : VLevel → VLevel → Bool}
    (correct : ∀ a b, test a b = true → a ≈ b)
    {x y : VLevel} (h : covered test x y = true) : x ≤ y := by
  intro ls
  refine (eval_le ls _ x).mpr fun a ha => ?_
  obtain ⟨b, hb, matched⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a ha)
  rw [VLevel.equiv_def.mp (correct a b matched) ls]
  exact (eval_le ls _ y).mp (Nat.le_refl _) b hb

def joins (test : VLevel → VLevel → Bool) (x y : VLevel) : Bool :=
  covered test x y && covered test y x

theorem joins_sound {test : VLevel → VLevel → Bool}
    (correct : ∀ a b, test a b = true → a ≈ b)
    {x y : VLevel} (h : joins test x y = true) : x ≈ y :=
  VLevel.le_antisymm_iff.mpr
    ⟨covered_le correct (Bool.and_eq_true_iff.mp h).1, covered_le correct (Bool.and_eq_true_iff.mp h).2⟩

/-- Only maxima allow reordering. The second operand of `imax`
controls whether either operand contributes. -/
def step (test : VLevel → VLevel → Bool) (x y : VLevel) : Bool :=
  match x, y with
  | .max .., _ | _, .max .. => joins test x y
  | .succ u, .succ v => test u v
  | .imax a b, .imax c d => test a c && test b d
  | _, _ => false

theorem step_sound {test : VLevel → VLevel → Bool}
    (correct : ∀ a b, test a b = true → a ≈ b)
    (x y : VLevel) (h : step test x y = true) : x ≈ y := by
  unfold step at h
  split at h
  · exact joins_sound correct h
  · exact joins_sound correct h
  · exact VLevel.succ_congr (correct _ _ h)
  · obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    exact VLevel.imax_congr (correct _ _ left) (correct _ _ right)
  · contradiction

def recognize : Nat → VLevel → VLevel → Bool
  | 0, x, y => decide (x = y)
  | n + 1, x, y => decide (x = y) || step (recognize n) x y

theorem sound (n : Nat) (x y : VLevel) (h : recognize n x y = true) : x ≈ y := by
  induction n generalizing x y with
  | zero =>
    have : x = y := of_decide_eq_true h
    exact this ▸ VLevel.equiv_def.mpr (fun _ => rfl)
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with syntactic | more
    · have : x = y := of_decide_eq_true syntactic
      exact this ▸ VLevel.equiv_def.mpr (fun _ => rfl)
    · exact step_sound ih x y more

def compare (depth : Nat) (x y : VLevel) : Bool :=
  recognize depth x y || LevelEquality.same (max x.bound y.bound + 1) [] x y

theorem compare_iff (depth : Nat) (x y : VLevel) : compare depth x y = true ↔ x ≈ y := by
  rw [compare, Bool.or_eq_true_iff, LevelEquality.same_iff]
  exact ⟨fun h => h.elim (sound depth x y) id, Or.inr⟩

def check (depth parameters : Nat) (x y : VLevel) : Bool :=
  decide (x.WF parameters ∧ y.WF parameters) && compare depth x y

theorem check_iff (n U : Nat) (x y : VLevel) : check n U x y = true ↔ LevelInferences.Equal U x y := by
  rw [check, Bool.and_eq_true_iff, decide_eq_true_eq, compare_iff, LevelInferences.equal_iff, and_assoc]

/-- A repeated operand, a reversed guard, an erased guard, and a
reflexive comparison outside its scope exercise different clauses. -/
theorem controls :
    recognize 3 (.succ (.max (.param 0) (.max (.param 1) (.param 0))))
      (.succ (.max (.param 1) (.param 0))) = true ∧
    check 3 2 (.imax (.param 0) (.param 1)) (.imax (.param 1) (.param 0)) = false ∧
    recognize 3 (.imax (.param 0) .zero) .zero = false ∧
    check 3 1 (.imax (.param 0) .zero) .zero = true ∧
    check 3 1 (.param 1) (.param 1) = false := by decide

end Mettapedia.Languages.Lean.Spec.LevelJoins
