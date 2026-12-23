module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementOrbit

/-!
# Counting observations of a deterministic controller

The first failed observation is a position on the actual orbit.
A negative outcome with index i used i+1 observations. Success
used the full bound. The cost of the predicate itself is separate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Orbit

variable {α : Type} (f : α → α) (test : α → Bool)

/-- Answer and number of tests. A negative answer carries the first
failing index relative to the starting state. -/
def inspect : ℕ → α → Option ℕ × ℕ
  | 0,_ => (none,0)
  | n+1,s =>
    if test s then
      let q := inspect n (f s)
      (q.1.map Nat.succ,q.2+1)
    else (some 0,1)

theorem used (n : ℕ) (s : α) : (inspect f test n s).2 ≤ n ∧
    (inspect f test n s).2 = ((inspect f test n s).1.map Nat.succ).getD n := by
  induction n generalizing s with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ n ih =>
    rw [inspect]
    split
    · obtain ⟨le,eq⟩ := ih (f s)
      refine ⟨Nat.succ_le_succ le,?_⟩
      simp only [eq]
      cases (inspect f test n (f s)).1 <;> rfl
    · exact ⟨Nat.succ_le_succ (Nat.zero_le _),rfl⟩

theorem passed (n : ℕ) (s : α) :
    (inspect f test n s).1 = none ↔ ∀ i < n, test (f^[i] s) := by
  induction n generalizing s with
  | zero => simp [inspect]
  | succ n ih =>
    rw [inspect]
    split
    · rename_i h
      change ((inspect f test n (f s)).1.map Nat.succ = none) ↔ _
      rw [Option.map_eq_none_iff,ih]
      constructor
      · intro all i lt
        cases i with
        | zero => exact h
        | succ i => exact all i (Nat.lt_of_succ_lt_succ lt)
      · exact fun yes i lt => yes (i+1) (Nat.succ_lt_succ lt)
    · rename_i h
      exact ⟨fun no => (nomatch no),fun all => (h (all 0 (Nat.zero_lt_succ _))).elim⟩

theorem first {n i : ℕ} {s : α} (hit : (inspect f test n s).1 = some i) :
    i < n ∧ test (f^[i] s) = false ∧ ∀ j < i, test (f^[j] s) := by
  induction n generalizing i s with
  | zero => contradiction
  | succ n ih =>
    rw [inspect] at hit
    split at hit
    · rename_i yes
      obtain ⟨k,fail,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨bound,no,passed⟩ := ih fail
      refine ⟨Nat.succ_lt_succ bound,no,?_⟩
      rintro (_|j) lt
      · exact yes
      · exact passed _ (Nat.lt_of_succ_lt_succ lt)
    · rename_i no
      cases hit
      exact ⟨Nat.zero_lt_succ _,Bool.eq_false_iff.mpr no,by simp⟩

theorem successive [Fintype α] (s : α) :
    (inspect f test (Fintype.card α) s).1 = none ↔ ∀ i, test (f^[i] s) := by
  rw [passed]
  exact (every f s (fun x => test x = true)).symm

end Orbit

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
