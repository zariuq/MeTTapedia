module

public import Mathlib.Logic.Function.Iterate

/-!
# First stopping times and retained calculations

The counter is defined only for runs reaching a stopping state.
The exact iteration count is unique, but it does not specify the
visited states. A changed function can account for the same count
without validating a particular prefix of work.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.FirstStop

universe u

variable {X : Type u} (stop : X → Prop) (f : X → X) (x : X)

def At (n : ℕ) := stop (f^[n] x) ∧ ∀ i < n, ¬stop (f^[i] x)
def Depends (y x : X) := ¬stop x ∧ f x = y

@[simp] theorem at_zero : At stop f x 0 ↔ stop x := by simp [At]

theorem at_next (n : ℕ) : At stop f x (n+1) ↔ ¬stop x ∧ At stop f (f x) n := by
  constructor
  · rintro ⟨hit,before⟩
    exact ⟨before 0 (Nat.zero_lt_succ n),hit,
      fun i smaller => before (i+1) (Nat.succ_lt_succ smaller)⟩
  · rintro ⟨notYet,hit,before⟩
    exact ⟨hit,fun i => by cases i with
      | zero => exact fun _ => notYet
      | succ i => exact fun h => before i (Nat.lt_of_succ_lt_succ h)⟩

theorem unique {n m : ℕ} (a : At stop f x n) (b : At stop f x m) : n = m :=
  Nat.le_antisymm (Nat.le_of_not_gt fun h => a.2 m h b.1) (Nat.le_of_not_gt fun h => b.2 n h a.1)

theorem accessible : Acc (Depends stop f) x ↔ ∃ n, At stop f x n := by
  constructor
  · intro h
    induction h with
    | intro x _ ih =>
      by_cases last : stop x
      · exact ⟨0,(at_zero ..).mpr last⟩
      obtain ⟨k,done⟩ := ih (f x) ⟨last,rfl⟩
      exact ⟨k+1,(at_next ..).mpr ⟨last,done⟩⟩
  · rintro ⟨n,h⟩
    induction n generalizing x with
    | zero =>
      exact .intro _ fun _ e => False.elim (e.1 ((at_zero ..).mp h))
    | succ k ih =>
      apply Acc.intro
      rintro _ ⟨_,rfl⟩
      exact ih _ ((at_next ..).mp h).2

theorem total : WellFounded (Depends stop f) ↔ ∀ x, ∃! n, At stop f x n := by
  constructor
  · intro h x
    obtain ⟨n,p⟩ := (accessible ..).mp (h.apply x)
    exact ⟨n,p,fun m q => unique _ _ _ q p⟩
  · exact fun h => ⟨fun x => (accessible ..).mpr (h x).exists⟩

/-- Conditions for continuing, without a claim about what follows. -/
def Prefix (n : ℕ) (y : X) := y = f^[n] x ∧ ∀ i < n, ¬stop (f^[i] x)

theorem split (n m : ℕ) :
    At stop f x (n+m) ↔ ∃ y, Prefix stop f x n y ∧ At stop f y m := by
  have move (t : ℕ) : f^[n+t] x = f^[t] (f^[n] x) := by
    rw [Nat.add_comm,Function.iterate_add_apply]
  constructor
  · rintro ⟨hit,before⟩
    rw [move] at hit
    refine ⟨_,⟨rfl,fun i h => before i (by omega)⟩,hit,?_⟩
    intro i hi
    rw [← move]
    exact before _ (by omega)
  · rintro ⟨_,⟨rfl,first⟩,hit,last⟩
    refine ⟨by rwa [move],?_⟩
    intro i hi
    by_cases h : i < n
    · exact first i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [move]
    exact last j (by omega)

/-- Keeping the history, not just its length, asks exactly for
agreement on transitions before the cut and on the absence of an
earlier stop. The test at the cut itself may change. -/
theorem reuse (newStop : X → Prop) (g : X → X) {n : ℕ} {y : X}
    (old : Prefix stop f x n y) :
    (Prefix newStop g x n y ∧ ∀ j ≤ n, g^[j] x = f^[j] x) ↔
      ∀ i < n, ¬newStop (f^[i] x) ∧ g (f^[i] x) = f (f^[i] x) := by
  constructor
  · rintro ⟨prior,path⟩ i hi
    have e := path (i+1) hi
    have same := path i (by omega)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',same] at e
    exact ⟨same ▸ prior.2 i hi,e⟩
  · intro test
    have path (i) (le : i ≤ n) : g^[i] x = f^[i] x := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
        exact (test i le).2
    exact ⟨⟨old.1.trans (path n (by omega)).symm,
      fun i hi => by rw [path i (by omega)]; exact (test i hi).1⟩,path⟩

theorem stuck (still : f x = x) (away : ¬stop x) (n : ℕ) : ¬At stop f x n := by
  intro h
  have invariant : f^[n] x = x := Function.iterate_fixed still _
  exact away (invariant ▸ h.1)

end Mettapedia.Computability.FirstStop
