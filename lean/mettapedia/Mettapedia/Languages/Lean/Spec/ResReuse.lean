module

public import Mettapedia.GSLT.Dynamics.RegionReuse
public import Mettapedia.Languages.Lean.Spec.Res

/-!
# Reusing search results at a different budget

The only promise about a search is that a settled result is stable.
The precise set of possible observations at two budgets gives two
maximal guards. A consumer of successful values alone may keep a
refusal even at a smaller budget. A consumer that also distinguishes
refusal from exhaustion may have to run again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Check.Res.Budget

open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse

variable {α β : Type}

def searches (α : Type) : Set (Nat → Res α) :=
  {f | ∀ ⦃i j⦄, i ≤ j → Le (f i) (f j)}

def saved (n : Nat) (f : Nat → Res α) (_ : Nat) := f n

/-- A search which settles at a specified allowance. -/
def settle (cut : Nat) (r : Res α) (n : Nat) := if cut ≤ n then r else out

theorem settle_mem (cut : Nat) (r : Res α) : settle cut r ∈ searches α := by
  intro i j le
  by_cases fits : cut ≤ i
  · rw [settle,settle,ite_eq_left fits,ite_eq_left (fits.trans le)]
    exact Le.refl _
  · rw [settle,ite_eq_right fits]
    exact out_le _

/-- An observation at a larger allowance can be constrained by the old
result only if that result was settled. At a smaller allowance the only
additional possibility is exhaustion. Both bounds are attained. -/
theorem admissible_iff (view : Res α → β) (n m : Nat) (r : Res α) :
    (⟨m,r⟩ : Sigma (fun _ : Nat => Res α)) ∈
      safeAs (saved n) (fun f => f) (View := fun _ => β) (fun _ => view)
        (searches α) Set.univ ↔
      (m < n → view out = view r) ∧ (n < m → r = out → ∀ a, view a = view r) := by
  constructor
  · intro valid
    change m ∈ (Set.univ : Set Nat) → ∀ f ∈ searches α, f n = r → view (f m) = view r at valid
    constructor
    · intro lt
      have h := valid (Set.mem_univ _) _ (settle_mem n r) (by simp [settle])
      simpa only [settle,ite_eq_right (Nat.not_le_of_lt lt)] using h
    · rintro lt rfl a
      have h := valid (Set.mem_univ _) _ (settle_mem m a)
        (by simp [settle,Nat.not_le_of_lt lt])
      simpa [settle] using h
  · rintro ⟨less,more⟩ _ f stable prior
    change f n = r at prior
    subst r
    change view (f m) = view (f n)
    rcases lt_trichotomy m n with smaller | same | larger
    · rcases stable smaller.le with exhausted | equal
      · rw [exhausted]
        exact less smaller
      · rw [equal]
    · rw [same]
    · rcases stable larger.le with exhausted | equal
      · exact more larger exhausted _
      · rw [equal]

def exactGuard (n m : Nat) : Res α → Bool
  | out => decide (m ≤ n)
  | _ => decide (n ≤ m)

def valueGuard (n m : Nat) : Res α → Bool
  | no => true
  | r => exactGuard n m r

theorem exact_iff (n m : Nat) (r : Res α) :
    (⟨m,r⟩ : Sigma (fun _ : Nat => Res α)) ∈
      safe (saved n) (fun f => f) (searches α) Set.univ ↔ exactGuard n m r = true := by
  unfold safe
  rw [admissible_iff id]
  simp only [id_eq]
  cases r with
  | no | ok => simp [exactGuard]
  | out =>
    constructor
    · intro h
      exact decide_eq_true (Nat.le_of_not_gt fun lt => by cases h.2 lt rfl no)
    · intro h
      exact ⟨fun _ => rfl,fun lt => (Nat.not_lt_of_le (of_decide_eq_true h) lt).elim⟩

theorem value_iff [Nonempty α] (n m : Nat) (r : Res α) :
    (⟨m,r⟩ : Sigma (fun _ : Nat => Res α)) ∈
      safeAs (saved n) (fun f => f) (View := fun _ => Option α) (fun _ => toOption)
        (searches α) Set.univ ↔ valueGuard n m r = true := by
  rw [admissible_iff toOption]
  cases r with
  | no | ok => simp [valueGuard,exactGuard,toOption]
  | out =>
    constructor
    · intro h
      obtain ⟨v⟩ := ‹Nonempty α›
      exact decide_eq_true (Nat.le_of_not_gt fun lt => by cases h.2 lt rfl (ok v))
    · intro h
      exact ⟨fun _ => rfl,fun lt => (Nat.not_lt_of_le (of_decide_eq_true h) lt).elim⟩

theorem maximal_exact (α : Type) (n : Nat) :
    IsGreatest (available (run (saved n) (fun f => f)) (fun f => f)
        (observe (fun _ : Nat => Res α) Set.univ) (searches α))
      {e | exactGuard n e.1 e.2 = true} := by
  have eq : {e : Sigma (fun _ : Nat => Res α) | exactGuard n e.1 e.2 = true} =
      safe (saved n) (fun f => f) (searches α) Set.univ := by
    ext e
    exact (exact_iff n e.1 e.2).symm
  rw [eq]
  exact maximal ..

theorem maximal_value (α : Type) [Nonempty α] (n : Nat) :
    IsGreatest (available (run (saved n) (fun f => f)) (fun f => f)
        (observeAs (View := fun _ => Option α) (fun _ : Nat => toOption) Set.univ) (searches α))
      {e | valueGuard n e.1 e.2 = true} := by
  constructor
  · rw [projected_iff]
    exact fun e h => (value_iff n e.1 e.2).mpr h
  · intro p valid e kept
    rw [projected_iff] at valid
    exact (value_iff n e.1 e.2).mp (valid kept)

end Mettapedia.Languages.Lean.Spec.Check.Res.Budget
