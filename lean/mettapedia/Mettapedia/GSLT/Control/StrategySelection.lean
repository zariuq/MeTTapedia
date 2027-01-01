module

public import Mettapedia.GSLT.Core.InevitableDeadlines

/-!
# Choosing a strategy before all of its competitors finish

Each input strategy has its own states, including its private control.
Selection is made once at entry. It minimizes the worst time to the goal
and resolves ties by request order. The proof never splices a suffix
from one strategy onto a prefix from another.

The criterion is sufficient even with correlated observations. It is
necessary when every combination of individual completions is admitted.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.StrategySelection

open Mettapedia.GSLT.InevitableObservation

variable {I : Type*} [LinearOrder I] {X : I → Type*}
    (B : ∀ i, Bounds (X i)) (start : ∀ i, X i)

abbrev World := ∀ i, (B i).Completion

def precedes (i : I) (k : ℕ) (j : I) (n : ℕ) := k < n ∨ (k = n ∧ i ≤ j)

def wins (C : World B) (i : I) (k : ℕ) :=
  Within (C i).step (C i).goal k (start i)

def best (C : World B) (i : I) (k : ℕ) :=
  wins B start C i k ∧ ∀ j n, wins B start C j n → precedes i k j n

/-- Compare one guaranteed bound with every rival's fastest possible
bound. The selected evaluator may itself get faster as more is learned. -/
def settled (i : I) (k : ℕ) :=
  start i ∈ (B i).lowerAt k ∧
    ∀ j, j ≠ i → ∀ n, start j ∈ (B j).upperAt n → precedes i k j n

theorem unique {C : World B} {i j : I} {m n : ℕ}
    (first : best B start C i m) (second : best B start C j n) : i = j ∧ m = n := by
  have f := first.2 _ _ second.1
  have s := second.2 _ _ first.1
  rcases f with lt | ⟨eq,le⟩
  · exact (not_le_of_gt lt (s.elim Nat.le_of_lt (fun h => h.1.le))).elim
  · exact ⟨le_antisymm le (s.elim (fun h => (h.ne eq.symm).elim) And.right),eq⟩

theorem select {i : I} {k : ℕ} (proof : settled B start i k) (C : World B) :
    ∃ m ≤ k, best B start C i m := by
  have win := (B i).lowerAt_sound (C i) proof.1
  have minimum := leastBudget_spec ⟨k,win⟩
  refine ⟨_,win.least_le,minimum,?_⟩
  intro j n other
  by_cases eq : j = i
  · subst j
    rcases (Within.least_le other).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h,le_rfl⟩
  · have faster := proof.2 j eq n ((B j).upperAt_necessary _ other)
    rcases win.least_le.lt_or_eq with h | h
    · exact .inl (lt_of_lt_of_le h (faster.elim Nat.le_of_lt (fun e => e.1.le)))
    · exact h.symm ▸ faster

/-- A single adverse choice for the candidate and a simultaneous
favorable choice for its rivals suffice to test robustness. -/
def challenge (i : I) : World B :=
  fun j => if j = i then (B j).adverse else (B j).prompt

theorem of_challenge {i : I} {k : ℕ} (test : best B start (challenge B i) i k) :
    settled B start i k := by
  constructor
  · apply (B i).adverse_within_iff.mp
    simpa [wins,challenge] using test.1
  · intro j ne n h
    apply test.2
    simpa only [wins,challenge,ite_eq_right ne] using (B j).prompt_within h

theorem robust_by_iff (i : I) (deadline : ℕ) :
    (∀ C : World B, ∃ k ≤ deadline, best B start C i k) ↔
      ∃ k ≤ deadline, settled B start i k := by
  constructor
  · intro h
    obtain ⟨k,bound,winner⟩ := h (challenge B i)
    exact ⟨k,bound,of_challenge B start winner⟩
  · rintro ⟨k,bound,test⟩ C
    obtain ⟨m,le,ok⟩ := select B start test C
    exact ⟨m,le.trans bound,ok⟩

theorem robust_iff (i : I) :
    (∀ C : World B, ∃ k, best B start C i k) ↔ ∃ k, settled B start i k := by
  constructor
  · intro h
    obtain ⟨k,winner⟩ := h (challenge B i)
    exact ⟨k,of_challenge B start winner⟩
  · rintro ⟨k,test⟩ C
    obtain ⟨m,_,ok⟩ := select B start test C
    exact ⟨m,ok⟩

omit [LinearOrder I] in
theorem no_winner_iff (k : ℕ) :
    (∀ C : World B, ∀ i, ¬wins B start C i k) ↔ ∀ i, start i ∉ (B i).upperAt k := by
  constructor
  · intro h i m
    exact h (fun j => (B j).prompt) i ((B i).prompt_within m)
  · exact fun h C i win => h i ((B i).upperAt_necessary _ win)

theorem persists {newer : ∀ i, Bounds (X i)} (more : ∀ i, (newer i).Refines (B i))
    {i : I} {k : ℕ} (known : settled B start i k) :
    settled newer start i k := by
  refine ⟨((newer i).deadlines_refine (more i) k).1 known.1,?_⟩
  exact fun j ne n h => known.2 j ne n (((newer j).deadlines_refine (more j) n).2 h)

end Mettapedia.GSLT.Control.StrategySelection
