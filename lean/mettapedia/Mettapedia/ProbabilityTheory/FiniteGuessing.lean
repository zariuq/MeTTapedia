module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-! # Guessing one hidden name using equality feedback

Fix the public transcript and the observer's random tape. A failed equality
test tells the observer only that its guess was wrong. Its guesses along
the all-misses branch determine exactly the secrets for which it can win.
The weights below are those of the secret conditional on the fixed
information; the uniform case recovers the usual query bound.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.FiniteGuessing

variable {A : Type*} [DecidableEq A]

abbrev Strategy (A : Type*) := List A → Option A

def attempts (policy : Strategy A) : Nat → List A → List A
  | 0, _ => []
  | fuel+1, history => match policy history with
    | none => []
    | some guess => guess :: attempts policy fuel (guess :: history)

def wins (policy : Strategy A) (secret : A) : Nat → List A → Bool
  | 0, _ => false
  | fuel+1, history => match policy history with
    | none => false
    | some guess => if guess = secret then true else wins policy secret fuel (guess :: history)

theorem wins_iff (policy : Strategy A) (secret : A) (fuel : Nat) (history : List A) :
    wins policy secret fuel history = true ↔ secret ∈ attempts policy fuel history := by
  induction fuel generalizing history with
  | zero => simp [wins, attempts]
  | succ _ ih =>
    simp only [wins, attempts]
    cases policy history with
    | none => simp
    | some g =>
      by_cases eq : g = secret
      · subst g; simp
      · simp [eq, Ne.symm eq, ih]

omit [DecidableEq A] in
theorem attempts_length (policy : Strategy A) (fuel : Nat) (history : List A) :
    (attempts policy fuel history).length ≤ fuel := by
  induction fuel generalizing history with
  | zero => simp [attempts]
  | succ n ih =>
    simp only [attempts]
    cases policy history with
    | none => simp
    | some g => exact Nat.succ_le_succ (ih _)

variable [Fintype A]

def successMass (p : A → ℚ) (policy : Strategy A) (fuel : Nat) : ℚ :=
  ∑ a ∈ Finset.univ.filter (fun a => wins policy a fuel [] = true), p a

theorem successMass_eq (p : A → ℚ) (policy : Strategy A) (fuel : Nat) :
    successMass p policy fuel = ∑ a ∈ (attempts policy fuel []).toFinset, p a := by
  have event : Finset.univ.filter (fun a => wins policy a fuel [] = true) =
      (attempts policy fuel []).toFinset := by ext a; simp [wins_iff]
  rw [successMass, event]

theorem guessing_bound (p : A → ℚ) (epsilon : ℚ) (nonnegative : 0 ≤ epsilon)
    (bounded : ∀ a, p a ≤ epsilon) (policy : Strategy A) (fuel : Nat) :
    successMass p policy fuel ≤ fuel * epsilon := by
  rw [successMass_eq]
  calc
    _ ≤ ∑ _a ∈ (attempts policy fuel []).toFinset, epsilon := Finset.sum_le_sum fun a _ => bounded a
    _ = ((attempts policy fuel []).toFinset.card : ℚ) * epsilon := by simp
    _ ≤ fuel * epsilon := by
      apply mul_le_mul_of_nonneg_right _ nonnegative
      exact_mod_cast ((attempts policy fuel []).toFinset_card_le.trans (attempts_length policy fuel []))

theorem uniform_guessing_bound [Nonempty A] (policy : Strategy A) (fuel : Nat) :
    successMass (fun _ : A => 1 / (Fintype.card A : ℚ)) policy fuel ≤
      min 1 (fuel / (Fintype.card A : ℚ)) := by
  rw [successMass_eq]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have pos : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [le_min_iff]
  constructor
  · rw [← mul_div_assoc, mul_one, div_le_one pos]
    exact_mod_cast Finset.card_le_univ (attempts policy fuel []).toFinset
  · rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast
      ((attempts policy fuel []).toFinset_card_le.trans (attempts_length policy fuel []))) pos.le

/-- Different random seeds can denote the same observable name. Its mass is
the sum over the whole equality class, even when its spellings differ. -/
def massAt {Seed N : Type*} [Fintype Seed] [DecidableEq N] (p : Seed → ℚ)
    (nameOf : Seed → N) (n : N) : ℚ := ∑ s ∈ Finset.univ.filter (fun s => nameOf s = n), p s

theorem observable_guessing_bound {Seed N : Type*} [Fintype Seed] [DecidableEq N]
    (p : Seed → ℚ) (nameOf : Seed → N) (policy : Strategy N) (fuel : Nat)
    (epsilon : ℚ) (positive : 0 ≤ epsilon) (bounded : ∀ n, massAt p nameOf n ≤ epsilon) :
    ∑ s ∈ Finset.univ.filter (fun s => wins policy (nameOf s) fuel [] = true), p s ≤
      fuel * epsilon := by
  let tried := (attempts policy fuel []).toFinset
  have event : Finset.univ.filter (fun s => wins policy (nameOf s) fuel [] = true) =
      Finset.univ.filter (fun s => nameOf s ∈ tried) := by ext s; simp [tried, wins_iff]
  rw [event, ← Finset.sum_fiberwise_eq_sum_filter]
  calc
    _ ≤ ∑ _ ∈ tried, epsilon := Finset.sum_le_sum fun n _ => bounded n
    _ = (tried.card : ℚ) * epsilon := by simp
    _ ≤ fuel * epsilon := mul_le_mul_of_nonneg_right (by exact_mod_cast
      ((attempts policy fuel []).toFinset_card_le.trans (attempts_length policy fuel []))) positive

/-- Average over public transcripts and private observer coins. The hidden
seed may be correlated with the view: its conditional observable class
masses determine the bound in each branch. -/
theorem mixed_guessing_bound {View Seed N : Type*} [Fintype View] [Fintype Seed] [DecidableEq N]
    (weight : View → ℚ) (nonnegative : ∀ v, 0 ≤ weight v) (normalized : ∑ v, weight v = 1)
    (p : View → Seed → ℚ) (nameOf : View → Seed → N) (policy : View → Strategy N)
    (fuel : Nat) (epsilon : ℚ) (positive : 0 ≤ epsilon)
    (bounded : ∀ v n, massAt (p v) (nameOf v) n ≤ epsilon) :
    (∑ v, weight v * ∑ s ∈ Finset.univ.filter (fun s => wins (policy v) (nameOf v s) fuel [] = true),
      p v s) ≤ fuel * epsilon := by
  calc
    _ ≤ ∑ v, weight v * (fuel * epsilon) := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left
        (observable_guessing_bound (p v) (nameOf v) (policy v) fuel epsilon positive (bounded v)) (nonnegative v)
    _ = fuel * epsilon := by rw [← Finset.sum_mul, normalized, one_mul]

/-- Two equally probable seeds collapsed to one label give a certain first guess. -/
example : massAt (fun _ : Bool => (1/2 : ℚ)) (fun _ => true) true = 1 := by norm_num [massAt]

example (known : A) : wins (fun _ => some known) known 1 [] = true := by simp [wins]

end Mettapedia.ProbabilityTheory.FiniteGuessing
