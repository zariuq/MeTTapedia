module

public import Mettapedia.CognitiveArchitecture.SubgoalChoice
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Memory for voluntary repeated play

Consider two histories ending at the same board with the same finite
set of legal choices. A history supplies a bonus table. The other
reasons for taking each action are shared between the two histories.
What can an interface forget while preserving a good choice, whatever
those other reasons turn out to be?

The two-history criterion below concerns a *common* decision. For an
arbitrary collection of histories, pairwise compatibility alone cannot
in general certify a common choice. A separate bounded-memory policy
works across the whole collection for one simple novelty model.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.ChoiceMemory

open SubgoalChoice

variable {Act : Type}

/-- The rest of the payoff may change from game to game, but the
decision maker cannot tell these two histories apart. -/
def Compatible (p q : Act → ℚ) (ε : ℚ) : Prop :=
  ∀ base : Act → ℚ, ∃ a,
    (∀ i, base i + p i ≤ base a + p a + ε) ∧
    (∀ i, base i + q i ≤ base a + q a + ε)

/-- The minimax tolerance is exactly half the range of the difference
between the two bonus tables. Sufficiency uses the midpoint table.
Necessity makes just the two contested actions competitive. -/
theorem compatible_iff [Fintype Act] [Nonempty Act] (p q : Act → ℚ) (ε : ℚ) :
    Compatible p q ε ↔ ∀ i j, p i - q i - (p j - q j) ≤ 2*ε := by
  classical
  constructor
  · intro h i j
    let base := fun a => if a = i ∨ a = j then -(p a + q a)/2 else
      (p i - q i)/2 - p a - ε - 1
    have bi : base i = -(p i + q i)/2 := by simp [base]
    have bj : base j = -(p j + q j)/2 := by simp [base]
    obtain ⟨a, hp, hq⟩ := h base
    have cases : a = i ∨ a = j := by
      by_contra outside
      have ba : base a = (p i - q i)/2 - p a - ε - 1 := ite_eq_right outside
      linarith only [bi, ba, hp i]
    rcases cases with rfl | rfl
    · linarith only [bi,bj,hq j]
    · linarith only [bi,bj,hp i]
  · intro bound base
    obtain ⟨a, _, best⟩ := Finset.exists_max_image Finset.univ
      (fun i => base i + (p i + q i)/2) Finset.univ_nonempty
    refine ⟨a, fun i => ?_, fun i => ?_⟩
    · linarith only [best i (Finset.mem_univ _), bound i a]
    · linarith only [best i (Finset.mem_univ _), bound a i]

/-- Without an outside option, only relative novelty can change which
move wins. A bonus for merely being in the current position is common
to all moves and disappears from their comparison. -/
theorem exact_iff [Fintype Act] [Nonempty Act] (p q : Act → ℚ) :
    Compatible p q 0 ↔ ∃ k, ∀ i, p i = q i + k := by
  rw [compatible_iff]
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty Act›
    exact ⟨p a - q a, fun i => by linarith [h i a, h a i]⟩
  · rintro ⟨k, h⟩ i j
    rw [h i, h j]
    linarith

/-- An outside option anchors the zero point. -/
def withExit (p : Act → ℚ) : Option Act → ℚ
  | none => 0
  | some a => p a

theorem exit_iff [Fintype Act] (p q : Act → ℚ) :
    Compatible (withExit p) (withExit q) 0 ↔ p = q := by
  rw [exact_iff]
  constructor
  · rintro ⟨k, h⟩
    have z : k = 0 := by simpa [withExit] using (h none).symm
    funext a
    simpa [withExit, z] using h (some a)
  · rintro rfl
    exact ⟨0, fun i => (add_zero _).symm⟩

/-- Novelty here depends on the number of earlier occasions on which a
particular move was taken in the current position. It is an experimental
assumption, not a universal account of what makes a game interesting. -/
def novelty (r : ℚ) (visits : Act → ℕ) (a : Act) := r ^ visits a

/-- With the option of leaving and a strictly decreasing geometric
bonus, supporting every possible base payoff exactly requires preserving
the counts, though it never requires keeping the whole transcript. -/
theorem adequate_counts_iff [Fintype Act] {History Tag : Type}
    (visits : History → Act → ℕ) (view : History → Tag)
    {r : ℚ} (lo : 0 < r) (hi : r < 1) :
    (∀ h k, view h = view k →
        Compatible (withExit (novelty r (visits h))) (withExit (novelty r (visits k))) 0) ↔
      Function.FactorsThrough visits view := by
  constructor
  · intro fits h k eq
    have e := (exit_iff _ _).mp (fits h k eq)
    funext a
    exact (pow_right_strictAnti₀ lo hi).injective (congrFun e a)
  · intro counts h k eq
    rw [exit_iff, counts eq]

/-- Saturating counts at N overestimates each bonus by at most r^N. -/
theorem overestimate {r : ℚ} (lo : 0 < r) (hi : r < 1) (N n : ℕ) :
    0 ≤ r^(min N n) - r^n ∧ r^(min N n) - r^n ≤ r^N := by
  have anti := (pow_right_strictAnti₀ lo hi).antitone
  refine ⟨sub_nonneg.mpr (anti (min_le_right _ _)), ?_⟩
  rcases le_total N n with h|h
  · rw [min_eq_left h]
    exact sub_le_self _ (pow_nonneg lo.le _)
  · rw [min_eq_right h, sub_self]
    exact pow_nonneg lo.le _

/-- A policy using truncated counts loses at most r^N, uniformly over
histories and feasible sets, including the option to stop. The bound
uses one-sided approximation and does not grow with the number of moves. -/
theorem capped_policy {r : ℚ} (lo : 0 < r) (hi : r < 1) (N : ℕ)
    (base : Option Act → ℚ) (seen : Act → ℕ) (allowed : Option Act → Prop)
    (a : Option Act) (feasible : allowed a)
    (top : ∀ b, allowed b →
      base b + withExit (novelty r (fun i => min N (seen i))) b ≤
        base a + withExit (novelty r (fun i => min N (seen i))) a) :
    Good (fun _ => allowed) (fun _ b => base b + withExit (novelty r seen) b) (r^N) () a := by
  let exactBonus := withExit (novelty r seen)
  let capped := withExit (novelty r (fun i => min N (seen i)))
  have gap (b : Option Act) :
      0 ≤ capped b - exactBonus b ∧ capped b - exactBonus b ≤ r^N := by
    cases b with
    | none => exact ⟨sub_nonneg.mpr le_rfl, (sub_self _).le.trans (pow_nonneg lo.le _)⟩
    | some i => exact overestimate lo hi N (seen i)
  refine ⟨feasible, fun b hb => ?_⟩
  change base b + exactBonus b ≤ base a + exactBonus a + _
  have bound : base b + capped b ≤ base a + capped a := top b hb
  linarith only [bound, (gap b).1, (gap a).2]

/-- Two legal moves suffice to approach the uniform bound. Swap counts
N and m. Both histories have the same capped counts. Even the best common
choice for each base payoff requires tolerance at least r^N - r^m. -/
theorem cap_witness {r : ℚ} (lo : 0 < r) (hi : r < 1)
    {N m : ℕ} (hm : N ≤ m) (ε : ℚ) :
    let a := fun b : Bool => if b then N else m
    let b := fun i : Bool => if i then m else N
    (∀ i, min N (a i) = min N (b i)) ∧
    (Compatible (novelty r a) (novelty r b) ε ↔ r^N - r^m ≤ ε) := by
  intro a b
  have le : r^m ≤ r^N := (pow_right_strictAnti₀ lo hi).antitone hm
  refine ⟨fun i => ?_, ?_⟩
  · cases i <;> simp [a, b, min_eq_left hm]
  · rw [compatible_iff]
    constructor
    · intro h
      have step := h true false
      simp only [novelty, a, b, Bool.false_eq_true, ↓reduceIte] at step
      linarith
    · intro h i j
      cases i <;> cases j <;> simp only [novelty, a, b, Bool.false_eq_true, ↓reduceIte] <;> linarith

end Mettapedia.CognitiveArchitecture.ChoiceMemory
