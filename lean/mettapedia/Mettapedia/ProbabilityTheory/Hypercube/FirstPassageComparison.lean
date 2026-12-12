module

public import Mettapedia.ProbabilityTheory.Hypercube.QualitativeFirstPassage
public import Mettapedia.ProbabilityTheory.Hypercube.FiniteCredal

/-! # Comparing eventual reach under changes to stochastic rows

A nonnegative upper bound on success is certified by a supersolution.
For a lower bound the value must also vanish or be nonpositive on states
with no positive path to the target. Strict improvements in the old value
cannot create a closed class with positive old value. This last condition
is essential when the reachability equations have several fixed points.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.FirstPassageComparison

open Mettapedia.InformationTheory QualitativeFirstPassage
open FiniteCredal (expectation)
variable {X : Type*} [Fintype X]

theorem mean_le (p : Prob X) (f : X → ℝ) (m : ℝ) (bound : ∀ y, 0 < p.1 y → f y ≤ m) :
    expectation p f ≤ m := by
  calc
    _ ≤ ∑ y, p.1 y * m := by
      apply Finset.sum_le_sum
      intro y _
      by_cases pos : 0 < p.1 y
      · exact mul_le_mul_of_nonneg_left (bound y pos) pos.le
      · simp [le_antisymm (le_of_not_gt pos) (p.2.1 y)]
    _ = _ := by rw [← Finset.sum_mul,p.2.2,one_mul]

theorem mean_mono (p : Prob X) {f g : X → ℝ} (bound : ∀ y, f y ≤ g y) :
    expectation p f ≤ expectation p g := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (bound y) (p.2.1 y)

private theorem plateau (p : Prob X) (f : X → ℝ) (m : ℝ)
    (bound : ∀ y, 0 < p.1 y → f y ≤ m) (noLoss : m ≤ expectation p f) {y} (pos : 0 < p.1 y) : f y = m := by
  have same := le_antisymm (mean_le p f m bound) noLoss
  have negative : (∑ z, p.1 z * -f z) = -m := by
    simp only [mul_neg,Finset.sum_neg_distrib,← same,expectation]
  exact neg_inj.mp (support_minimum p (fun z => -f z) (-m) (fun z h => neg_le_neg (bound z h)) negative pos)

variable (K : X → Prob X) (goal : X → Bool)

theorem below_supersolution (f : X → ℝ) (nonneg : ∀ x, 0 ≤ f x) (boundary : ∀ x, goal x = true → 1 ≤ f x)
    (averages : ∀ x, goal x = false → expectation (K x) f ≤ f x) (s : X) : limit K goal s ≤ f s := by
  apply ciSup_le
  intro n
  induction n generalizing s with
  | zero =>
    cases h : goal s <;> simp [byTime_zero,h,nonneg,boundary]
  | succ n ih =>
    rw [byTime_successor]
    cases h : goal s with
    | true => simpa using boundary s h
    | false => exact (mean_mono _ ih).trans (averages s h)

theorem above_subsolution (f : X → ℝ) (boundary : ∀ x, goal x = true → f x ≤ 1)
    (impossible : ∀ x, limit K goal x = 0 → f x ≤ 0)
    (averages : ∀ x, goal x = false → f x ≤ expectation (K x) f) (s : X) : f s ≤ limit K goal s := by
  classical
  by_contra! exceeds
  let d := fun x => f x - limit K goal x
  obtain ⟨u,_,maximal⟩ := Finset.exists_max_image Finset.univ d ⟨s,Finset.mem_univ _⟩
  have above (x : X) : d x ≤ d u := maximal x (Finset.mem_univ _)
  have positive : 0 < d u := (sub_pos.mpr exceeds).trans_le (above s)
  have canHit : 0 < limit K goal u := by
    by_contra! bad
    have zero := le_antisymm bad (limit_range K goal u).1
    have := impossible u zero
    dsimp [d] at positive
    linarith
  obtain ⟨t,path,yes⟩ := (positive_iff K goal u).mp canHit
  have onPath : d t = d u := by
    clear yes
    induction path with
    | refl => rfl
    | @tail y z _ e ih =>
      apply plateau (K y) d (d u) (fun x _ => above x) _ e.2
      rw [← ih]
      change f y - limit K goal y ≤ ∑ x, (K y).1 x * (f x - limit K goal x)
      simp only [mul_sub,Finset.sum_sub_distrib, harmonic K goal e.1]
      exact sub_le_sub_right (averages y e.1) _
  have nonpositive : d t ≤ 0 := by
    dsimp [d]
    rw [at_goal K goal yes]
    exact sub_nonpos.mpr (boundary t yes)
  exact positive.not_ge (onPath ▸ nonpositive)

variable (L : X → Prob X)

/-- Every changed row strictly raises the expected old value at a
non-target. Unchanged rows may lead to any state, including dead classes. -/
def Improves := ∀ x, K x = L x ∨
  goal x = false ∧ limit K goal x < expectation (L x) (limit K goal)

private theorem zero_closed {s t : X} (dead : limit L goal s = 0) (edge : Edge L goal s t) :
    limit L goal t = 0 := by
  apply le_antisymm _ (limit_range L goal t).1
  by_contra! positive
  obtain ⟨u,path,hit⟩ := (positive_iff L goal t).mp positive
  have yes := (positive_iff L goal s).mpr ⟨u,path.head edge,hit⟩
  linarith

/-- A strict local improvement retains a route to success from every
state from which the original process had positive success probability. -/
theorem zero_reflects (better : Improves K goal L) (s : X) (dead : limit L goal s = 0) :
    limit K goal s = 0 := by
  classical
  apply le_antisymm _ (limit_range K goal s).1
  by_contra! positive
  let region := Finset.univ.filter fun x => limit L goal x = 0
  have inside (x : X) : x ∈ region ↔ limit L goal x = 0 := by simp [region]
  obtain ⟨u,mem,largest⟩ := Finset.exists_max_image region (limit K goal) ⟨s,(inside s).mpr dead⟩
  have maximal (x : X) (member : limit L goal x = 0) : limit K goal x ≤ limit K goal u := largest x ((inside x).mpr member)
  have existsHit := (positive_iff K goal u).mp (positive.trans_le (maximal s dead))
  obtain ⟨t,path,hit⟩ := existsHit
  have trapped : limit L goal t = 0 ∧ limit K goal t = limit K goal u := by
    clear hit
    induction path with
    | refl => exact ⟨(inside u).mp mem,rfl⟩
    | @tail y z _ edge ih =>
      have bound (w : X) (pos : 0 < (L y).1 w) : limit K goal w ≤ limit K goal u :=
        maximal w (zero_closed goal L ih.1 ⟨edge.1,pos⟩)
      have same : K y = L y := by
        rcases better y with unchanged | ⟨_,strict⟩
        · exact unchanged
        · exact (strict.not_ge ((mean_le _ _ _ bound).trans ih.2.ge)).elim
      have positiveEdge : Edge L goal y z := ⟨edge.1,same ▸ edge.2⟩
      refine ⟨zero_closed goal L ih.1 positiveEdge,plateau (L y) (limit K goal) (limit K goal u) bound ?_ positiveEdge.2⟩
      rw [← same,← ih.2]
      exact (harmonic K goal edge.1).le
  have certain := at_goal L goal hit
  linarith [trapped.1]

theorem improved_values (better : Improves K goal L) (s : X) : limit K goal s ≤ limit L goal s := by
  apply above_subsolution L goal _ (fun x _ => (limit_range K goal x).2)
    (fun x dead => (zero_reflects K goal L better x dead).le) _ s
  intro x miss
  rcases better x with same | ⟨_,strict⟩
  · rw [← same]
    exact (harmonic K goal miss).le
  · exact strict.le

theorem strictly_improved (better : Improves K goal L) {s : X} (miss : goal s = false)
    (strict : limit K goal s < expectation (L s) (limit K goal)) : limit K goal s < limit L goal s := by
  rw [harmonic L goal miss]
  exact strict.trans_le (mean_mono (L s) (improved_values K goal L better))

end Mettapedia.ProbabilityTheory.Hypercube.FirstPassageComparison
