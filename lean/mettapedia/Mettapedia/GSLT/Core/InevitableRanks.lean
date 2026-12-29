module

public import Mettapedia.GSLT.Core.InevitableObservation
public import Mathlib.Data.Set.Finite.Basic

/-!
# Uniform progress bounds and silent implementation steps

A natural-number rank characterizes a uniform bound on the time to success.
Inevitability supplies such a bound whenever the states reachable before
success have finite branching. The entire system may have infinitely many
states. At an infinitely branching choice, each branch can finish in finite
time while the root has no finite bound.

A refinement may take extra steps. It preserves inevitability when it
cannot deadlock before progress and its silent steps decrease in a
well-founded relation. Neither a global clock nor determinism is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.InevitableObservation

open _root_.Relation

variable {X Y : Type*} {step : X → X → Prop} {goal : X → Prop} {x : X} {k m : ℕ}

/-- A successful state needs no transitions. Otherwise at least one move
is required and every move consumes a unit of the same bound. -/
inductive Within (step : X → X → Prop) (goal : X → Prop) : ℕ → X → Prop where
  | hit {n x} : goal x → Within step goal n x
  | progress {n x} : (∃ y, step x y) → (∀ y, step x y → Within step goal n y) →
      Within step goal (n+1) x

theorem Within.inevitable (h : Within step goal k x) : Inevitable step goal x := by
  induction h with
  | hit h => exact .hit h
  | progress enabled _ ih => exact .progress enabled ih

theorem Within.mono (h : Within step goal k x) (le : k ≤ m) : Within step goal m x := by
  induction h generalizing m with
  | hit ok => exact .hit ok
  | @progress n x enabled _ ih =>
    cases m with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ m => exact .progress enabled fun y move => ih y move (Nat.le_of_succ_le_succ le)

/-- A rank is required only on a region closed until the first success. -/
structure Ranking (step : X → X → Prop) (goal : X → Prop) where
  region : Set X
  rank : X → ℕ
  progress : ∀ s ∈ region, ¬goal s → ∃ t, step s t
  decrease : ∀ s ∈ region, ¬goal s → ∀ t, step s t → t ∈ region ∧ rank t < rank s

theorem Ranking.within (r : Ranking step goal) (inside : x ∈ r.region) (le : r.rank x ≤ k) :
    Within step goal k x := by
  induction k generalizing x with
  | zero =>
    by_cases ok : goal x
    · exact .hit ok
    obtain ⟨y,e⟩ := r.progress x inside ok
    exact (Nat.not_lt_zero _ (lt_of_lt_of_le (r.decrease x inside ok y e).2 le)).elim
  | succ k ih =>
    by_cases ok : goal x
    · exact .hit ok
    refine .progress (r.progress x inside ok) fun y e => ?_
    obtain ⟨next,drop⟩ := r.decrease x inside ok y e
    exact ih next (Nat.le_of_lt_succ (lt_of_lt_of_le drop le))

/-- The least successful budget, restricted below to states where it exists. -/
noncomputable def leastBudget (step : X → X → Prop) (goal : X → Prop) (s : X) : ℕ := by
  classical
  exact if h : ∃ n, Within step goal n s then Nat.find h else 0

theorem leastBudget_spec (h : ∃ n, Within step goal n x) :
    Within step goal (leastBudget step goal x) x := by
  classical
  simpa only [leastBudget, dite_eq_left h] using Nat.find_spec h

theorem Within.least_le (h : Within step goal k x) : leastBudget step goal x ≤ k := by
  classical
  have supported : ∃ n, Within step goal n x := ⟨k,h⟩
  simpa only [leastBudget, dite_eq_left supported] using Nat.find_min' supported h

/-- All uniformly winning states share a canonical ranking. -/
noncomputable def minimumRanking (step : X → X → Prop) (goal : X → Prop) : Ranking step goal where
  region := {s | ∃ n, Within step goal n s}
  rank := leastBudget step goal
  progress s h miss := by
    obtain ⟨n,w⟩ := h
    cases w with
    | hit ok => exact (miss ok).elim
    | progress enabled _ => exact enabled
  decrease s h miss t move := by
    have minimal := leastBudget_spec h
    generalize leastBudget step goal s = k at minimal ⊢
    cases minimal with
    | hit ok => exact (miss ok).elim
    | @progress n _ _ wins =>
      exact ⟨⟨n,wins t move⟩, Nat.lt_succ_of_le (wins t move).least_le⟩

theorem within_iff_ranking :
    Within step goal k x ↔ ∃ r : Ranking step goal, x ∈ r.region ∧ r.rank x ≤ k := by
  constructor
  · intro h
    exact ⟨minimumRanking step goal, ⟨k,h⟩, h.least_le⟩
  · rintro ⟨r,h,le⟩
    exact r.within h le

/-- Local branching up to the observation suffices to obtain one
budget for all remaining choices. No enumeration of the state space. -/
theorem inevitable_iff_bounded (finite :
    ∀ s, ReflTransGen (before step goal) x s → ¬goal s → {t | step s t}.Finite) :
    Inevitable step goal x ↔ ∃ n, Within step goal n x := by
  constructor
  · intro win
    induction win with
    | hit ok => exact ⟨0,.hit ok⟩
    | @progress s enabled _ ih =>
      by_cases ok : goal s
      · exact ⟨0,.hit ok⟩
      obtain ⟨bound,le⟩ := ((finite s .refl ok).image (leastBudget step goal)).bddAbove
      refine ⟨bound+1,.progress enabled fun t move => ?_⟩
      have child := ih t move fun u path => finite u (.head ⟨ok,move⟩ path)
      exact (leastBudget_spec child).mono (le ⟨t,move,rfl⟩)
  · rintro ⟨n,h⟩
    exact h.inevitable

theorem inevitable_iff_ranked (finite :
    ∀ s, ReflTransGen (before step goal) x s → ¬goal s → {t | step s t}.Finite) :
    Inevitable step goal x ↔ ∃ r : Ranking step goal, x ∈ r.region := by
  rw [inevitable_iff_bounded finite]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨minimumRanking step goal,k,h⟩
  · rintro ⟨r,h⟩
    exact ⟨r.rank x, r.within h le_rfl⟩

/-- The target may refine one source step by introducing silent work.
The relation can forget administrative data and change the carrier. -/
structure ProgressRefinement (step : X → X → Prop) (goal : X → Prop)
    (run : Y → Y → Prop) (done : Y → Prop) (rel : X → Y → Prop) (drops : Y → Y → Prop) : Prop where
  descending : WellFounded drops
  success : ∀ s u, rel s u → goal s → done u
  enabled : ∀ s u, rel s u → ¬done u → (∃ t, step s t) → ∃ v, run u v
  explain : ∀ s u v, rel s u → ¬done u → run u v →
    (rel s v ∧ drops v u) ∨ ∃ t, step s t ∧ rel t v

theorem ProgressRefinement.transfer {run : Y → Y → Prop} {done : Y → Prop}
    {rel : X → Y → Prop} {drops : Y → Y → Prop}
    (law : ProgressRefinement step goal run done rel drops)
    {u : Y} (win : Inevitable step goal x) (rep : rel x u) : Inevitable run done u := by
  induction win generalizing u with
  | hit ok => exact .hit (law.success _ _ rep ok)
  | @progress s enabled _ ih =>
    induction u using law.descending.induction with
    | h u smaller =>
      by_cases ok : done u
      · exact .hit ok
      refine .progress (law.enabled s u rep ok enabled) fun v e => ?_
      rcases law.explain s u v rep ok e with ⟨next,drop⟩ | ⟨t,move,next⟩
      · exact smaller v drop next
      · exact ih t move next

end Mettapedia.GSLT.InevitableObservation
