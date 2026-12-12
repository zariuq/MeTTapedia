module

public import Mettapedia.Logic.Metaphysics.FiniteShadowSafety
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Equal long-run shares leave every finite allocation open

Each slot serves exactly one of two recipients. The difference between the
two cumulative counts is sublinear exactly when its ratio to the number
of slots tends to zero. Every prescribed finite history, followed by either
next allocation, can satisfy this objective. The proof appends a strictly
alternating tail. Finite protection against neglect is a separate condition.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Ethics.AsymptoticChoice
open Mettapedia.Logic.Metaphysics.Ultrainfinite

def difference (s : BitStream) : ℕ → ℤ
  | 0 => 0
  | n+1 => difference s n + if s n then 1 else -1

/-- The imbalance is twice the actual number of visits to the first
recipient in the observed word, minus the number of available slots. -/
theorem difference_eq_count (s : BitStream) (n : ℕ) :
    difference s n = 2 * ((Logic.StreamPrefix.wordAt s n).count true : ℤ) - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [difference,Logic.StreamPrefix.prefix_succ,ih,List.count_append]
    cases s n <;> simp <;> omega

/-- Integer formulation of vanishing relative disparity: eventually its
absolute value divided by elapsed slots is at most 1/k for every k > 0. -/
def EqualShares : Set BitStream := {s | ∀ k : ℕ, ∃ N, ∀ n ≥ N, k * (difference s n).natAbs ≤ n}

/-- The integer test is precisely equality of the two limiting shares in
this one-slot schedule, expressed as vanishing relative disparity. -/
theorem equalShares_iff_vanishing (s : BitStream) :
    s ∈ EqualShares ↔ Filter.Tendsto (fun n : ℕ => ((difference s n).natAbs : ℝ) / n)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro balanced ε positive
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / ε)
    have kpos : (0 : ℝ) < k := (one_div_pos.mpr positive).trans hk
    have small : 1 / (k : ℝ) < ε := (one_div_lt kpos positive).mpr hk
    obtain ⟨N,limit⟩ := balanced k
    refine ⟨N+1, fun n hn => ?_⟩
    have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have bound : (k : ℝ) * (difference s n).natAbs ≤ n := by exact_mod_cast limit n (by omega)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    apply lt_of_le_of_lt _ small
    apply (div_le_div_iff₀ npos kpos).mpr
    simpa [mul_comm] using bound
  · intro tends k
    have kpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨N,limit⟩ := tends (1 / ((k : ℝ) + 1)) (one_div_pos.mpr kpos)
    refine ⟨N+1, fun n hn => ?_⟩
    have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := limit n (by omega)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
    have bound := (div_lt_div_iff₀ npos kpos).mp h
    have result : (k : ℝ) * (difference s n).natAbs ≤ n := by
      nlinarith [show (0 : ℝ) ≤ (difference s n).natAbs by positivity]
    exact_mod_cast result

private def alternating (first : Bool) : BitStream
  | 0 => first
  | n+1 => !(alternating first n)

private theorem pair_balance (s : BitStream) (i : ℕ) (next : s (i+1) = !(s i)) :
    difference s (i+2) = difference s i := by
  simp only [difference, next]
  cases s i <;> simp

private theorem completion_balanced {n : ℕ} (p : Fin n → Bool) (first : Bool) :
    splice p (alternating first) ∈ EqualShares := by
  let s := splice p (alternating first)
  have pair (j : ℕ) : difference s (2*j+n) = difference s n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2*(j+1)+n = (2*j+n)+2 by omega, pair_balance,ih]
      change splice p _ (2*j+n+1) = !(splice p _ (2*j+n))
      rw [show 2*j+n+1 = (2*j+1)+n by omega, splice_add,splice_add]
      rfl
  intro k
  refine ⟨max n (k * ((difference s n).natAbs + 1)),?_⟩
  intro t large
  have hn := (Nat.le_max_left n _).trans large
  have cap := (Nat.le_max_right n _).trans large
  suffices h : (difference s t).natAbs ≤ (difference s n).natAbs + 1 from
    (Nat.mul_le_mul_left k h).trans cap
  let j := (t-n)/2
  have split : t = 2*j+n ∨ t = (2*j+n)+1 := by dsimp [j]; omega
  rcases split with h | h
  · rw [h,pair]
    omega
  · rw [h,difference,pair]
    refine (Int.natAbs_add_le ..).trans ?_
    cases s (2*j+n) <;> simp

/-- Even the very next visit is free after *every* finite history when the
only requirement is equal long-run service. -/
theorem either_next {n : ℕ} (past : Fin n → Bool) (who : Bool) :
    ∃ run ∈ EqualShares, depth n run = past ∧ run n = who := by
  refine ⟨splice past (alternating who),completion_balanced past who,depth_splice ..,?_⟩
  simpa only [Nat.zero_add,alternating] using splice_add past (alternating who) 0

theorem upper_shadow_full (n : ℕ) : upperShadow EqualShares n = ⊤ := by
  apply top_unique
  intro s _
  obtain ⟨run,balanced,same,_⟩ := either_next (depth n s) true
  exact ⟨run,balanced,same⟩

theorem always_one_fails : (fun _ => true) ∉ EqualShares := by
  have count (n : ℕ) : difference (fun _ => true) n = (n : ℤ) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [difference,ih]
  intro fair
  obtain ⟨N,limit⟩ := fair 2
  have h := limit (N+1) (by omega)
  simp only [count,Int.natAbs_natCast] at h
  omega

/-- Equal asymptotic attention supplies no uniform deadline for a first
visit to either person. The same allocation rule can be strengthened by a
separate finite waiting-time commitment when that protection is intended. -/
theorem arbitrary_initial_wait (n : ℕ) (who : Bool) :
    ∃ run ∈ EqualShares, (∀ i < n, run i = !who) ∧ run n = who := by
  obtain ⟨run,balanced,past,next⟩ := either_next (n := n) (fun _ => !who) who
  exact ⟨run,balanced,fun i hi => congrFun past ⟨i,hi⟩,next⟩

theorem no_exact_prefix_veto :
    ¬ ∃ keep : List Bool → Prop, ∀ x, GSLT.HistoryResolver.InfiniteRuns.survives keep x ↔ x ∈ EqualShares := by
  intro veto
  have exactShadows := (veto_iff_exact_shadows EqualShares).mp veto
  apply always_one_fails
  rw [← exactShadows]
  exact Set.mem_iInter.mpr fun n => by rw [upper_shadow_full]; trivial

end Mettapedia.Ethics.AsymptoticChoice
