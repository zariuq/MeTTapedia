module

public import Mettapedia.Logic.WorldModel.DefiniteViews.GradedView
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The most undecided belief that respects the laws

The weights of `NestedWeights` come from a principle.  Measure how undecided a graded view is about question
`k` by the entropy of its answer given the answers before, and let question `k` count with the share
`E.share k`, the product of the first `k` exponents.  Among all graded views that give probability zero to
whatever the laws exclude, `beliefView` has the largest weighted sum of these entropies.

* `sum_entropy_le`: no graded view on `K` exceeds `log (mass E K root)`, whatever the number of questions.
* `tendsto_sum_entropy_belief`: `beliefView` reaches this number in the limit.
* `Budget.shares_small`: this applies to every `Budget`.
* `graded_drawnAgent`: `beliefView` is what the drawing agent of `DrawnView` believes before it tosses its
  coins.  In particular `budgetBelief`, which moves so little, is the most undecided belief for its budget
  (`budgetBelief_eq`).

So the price of an answer has a simple reading.  Laws can only lower the largest possible entropy, it starts
at `log (a 0 * bound 0)` or below and never falls below zero, and every change of the belief costs some of it.
For finitely many questions all this is known: X. Bai, C. Coester, R. Cosson (*Unweighted layered graph
traversal*, SODA 2025, Lemma 2.2) and A. R. Asadi, E. Abbe (*Maximum multiscale entropy and neural network
regularization*, 2020, Theorem 1).  Here there are infinitely many.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory
open scoped Topology

universe uW uL uA

variable {A : ℕ → Type uA} [∀ q, Fintype (A q)] {K : Set (∀ q, A q)}

/-- **The entropy of the answer to question `k`**, given the answers before it. -/
noncomputable def GradedView.entropy (g : GradedView A) (k : ℕ) : ℝ :=
  ∑ v : ∀ i : Fin (k + 1), A i, g.probability v * Real.log (g.probability (shorten v) / g.probability v)

/-- The graded view gives a positive probability only to beginnings of views in `K`. -/
def GradedView.Within (g : GradedView A) (K : Set (∀ q, A q)) : Prop :=
  ∀ {k : ℕ} (v : ∀ i : Fin k, A i), g.probability v ≠ 0 → Begins K v

/-- How much question `k` counts. -/
noncomputable def Exponents.share (E : Exponents A) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, E.exponent i

theorem Exponents.share_succ (E : Exponents A) (k : ℕ) : E.share (k + 1) = E.share k * E.exponent k :=
  Finset.prod_range_succ _ _

theorem Exponents.share_nonneg (E : Exponents A) (k : ℕ) : 0 ≤ E.share k :=
  Finset.prod_nonneg fun i _ => (E.positive i).le

variable (E : Exponents A)

/-- The belief of `NestedWeights` as a graded view. -/
noncomputable def beliefView (nonempty : K.Nonempty) : GradedView A where
  probability := belief E K
  nonneg := belief_nonneg E
  total _ := rfl
  consistent := sum_belief_extensions E nonempty

theorem beliefView_within (nonempty : K.Nonempty) : (beliefView E nonempty).Within K := by
  intro k v positive
  by_contra none
  cases k with
  | zero => exact none (nonempty.imp fun x member => ⟨member, funext fun i => i.elim0⟩)
  | succ k => exact positive (belief_eq_zero E none)

/-- The average logarithm of the mass behind the first `k` answers. -/
noncomputable def GradedView.potential (g : GradedView A) (K : Set (∀ q, A q)) (k : ℕ) : ℝ :=
  ∑ u : ∀ i : Fin k, A i, g.probability u * Real.log (mass E K u)

variable {E}

theorem GradedView.sum_probability (g : GradedView A) (k : ℕ) : ∑ u : ∀ i : Fin k, A i, g.probability u = 1 := by
  classical
  induction k with
  | zero => rw [Fintype.sum_unique, g.total]
  | succ k ih =>
    rw [← ih, ← Finset.sum_fiberwise Finset.univ (fun v : ∀ i : Fin (k + 1), A i => shorten v)]
    exact Finset.sum_congr rfl fun u _ => g.consistent u

theorem GradedView.potential_nonneg {g : GradedView A} (within : g.Within K) (k : ℕ) :
    0 ≤ g.potential E K k := by
  refine Finset.sum_nonneg fun u _ => ?_
  by_cases zero : g.probability u = 0
  · rw [zero, zero_mul]
  · exact mul_nonneg (g.nonneg u) (Real.log_nonneg (one_le_mass E (within u zero)))

theorem GradedView.potential_le {g : GradedView A} (within : g.Within K) (k : ℕ) :
    g.potential E K k ≤ Real.log (Fintype.card (A k) * E.bound k) := by
  calc g.potential E K k
      ≤ ∑ u : ∀ i : Fin k, A i, g.probability u * Real.log (Fintype.card (A k) * E.bound k) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases zero : g.probability u = 0
        · rw [zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le
            (one_le_mass E (within u zero))) (mass_le E u)) (g.nonneg u)
    _ = _ := by rw [← Finset.sum_mul, g.sum_probability, one_mul]

/-- The logarithm of a weight is the exponent times the logarithm of the mass. -/
theorem log_weight {k : ℕ} {v : ∀ i : Fin (k + 1), A i} (begins : Begins K v) :
    Real.log (weight E K v) = E.exponent k * Real.log (mass E K v) := by
  rw [weight_eq, Real.log_rpow (zero_lt_one.trans_le (one_le_mass E begins))]

/-- **Gibbs' inequality at one question**: undecidedness about the answer, together with what lies behind it,
is at most the logarithm of the mass. -/
theorem GradedView.entropy_add_le {g : GradedView A} (within : g.Within K) (k : ℕ) :
    g.entropy k + E.exponent k * g.potential E K (k + 1) ≤ g.potential E K k := by
  classical
  -- for one way to answer: `log x ≤ x - 1`
  have each {u : ∀ i : Fin k, A i} {v : ∀ i : Fin (k + 1), A i} (continues : shorten v = u) :
      g.probability v * Real.log (g.probability (shorten v) / g.probability v) +
          E.exponent k * (g.probability v * Real.log (mass E K v)) ≤
        g.probability v * Real.log (mass E K u) +
          (weight E K v * (g.probability u / mass E K u) - g.probability v) := by
    subst continues
    have rest : 0 ≤ weight E K v * (g.probability (shorten v) / mass E K (shorten v)) :=
      mul_nonneg (weight_nonneg E v) (div_nonneg (g.nonneg _) (mass_nonneg E _))
    rcases (g.nonneg v).eq_or_lt with zero | positive
    · rw [← zero]
      simpa using rest
    have begins := within v positive.ne'
    have before : 0 < g.probability (shorten v) := positive.trans_le (by
      rw [← g.consistent (shorten v)]
      exact Finset.single_le_sum (f := fun v => g.probability v) (fun v _ => g.nonneg v)
        (mem_extensions.mpr rfl))
    have heavy : 0 < weight E K v := zero_lt_one.trans_le (one_le_weight E begins)
    have large : 0 < mass E K (shorten v) := zero_lt_one.trans_le (one_le_mass E begins.shorten)
    let x : ℝ := weight E K v * (g.probability (shorten v) / mass E K (shorten v)) / g.probability v
    have positive_x : 0 < x := div_pos (mul_pos heavy (div_pos before large)) positive
    have split : Real.log (g.probability (shorten v) / g.probability v) + Real.log (weight E K v) =
        Real.log (mass E K (shorten v)) + Real.log x := by
      rw [← Real.log_mul (div_pos before positive).ne' heavy.ne', ← Real.log_mul large.ne' positive_x.ne']
      congr 1
      simp only [x]
      field_simp
    have small := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos positive_x) positive.le
    have cancel : g.probability v * x = weight E K v * (g.probability (shorten v) / mass E K (shorten v)) :=
      mul_div_cancel₀ _ positive.ne'
    calc _ = g.probability v * (Real.log (g.probability (shorten v) / g.probability v) +
          Real.log (weight E K v)) := by rw [log_weight begins]; ring
      _ = g.probability v * Real.log (mass E K (shorten v)) + g.probability v * Real.log x := by
          rw [split]; ring
      _ ≤ _ := by
          rw [mul_sub, cancel, mul_one] at small
          linarith
  have group (u : ∀ i : Fin k, A i) : ∑ v ∈ extensions u,
      (g.probability v * Real.log (g.probability (shorten v) / g.probability v) +
        E.exponent k * (g.probability v * Real.log (mass E K v))) ≤
      g.probability u * Real.log (mass E K u) := by
    refine (Finset.sum_le_sum fun v member => each (mem_extensions.mp member)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, g.consistent u]
    change _ + (mass E K u * (g.probability u / mass E K u) - g.probability u) = _
    by_cases zero : g.probability u = 0
    · simp [zero]
    · rw [mul_div_cancel₀ _ (zero_lt_one.trans_le (one_le_mass E (within u zero))).ne', sub_self, add_zero]
  calc g.entropy k + E.exponent k * g.potential E K (k + 1)
      = ∑ v : ∀ i : Fin (k + 1), A i,
          (g.probability v * Real.log (g.probability (shorten v) / g.probability v) +
            E.exponent k * (g.probability v * Real.log (mass E K v))) := by
        rw [GradedView.entropy, GradedView.potential, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ u : ∀ i : Fin k, A i, ∑ v ∈ extensions u,
          (g.probability v * Real.log (g.probability (shorten v) / g.probability v) +
            E.exponent k * (g.probability v * Real.log (mass E K v))) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ ≤ g.potential E K k := Finset.sum_le_sum fun u _ => group u

/-- For the belief of `NestedWeights` this is an equality. -/
theorem entropy_belief_add_eq (nonempty : K.Nonempty) (k : ℕ) :
    (beliefView E nonempty).entropy k + E.exponent k * (beliefView E nonempty).potential E K (k + 1) =
      (beliefView E nonempty).potential E K k := by
  classical
  have each (v : ∀ i : Fin (k + 1), A i) :
      belief E K v * Real.log (belief E K (shorten v) / belief E K v) +
        E.exponent k * (belief E K v * Real.log (mass E K v)) =
      belief E K v * Real.log (mass E K (shorten v)) := by
    by_cases zero : belief E K v = 0
    · simp [zero]
    have begins := beliefView_within E nonempty v zero
    have heavy : 0 < weight E K v := zero_lt_one.trans_le (one_le_weight E begins)
    have large : 0 < mass E K (shorten v) := zero_lt_one.trans_le (one_le_mass E begins.shorten)
    have before : belief E K (shorten v) ≠ 0 := fun none => zero (by rw [belief, none, zero_mul])
    have ratio : belief E K (shorten v) / belief E K v = mass E K (shorten v) / weight E K v := by
      rw [belief]
      field_simp
    rw [ratio, Real.log_div large.ne' heavy.ne', log_weight begins]
    ring
  rw [GradedView.entropy, GradedView.potential, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc _ = ∑ v : ∀ i : Fin (k + 1), A i, belief E K v * Real.log (mass E K (shorten v)) :=
        Finset.sum_congr rfl fun v _ => each v
    _ = ∑ u : ∀ i : Fin k, A i, ∑ v ∈ extensions u, belief E K v * Real.log (mass E K (shorten v)) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_congr rfl fun v member => by rw [mem_extensions.mp member], ← Finset.sum_mul]
        exact congrArg (· * Real.log (mass E K u)) (sum_belief_extensions E nonempty u)

/-- The only way to answer no question. -/
def noAnswers : ∀ i : Fin 0, A i := fun i => i.elim0

theorem GradedView.potential_zero (g : GradedView A) :
    g.potential E K 0 = Real.log (mass E K (noAnswers (A := A))) := by
  rw [GradedView.potential, Fintype.sum_eq_single noAnswers fun u other =>
    absurd (funext fun i => i.elim0) other, g.total, one_mul]

/-- **No graded view on `K` is more undecided**: its entropies, weighted with the shares of the questions, add
up to at most the logarithm of the mass of everything that is possible. -/
theorem sum_entropy_le {g : GradedView A} (within : g.Within K) (J : ℕ) :
    ∑ k ∈ Finset.range J, E.share k * g.entropy k ≤ Real.log (mass E K (noAnswers (A := A))) := by
  have run (J : ℕ) : ∑ k ∈ Finset.range J, E.share k * g.entropy k + E.share J * g.potential E K J ≤
      Real.log (mass E K (noAnswers (A := A))) := by
    induction J with
    | zero => simp [Exponents.share, g.potential_zero]
    | succ J ih =>
      have step := mul_le_mul_of_nonneg_left (GradedView.entropy_add_le (E := E) within J) (E.share_nonneg J)
      rw [Finset.sum_range_succ, E.share_succ]
      linarith
  have rest := mul_nonneg (E.share_nonneg J) (GradedView.potential_nonneg (E := E) within J)
  linarith [run J]

/-- **The belief of `NestedWeights` reaches this number**, if what is left behind the first questions counts
less and less. -/
theorem tendsto_sum_entropy_belief (nonempty : K.Nonempty)
    (small : Tendsto (fun J => E.share J * Real.log (Fintype.card (A J) * E.bound J)) atTop (𝓝 0)) :
    Tendsto (fun J => ∑ k ∈ Finset.range J, E.share k * (beliefView E nonempty).entropy k) atTop
      (𝓝 (Real.log (mass E K (noAnswers (A := A))))) := by
  let g := beliefView E nonempty
  have within : g.Within K := beliefView_within E nonempty
  have run (J : ℕ) : ∑ k ∈ Finset.range J, E.share k * g.entropy k =
      Real.log (mass E K (noAnswers (A := A))) - E.share J * g.potential E K J := by
    induction J with
    | zero => simp [Exponents.share, g.potential_zero]
    | succ J ih =>
      have step : E.share J * (g.entropy J + E.exponent J * g.potential E K (J + 1)) =
          E.share J * g.potential E K J := congrArg (E.share J * ·) (entropy_belief_add_eq nonempty J)
      rw [Finset.sum_range_succ, ih, E.share_succ]
      linarith
  have rest : Tendsto (fun J => E.share J * g.potential E K J) atTop (𝓝 0) :=
    squeeze_zero (fun J => mul_nonneg (E.share_nonneg J) (GradedView.potential_nonneg within J))
      (fun J => mul_le_mul_of_nonneg_left (GradedView.potential_le within J) (E.share_nonneg J)) small
  have whole := (tendsto_const_nhds (x := Real.log (mass E K (noAnswers (A := A))))).sub rest
  rw [sub_zero] at whole
  exact whole.congr fun J => (run J).symm

/-- For the exponents of a budget the shares fall fast enough. -/
theorem Budget.shares_small (b : Budget A) : Tendsto (fun J => b.exponents.share J *
    Real.log (Fintype.card (A J) * b.exponents.bound J)) atTop (𝓝 0) := by
  have share (J : ℕ) : b.exponents.share J = b.rate J / b.rate 0 := by
    induction J with
    | zero => rw [Exponents.share, Finset.prod_range_zero, div_self (b.rate_pos 0).ne']
    | succ J ih =>
      have := (b.rate_pos J).ne'
      rw [Exponents.share_succ, ih]
      change b.rate J / b.rate 0 * (b.rate (J + 1) / b.rate J) = _
      field_simp
  have value (J : ℕ) : b.exponents.share J * Real.log (Fintype.card (A J) * b.exponents.bound J) =
      b.rest J / b.rate 0 := by
    have card : (0 : ℝ) < Fintype.card (A J) := by
      exact_mod_cast Nat.lt_of_lt_of_le two_pos (b.two_answers J)
    have whole : b.exponents.bound J = Real.exp (b.rest (J + 1) / b.rate J) := rfl
    have sized : b.size J = b.share J / b.rate J := by
      rw [Budget.rate, div_div_cancel₀ (b.positive J).ne']
    have here := (b.rate_pos J).ne'
    rw [share, whole, Real.log_mul card.ne' (Real.exp_pos _).ne', Real.log_exp]
    change b.rate J / b.rate 0 * (b.size J + _) = _
    rw [sized, b.rest_eq J]
    field_simp
  simp only [value]
  simpa using b.tendsto_rest.div_const (b.rate 0)

section Agent

variable [∀ q, Nonempty (A q)] {World : Type uW} {Law : Type uL} {Sat : World → Law → Prop}
  {ask : World → ∀ q, A q}

/-- **What the drawing agent believes before it tosses its coins** is the belief of `NestedWeights`. -/
theorem graded_drawnAgent {laws : List Law} (nonempty : (possible Sat laws).Nonempty) {m : ℕ}
    (p : ∀ i : Fin m, A i) : ((drawnAgent E Sat ask).graded laws).probability p =
      (beliefView E (nonempty.image ask)).probability p := by
  let K : Set (∀ q, A q) := ask '' possible Sat laws
  have some_view : K.Nonempty := nonempty.image ask
  have same : {draws : Draws A | beginning m (drawnView E K draws) = p} =ᵐ[drawsMeasure A]
      {draws | held E K draws m = p} := by
    filter_upwards [ae_beginning_drawnView E some_view] with draws view
    exact Eq.to_iff (congrArg (· = p) (view m))
  change (drawsMeasure A {draws : Draws A | beginning m (drawnView E K draws) = p}).toReal = belief E K p
  rw [measure_congr same, prob_held E some_view, ENNReal.toReal_ofReal (belief_nonneg E p)]

/-- **The belief that moves so little is the most undecided one.**  On whole groups of `2, 4, 8, …` questions
`budgetBelief` is the belief of largest entropy, weighted with the shares of `doublingBudget`. -/
theorem budgetBelief_eq {Sat : World → Law → Prop} {ask : World → ℕ → Bool} {laws : List Law}
    (nonempty : (possible Sat laws).Nonempty) (q : ℕ) (y : Bool) :
    (budgetBelief Sat ask laws).answer q y =
      ∑ p : ∀ i : Fin (groupOf doubling_pos q + 1), GroupAnswer i
        with p (Fin.last _) (positionOf doubling_pos q) = y,
        (beliefView doublingBudget.exponents (nonempty.image (askGroups doubling ask))).probability p := by
  classical
  let R := drawnAgent doublingBudget.exponents Sat (askGroups doubling ask)
  rw [budgetBelief, RandomAgent.graded_answer]
  change R.coins.real {outcome | R.agent outcome laws (groupOf doubling_pos q) (positionOf doubling_pos q) = y} = _
  have each (p : ∀ i : Fin (groupOf doubling_pos q + 1), GroupAnswer i) :
      (beliefView doublingBudget.exponents (nonempty.image (askGroups doubling ask))).probability p =
        R.coins.real {outcome | beginning _ (R.agent outcome laws) = p} :=
    (graded_drawnAgent (ask := askGroups doubling ask) nonempty p).symm
  rw [Finset.sum_congr rfl fun p _ => each p, ← measureReal_biUnion_finset
    (fun v _ v' _ different => Set.disjoint_left.mpr fun outcome here there =>
      different ((show beginning _ (R.agent outcome laws) = v from here).symm.trans there))
    fun v _ => R.measurableSet_beginning laws v]
  congr 1
  ext outcome
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, exists_prop]
  constructor
  · intro equal
    exact ⟨beginning (groupOf doubling_pos q + 1) (R.agent outcome laws), equal, rfl⟩
  · rintro ⟨v, equal, rfl⟩
    exact equal

end Agent

end Mettapedia.Logic.WorldModel.DefiniteViews
