module

public import Mettapedia.Logic.WorldModel.DefiniteViews.DrawnView
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# A budget for being undecided

How should the prices of infinitely many questions be balanced?  Give question `k`, with `a k` possible
answers, any positive share `c k` of a budget, such that all shares together have a finite sum and `c k / log (a k)`
does not increase.  The exponents of `NestedWeights` can then be chosen such that on average at most
`(∑ c) * log (a k) / c k` changes begin at question `k`, for every source (`exists_agent_of_budget`).

So a question may be made as cheap as one likes at the expense of others, but never all of them: the price of question
`k` in units of `log (a k)` is the reciprocal of its share.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory
open scoped ENNReal Topology

universe uW uL uA

variable {A : ℕ → Type uA} [∀ q, Fintype (A q)]

/-- Shares of a budget for questions with at least two possible answers. -/
structure Budget (A : ℕ → Type uA) [∀ q, Fintype (A q)] where
  share : ℕ → ℝ
  positive : ∀ k, 0 < share k
  summable : Summable share
  two_answers : ∀ k, 2 ≤ Fintype.card (A k)
  falling : ∀ k, share (k + 1) / Real.log (Fintype.card (A (k + 1))) ≤ share k / Real.log (Fintype.card (A k))

namespace Budget

variable (b : Budget A)

/-- The logarithm of the number of possible answers to question `k`. -/
noncomputable def size (_ : Budget A) (k : ℕ) : ℝ := Real.log (Fintype.card (A k))

theorem size_pos (k : ℕ) : 0 < b.size k :=
  Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two (b.two_answers k)))

/-- How much one unit of entropy of the answer to question `k` counts. -/
noncomputable def rate (k : ℕ) : ℝ := b.share k / b.size k

theorem rate_pos (k : ℕ) : 0 < b.rate k := div_pos (b.positive k) (b.size_pos k)

/-- The shares of the questions from `k` on. -/
noncomputable def rest (k : ℕ) : ℝ := ∑' j, b.share (j + k)

theorem rest_eq (k : ℕ) : b.rest k = b.share k + b.rest (k + 1) := by
  have summable := (summable_nat_add_iff k).mpr b.summable
  rw [rest, summable.tsum_eq_zero_add, zero_add, rest]
  congr 1
  exact tsum_congr fun j => congrArg b.share (by ring)

theorem rest_nonneg (k : ℕ) : 0 ≤ b.rest k := tsum_nonneg fun _ => (b.positive _).le

/-- **The exponents that a budget gives.** -/
noncomputable def exponents : Exponents A where
  exponent k := b.rate (k + 1) / b.rate k
  bound k := Real.exp (b.rest (k + 1) / b.rate k)
  positive k := div_pos (b.rate_pos _) (b.rate_pos _)
  le_one k := (div_le_one (b.rate_pos k)).mpr (b.falling k)
  one_le_bound k := Real.one_le_exp (div_nonneg (b.rest_nonneg _) (b.rate_pos k).le)
  bounded k := by
    have card : (0 : ℝ) < Fintype.card (A (k + 1)) := by
      exact_mod_cast Nat.lt_of_lt_of_le two_pos (b.two_answers (k + 1))
    have here := (b.rate_pos k).ne'
    have next := (b.rate_pos (k + 1)).ne'
    have sized : b.size (k + 1) * b.rate (k + 1) = b.share (k + 1) := by
      rw [rate, mul_div_cancel₀ _ (b.size_pos (k + 1)).ne']
    rw [← Real.exp_log card, ← Real.exp_add, ← Real.exp_mul]
    refine le_of_eq (congrArg Real.exp ?_)
    change (b.size (k + 1) + b.rest (k + 2) / b.rate (k + 1)) * (b.rate (k + 1) / b.rate k) = _
    rw [b.rest_eq (k + 1), ← sized]
    field_simp

/-- What lies behind the first `k` questions counts less and less. -/
theorem tendsto_rest : Tendsto b.rest atTop (𝓝 0) := tendsto_sum_nat_add b.share

/-- What the levels below `k` cost: each the reciprocal of its share. -/
theorem priceBound_eq (k : ℕ) :
    priceBound b.exponents k = ∑ i ∈ Finset.range k, b.rest 0 * (b.size i / b.share i) := by
  have product (i : ℕ) : ∏ j ∈ Finset.range i, (b.exponents.exponent j)⁻¹ = b.rate 0 / b.rate i := by
    induction i with
    | zero => rw [Finset.prod_range_zero, div_self (b.rate_pos 0).ne']
    | succ i ih =>
      have := (b.rate_pos i).ne'
      rw [Finset.prod_range_succ, ih]
      change b.rate 0 / b.rate i * (b.rate (i + 1) / b.rate i)⁻¹ = _
      rw [inv_div, div_mul_div_cancel₀ this]
  have card : (0 : ℝ) < Fintype.card (A 0) := by
    exact_mod_cast Nat.lt_of_lt_of_le two_pos (b.two_answers 0)
  have start : Real.log (Fintype.card (A 0) * b.exponents.bound 0) = b.rest 0 / b.rate 0 := by
    have whole : b.exponents.bound 0 = Real.exp (b.rest 1 / b.rate 0) := rfl
    rw [whole, Real.log_mul card.ne' (Real.exp_pos _).ne']
    change b.size 0 + _ = _
    have sized : b.size 0 = b.share 0 / b.rate 0 := by
      rw [rate, div_div_cancel₀ (b.positive 0).ne']
    rw [Real.log_exp, b.rest_eq 0, sized, add_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have first := (b.rate_pos 0).ne'
  rw [start, product, div_mul_div_cancel₀ first, rate, div_div_eq_mul_div, mul_div_assoc]

end Budget

/-- **Any budget can be kept.**  For every choice of shares one agent with coins almost surely never contradicts what
it was told, almost surely settles on a view that is coherent so far on every source that is satisfiable so far, and
changes its answer to question `q` on average at most as often as the reciprocal shares of the questions up to `q`
allow. -/
theorem exists_agent_of_budget [∀ q, Nonempty (A q)] {World : Type uW} {Law : Type uL} (b : Budget A)
    (Sat : World → Law → Prop) (ask : World → ∀ q, A q) :
    ∃ R : RandomAgent.{uL, uA, uA} Law A, (∀ m, NeverContradicts Sat ask m R) ∧
      ∀ L : ℕ → Law, SatisfiableSoFar Sat L →
        (∀ᵐ outcome ∂R.coins, ∃ v, Settles (run (R.agent outcome) L) v ∧ CoherentSoFar Sat ask L v) ∧
        ∀ q, averagePrice R q L ≤
          ENNReal.ofReal (∑ i ∈ Finset.range (q + 1), (∑' j, b.share j) * (b.size i / b.share i)) := by
  refine ⟨drawnAgent b.exponents Sat ask, neverContradicts_drawnAgent _, fun L soFar =>
    ⟨settles_drawnAgent _ soFar, fun q => ?_⟩⟩
  refine (averagePrice_drawnAgent_le b.exponents soFar q).trans (le_of_eq ?_)
  rw [b.priceBound_eq]
  rfl

end Mettapedia.Logic.WorldModel.DefiniteViews
