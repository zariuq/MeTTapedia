module

public import Mettapedia.ProbabilityTheory.Basic

/-!
# Term logic in a probability space: the middle-term identity

A syllogism relates a subject `A`, a middle term `B` and a predicate `C`. In a probability space `(Ω, μ)` the
three are events, and the probability of the predicate given the subject decomposes over the middle term and its
complement. This is the law of total probability, conditioned on the subject:

  `P(C | A) = P(B | A) · P(C | A ∩ B) + P(Bᶜ | A) · P(C | A ∩ Bᶜ)`.

It holds in every finite measure space, with no independence assumption (`condProb_through_middle`). Writing
`c = P(B | A)`, `f = P(C | B)` and `q = P(C | Bᶜ)` (the base rate of the predicate outside the middle term) it reads

  `P(C | A) = c f + (1 − c) q + c d₁ + (1 − c) d₂`  (`condProb_eq_rule_add_departures`),

where `d₁ = P(C | A ∩ B) − P(C | B)` and `d₂ = P(C | A ∩ Bᶜ) − P(C | Bᶜ)` measure how far the middle term is from
screening the subject off from the predicate. When `A` and `C` are conditionally independent given `B` and given
`Bᶜ`, both vanish and `P(C | A) = c f + (1 − c) q` (`condProb_eq_rule_of_condIndep`). This is Jeffrey's rule of
conditioning on the partition `{B, Bᶜ}`, with conditional independence as its rigidity condition.

The three first-order rules of term logic are this one identity:
* deduction (premises `A → B`, `B → C`): `c` and `f` are the premises;
* induction (premises `B → A`, `B → C`): `c` comes from the premise `P(A | B)` by Bayes' rule in the form
  `P(B | A) = s / (s + κ)`, `s = P(A | B)`, `κ = μ(A \ B) / μ(B)` (`condProb_eq_odds_form`);
* abduction (premises `A → B`, `C → B`): `f` comes from `P(B | C)` in the same way.

What the premises leave open is the base rate `q` and, for induction and abduction, the size ratio `κ`. The base
rate is determined by the marginals (`condProb_compl_eq_of_marginals`). When it is unknown, the rule's value ranges
exactly over `[c f, c f + (1 − c)]` (`ruleValue_image`), and the midpoint is the unique estimate with the least
worst-case error, `(1 − c) / 2` (`ruleValue_midpoint_error_le`, `exists_ruleValue_error_ge`). An unknown context
is handled the same way: as a latent partition, by total probability over it (`condProb_eq_sum_over_partition`).

References: Goertzel, *The Mathematical Relationship Between PLN and NARS* (2026), Theorem 3.2, Propositions 3.4
and 3.5; Goertzel, *Optimal Approximations to PLN Truth-Value Formulas under Low Term-Probability Information*
(2026), Theorem 3.1(a); Jeffrey, *The Logic of Decision* (1965); Diaconis and Zabell, *Updating subjective
probability* (1982).
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.TermLogic

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

section Finite

variable [IsFiniteMeasure μ]

/-- The product of a conditional probability and the next one along a chain of events:
`P(B | A) · P(C | A ∩ B) = μ(C ∩ A ∩ B) / μ(A)`, in every case, including null events. -/
theorem condProb_mul_condProb_inter (A B C : Set Ω) :
    condProb μ B A * condProb μ C (A ∩ B) = μ.real (C ∩ (A ∩ B)) / μ.real A := by
  unfold condProb
  by_cases hAB : μ.real (A ∩ B) = 0
  · have hC : μ.real (C ∩ (A ∩ B)) = 0 := measureReal_mono_null inter_subset_right hAB
    simp [hAB, hC]
  · have hA : μ.real A ≠ 0 := by
      intro hA
      exact hAB (measureReal_mono_null inter_subset_left hA)
    rw [inter_comm B A]
    field_simp

/-- **The law of total probability through a middle term.** In every finite measure space and for every
measurable middle term `B`:
`P(C | A) = P(B | A) · P(C | A ∩ B) + P(Bᶜ | A) · P(C | A ∩ Bᶜ)`. No independence is assumed. -/
theorem condProb_through_middle (A C : Set Ω) {B : Set Ω} (hB : MeasurableSet B) :
    condProb μ C A = condProb μ B A * condProb μ C (A ∩ B) + condProb μ Bᶜ A * condProb μ C (A ∩ Bᶜ) := by
  rw [condProb_mul_condProb_inter, condProb_mul_condProb_inter, ← add_div]
  unfold condProb
  congr 1
  have h := measureReal_inter_add_sdiff (μ := μ) (s := C ∩ A) hB
  rw [sdiff_eq] at h
  rw [inter_assoc, inter_assoc] at h
  linarith

/-- The middle term and its complement share the subject: `P(Bᶜ | A) = 1 − P(B | A)` when `μ A ≠ 0`. -/
theorem condProb_compl (A : Set Ω) {B : Set Ω} (hB : MeasurableSet B) (hA : μ.real A ≠ 0) :
    condProb μ Bᶜ A = 1 - condProb μ B A := by
  unfold condProb
  have h := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  rw [sdiff_eq] at h
  rw [eq_sub_iff_add_eq, ← add_div, inter_comm Bᶜ A, inter_comm B A, add_comm, h, div_self hA]

/-- The departure of the middle term from screening the subject off from the predicate, inside the middle term:
`P(C | A ∩ B) − P(C | B)`. -/
noncomputable def departureInside (A B C : Set Ω) : ℝ := condProb μ C (A ∩ B) - condProb μ C B

/-- The same departure outside the middle term: `P(C | A ∩ Bᶜ) − P(C | Bᶜ)`. -/
noncomputable def departureOutside (A B C : Set Ω) : ℝ := condProb μ C (A ∩ Bᶜ) - condProb μ C Bᶜ

/-- **The rule form with its exact error.** With `c = P(B | A)`, `f = P(C | B)` and `q = P(C | Bᶜ)`,
`P(C | A) = c f + (1 − c) q + c d₁ + (1 − c) d₂`, the departures `d₁`, `d₂` from conditional independence given `B`
and given `Bᶜ` entering with the weights of the two cells. -/
theorem condProb_eq_rule_add_departures (A C : Set Ω) {B : Set Ω} (hB : MeasurableSet B) (hA : μ.real A ≠ 0) :
    condProb μ C A =
      condProb μ B A * condProb μ C B + (1 - condProb μ B A) * condProb μ C Bᶜ
        + condProb μ B A * departureInside μ A B C + (1 - condProb μ B A) * departureOutside μ A B C := by
  rw [condProb_through_middle μ A C hB, condProb_compl μ A hB hA]
  unfold departureInside departureOutside
  ring

/-- Conditional independence of the events `A` and `C` given the event `B`, in product form:
`μ(A ∩ C ∩ B) · μ(B) = μ(A ∩ B) · μ(C ∩ B)`. For `μ B ≠ 0` this is `P(A ∩ C | B) = P(A | B) · P(C | B)`. -/
def CondIndepGiven (A C B : Set Ω) : Prop :=
  μ.real (A ∩ C ∩ B) * μ.real B = μ.real (A ∩ B) * μ.real (C ∩ B)

/-- Under conditional independence given `B`, the departure inside `B` carries no weight: `P(B | A) · d₁ = 0`. -/
theorem condProb_mul_departureInside_eq_zero {A B C : Set Ω} (h : CondIndepGiven μ A C B) :
    condProb μ B A * departureInside μ A B C = 0 := by
  by_cases hAB : μ.real (A ∩ B) = 0
  · have : condProb μ B A = 0 := by
      unfold condProb; rw [inter_comm, hAB, zero_div]
    rw [this, zero_mul]
  · have hB : μ.real B ≠ 0 := fun hB => hAB (measureReal_mono_null inter_subset_right hB)
    have : departureInside μ A B C = 0 := by
      unfold departureInside condProb
      rw [sub_eq_zero, div_eq_div_iff hAB hB]
      unfold CondIndepGiven at h
      have hs : C ∩ (A ∩ B) = A ∩ C ∩ B := by ext x; simp [and_assoc, and_comm, and_left_comm]
      rw [hs, h, mul_comm]
    rw [this, mul_zero]

/-- **The rule of term logic.** If the middle term screens the subject off from the predicate (`A` and `C`
conditionally independent given `B` and given `Bᶜ`), then `P(C | A) = c f + (1 − c) q`. -/
theorem condProb_eq_rule_of_condIndep {A B C : Set Ω} (hB : MeasurableSet B) (hA : μ.real A ≠ 0)
    (hin : CondIndepGiven μ A C B) (hout : CondIndepGiven μ A C Bᶜ) :
    condProb μ C A = condProb μ B A * condProb μ C B + (1 - condProb μ B A) * condProb μ C Bᶜ := by
  have h1 := condProb_mul_departureInside_eq_zero μ hin
  have h2 : (1 - condProb μ B A) * departureOutside μ A B C = 0 := by
    rw [← condProb_compl μ A hB hA]
    exact condProb_mul_departureInside_eq_zero μ hout
  rw [condProb_eq_rule_add_departures μ A C hB hA, h1, h2]
  ring

/-- The size ratio of the subject outside the middle term to the middle term, `κ = μ(A \ B) / μ(B)`
("size ratio" in Goertzel 2026): the one quantity besides a premise `P(A | B)` that determines `P(B | A)`. -/
noncomputable def sizeRatio (A B : Set Ω) : ℝ := μ.real (A \ B) / μ.real B

/-- **Bayes' rule in the form `P(B | A) = s / (s + κ)`**, with `s = P(A | B)` and `κ` the size ratio. This turns
the premise `B → A` of an induction into the weight `c` of the rule, and the premise `C → B` of an abduction into
its frequency `f`. -/
theorem condProb_eq_odds_form (A : Set Ω) {B : Set Ω} (hB : MeasurableSet B) (hBpos : μ.real B ≠ 0) :
    condProb μ B A = condProb μ A B / (condProb μ A B + sizeRatio μ A B) := by
  unfold condProb sizeRatio
  rw [← add_div, inter_comm B A, div_div_div_cancel_right₀ hBpos, measureReal_inter_add_sdiff (μ := μ) (s := A) hB]

end Finite

section Probability

variable [IsProbabilityMeasure μ]

/-- **The base rate outside the middle term from the marginals**:
`P(C | Bᶜ) = (P(C) − P(B) P(C | B)) / (1 − P(B))`. This is the quantity PLN computes from term probabilities. -/
theorem condProb_compl_eq_of_marginals (C : Set Ω) {B : Set Ω} (hB : MeasurableSet B) :
    condProb μ C Bᶜ = (μ.real C - μ.real B * condProb μ C B) / (1 - μ.real B) := by
  have hcompl : μ.real Bᶜ = 1 - μ.real B := by rw [measureReal_compl hB, probReal_univ]
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := C) hB
  rw [sdiff_eq] at hsplit
  have hprod : μ.real B * condProb μ C B = μ.real (C ∩ B) := by
    unfold condProb
    by_cases h : μ.real B = 0
    · rw [h, zero_mul]; exact (measureReal_mono_null inter_subset_right h).symm
    · field_simp
  rw [hprod]
  unfold condProb
  rw [hcompl, ← hsplit, add_sub_cancel_left]

end Probability

section Partition

variable [IsFiniteMeasure μ]

/-- **An unknown context, by total probability over it.** For a finite family of pairwise disjoint measurable
contexts `K i` covering the space, `P(C | A) = Σ_i P(K i | A) · P(C | A ∩ K i)`: each context's own answer,
weighted by how probable the context is given the subject. A reasoner that does not know its context marginalizes
over the contexts it considers possible; the middle-term identity is the case of the two contexts `B`, `Bᶜ`. -/
theorem condProb_eq_sum_over_partition {ι : Type*} (s : Finset ι) (K : ι → Set Ω)
    (hd : (s : Set ι).PairwiseDisjoint K) (hm : ∀ i ∈ s, MeasurableSet (K i)) (hcover : (⋃ i ∈ s, K i) = univ)
    {A C : Set Ω} (hA : MeasurableSet A) (hC : MeasurableSet C) :
    condProb μ C A = ∑ i ∈ s, condProb μ (K i) A * condProb μ C (A ∩ K i) := by
  simp_rw [condProb_mul_condProb_inter, ← Finset.sum_div]
  unfold condProb
  congr 1
  have hcov : C ∩ A = ⋃ i ∈ s, C ∩ (A ∩ K i) := by
    rw [← inter_iUnion₂, ← inter_iUnion₂, hcover, inter_univ]
  rw [hcov, measureReal_biUnion_finset]
  · intro i hi j hj hij
    exact Disjoint.mono (inter_subset_right.trans inter_subset_right)
      (inter_subset_right.trans inter_subset_right) (hd hi hj hij)
  · intro i hi
    exact hC.inter (hA.inter (hm i hi))

end Partition

/-! ## The rule's value when the base rate is unknown -/

/-- The value of the rule, `c f + (1 − c) q`. -/
def ruleValue (c f q : ℝ) : ℝ := c * f + (1 - c) * q

/-- For `c ≤ 1` and `q ∈ [0, 1]` the value lies in `[c f, c f + (1 − c)]`. -/
theorem ruleValue_mem_Icc {c f q : ℝ} (hc1 : c ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ruleValue c f q ∈ Icc (c * f) (c * f + (1 - c)) := by
  unfold ruleValue
  constructor <;> nlinarith

/-- **The exact range over an unknown base rate**: as `q` runs over `[0, 1]`, the value runs over exactly
`[c f, c f + (1 − c)]`. -/
theorem ruleValue_image {c f : ℝ} (hc1 : c ≤ 1) :
    ruleValue c f '' Icc 0 1 = Icc (c * f) (c * f + (1 - c)) := by
  ext v
  constructor
  · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
    exact ruleValue_mem_Icc hc1 hq0 hq1
  · rintro ⟨hv0, hv1⟩
    rcases hc1.eq_or_lt with h1 | h1
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      subst h1
      unfold ruleValue
      linarith
    · have hpos : 0 < 1 - c := by linarith
      refine ⟨(v - c * f) / (1 - c), ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      unfold ruleValue
      field_simp
      ring

/-- The midpoint of the range, `c f + (1 − c) / 2`, errs by at most `(1 − c) / 2` whatever the base rate. -/
theorem ruleValue_midpoint_error_le {c f q : ℝ} (hc1 : c ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |(c * f + (1 - c) / 2) - ruleValue c f q| ≤ (1 - c) / 2 := by
  unfold ruleValue
  rw [abs_le]
  constructor <;> nlinarith

/-- **No estimate does better in the worst case.** Every estimate `e` errs by at least `(1 − c) / 2` at one of the
extreme base rates `q = 0` or `q = 1`. With the previous theorem: the midpoint is the minimax estimate of `P(C | A)`
when the base rate is unknown, with worst-case error `(1 − c) / 2`. -/
theorem exists_ruleValue_error_ge (c f e : ℝ) :
    ∃ q ∈ ({0, 1} : Set ℝ), (1 - c) / 2 ≤ |e - ruleValue c f q| := by
  unfold ruleValue
  by_cases h : e ≤ c * f + (1 - c) / 2
  · refine ⟨1, by simp, ?_⟩
    rw [abs_sub_comm]
    exact le_abs.mpr (Or.inl (by linarith))
  · refine ⟨0, by simp, ?_⟩
    exact le_abs.mpr (Or.inl (by linarith))

end Mettapedia.ProbabilityTheory.TermLogic
