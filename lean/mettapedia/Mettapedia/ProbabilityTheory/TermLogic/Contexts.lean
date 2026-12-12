module

public import Mettapedia.ProbabilityTheory.TermLogic.MiddleTerm
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Term logic with an implicit context

A node (term) probability is a frequency in a context: `P(raven)` is the proportion of ravens among the entities a
context ranges over, as some observer encounters them. Different contexts give different values, and a reasoner
rarely knows its context completely. Here the context is a latent partition `K` of the space, one cell per
context the reasoner considers possible. Every probability is then a mixture over contexts
(`condProb_eq_sum_over_partition`), and three facts follow.

* **Which context an observation belongs to** is inferred by Bayes' rule over the contexts
  (`condProb_context_eq_bayes`). An observation that is improbable in the context the reasoner assumed moves its
  belief toward another context. This is how a reasoner can judge that an observation does not apply to the world
  model it is using.
* **Independence that holds within each context can fail in the pooled space.** If the middle term screens the
  subject off from the predicate within every context, its departure from screening off in the pooled space is
  exactly `Σ_k (P(K_k | A ∩ B) − P(K_k | B)) · P(C | B ∩ K_k)` (`departureInside_eq_context_confounding`): the
  subject is evidence about the context, and the contexts disagree about the predicate. This is confounding by the
  context, and Simpson's paradox is its extreme form. It vanishes when the subject carries no information about the
  context, or when the contexts agree.
* The negative control (`pooledPopulation`) is a population of four in two contexts, where screening off holds in
  each and the pooled departure is `1/2`.

The node probabilities of a context are then quantities of the model: `μ(B ∩ K_k) / μ(K_k)` varies with `k`, and
the reasoner's belief about them is its belief about the context.

References: Simpson, *The interpretation of interaction in contingency tables* (1951); Pearl, *Causality* (2009),
§6.1 on confounding and Simpson's paradox; Reichenbach, *The Theory of Probability* (1949), §72, on the reference
class.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.TermLogic

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

section Finite

variable [IsFiniteMeasure μ]

/-- **Bayes' rule over the contexts.** The probability that the context is `K i`, given an observation `O`, is
`P(O | K i) · μ(K i)` normalized over the contexts. -/
theorem condProb_context_eq_bayes {ι : Type*} (s : Finset ι) (K : ι → Set Ω)
    (hd : (s : Set ι).PairwiseDisjoint K) (hm : ∀ i ∈ s, MeasurableSet (K i)) (hcover : (⋃ i ∈ s, K i) = univ)
    {O : Set Ω} (hO : MeasurableSet O) {i : ι} :
    condProb μ (K i) O = condProb μ O (K i) * μ.real (K i) / ∑ j ∈ s, condProb μ O (K j) * μ.real (K j) := by
  have hjoint : ∀ j, condProb μ O (K j) * μ.real (K j) = μ.real (O ∩ K j) := by
    intro j
    unfold condProb
    by_cases h : μ.real (K j) = 0
    · rw [h, mul_zero]; exact (measureReal_mono_null inter_subset_right h).symm
    · field_simp
  simp_rw [hjoint]
  have hsum : ∑ j ∈ s, μ.real (O ∩ K j) = μ.real O := by
    rw [← measureReal_biUnion_finset, ← inter_iUnion₂, hcover, inter_univ]
    · intro a ha b hb hab
      exact Disjoint.mono inter_subset_right inter_subset_right (hd ha hb hab)
    · intro j hj
      exact hO.inter (hm j hj)
  unfold condProb
  rw [hsum, inter_comm]

/-- Inside one context, conditional independence given `B ∩ K` makes the subject's departure in that context
carry no weight: `P(K | A ∩ B) · (P(C | A ∩ B ∩ K) − P(C | B ∩ K)) = 0`. -/
theorem condProb_mul_departure_in_context_eq_zero {A B C K : Set Ω} (h : CondIndepGiven μ A C (B ∩ K)) :
    condProb μ K (A ∩ B) * (condProb μ C (A ∩ B ∩ K) - condProb μ C (B ∩ K)) = 0 := by
  by_cases hABK : μ.real (A ∩ B ∩ K) = 0
  · have : condProb μ K (A ∩ B) = 0 := by
      unfold condProb; rw [inter_comm, hABK, zero_div]
    rw [this, zero_mul]
  · have hBK : μ.real (B ∩ K) ≠ 0 := by
      intro hBK
      exact hABK (measureReal_mono_null (by rw [inter_assoc]; exact inter_subset_right) hBK)
    have : condProb μ C (A ∩ B ∩ K) = condProb μ C (B ∩ K) := by
      unfold condProb
      rw [div_eq_div_iff hABK hBK]
      unfold CondIndepGiven at h
      have hs : C ∩ (A ∩ B ∩ K) = A ∩ C ∩ (B ∩ K) := by ext x; simp [and_assoc, and_left_comm]
      have ht : A ∩ B ∩ K = A ∩ (B ∩ K) := inter_assoc A B K
      rw [hs, h, ht, mul_comm]
    rw [this, sub_self, mul_zero]

/-- **Independence within each context, confounding across them.** Let the middle term screen the subject off from
the predicate within every context (`A` and `C` conditionally independent given `B ∩ K k`). Then the departure from
screening off in the pooled space is
`P(C | A ∩ B) − P(C | B) = Σ_k (P(K k | A ∩ B) − P(K k | B)) · P(C | B ∩ K k)`:
how much the subject shifts the probability of each context, times what that context says of the predicate. -/
theorem departureInside_eq_context_confounding {ι : Type*} (s : Finset ι) (K : ι → Set Ω)
    (hd : (s : Set ι).PairwiseDisjoint K) (hm : ∀ i ∈ s, MeasurableSet (K i)) (hcover : (⋃ i ∈ s, K i) = univ)
    {A B C : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hindep : ∀ k ∈ s, CondIndepGiven μ A C (B ∩ K k)) :
    departureInside μ A B C = ∑ k ∈ s, (condProb μ (K k) (A ∩ B) - condProb μ (K k) B) * condProb μ C (B ∩ K k) := by
  unfold departureInside
  rw [condProb_eq_sum_over_partition μ s K hd hm hcover (hA.inter hB) hC,
    condProb_eq_sum_over_partition μ s K hd hm hcover hB hC, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := condProb_mul_departure_in_context_eq_zero μ (hindep k hk)
  linear_combination h

/-! ## The negative control: independence in each context, a departure when pooled -/

/-- Four individuals in two contexts, `{0, 1}` and `{2, 3}`, each counted once. -/
noncomputable def pooledPopulation : Measure (Fin 4) := Measure.count

instance : IsFiniteMeasure pooledPopulation := by unfold pooledPopulation; infer_instance

/-- The first context, `{0, 1}`; the second is its complement. -/
def contextOne : Finset (Fin 4) := {0, 1}

/-- The subject holds of the first context's individuals. -/
def subjectA : Finset (Fin 4) := {0, 1}

/-- So does the predicate. -/
def predicateC : Finset (Fin 4) := {0, 1}

theorem pooledPopulation_real (S : Finset (Fin 4)) : pooledPopulation.real (S : Set (Fin 4)) = S.card := by
  simp [pooledPopulation, Measure.real]

/-- Within the first context, the subject and the predicate are independent given the middle term (everyone). -/
theorem pooled_condIndep_contextOne :
    CondIndepGiven pooledPopulation (subjectA : Set (Fin 4)) predicateC (univ ∩ (contextOne : Set (Fin 4))) := by
  unfold CondIndepGiven
  rw [← Finset.coe_univ]
  simp only [← Finset.coe_inter, pooledPopulation_real]
  have h1 : (subjectA ∩ predicateC ∩ (Finset.univ ∩ contextOne)).card = 2 := by decide
  have h2 : (Finset.univ ∩ contextOne).card = 2 := by decide
  have h3 : (subjectA ∩ (Finset.univ ∩ contextOne)).card = 2 := by decide
  have h4 : (predicateC ∩ (Finset.univ ∩ contextOne)).card = 2 := by decide
  rw [h1, h2, h3, h4]

/-- Within the second context, the subject and the predicate are independent given the middle term (everyone):
neither holds of anyone there. -/
theorem pooled_condIndep_contextTwo :
    CondIndepGiven pooledPopulation (subjectA : Set (Fin 4)) predicateC (univ ∩ (contextOne : Set (Fin 4))ᶜ) := by
  unfold CondIndepGiven
  rw [← Finset.coe_univ, ← Finset.coe_compl]
  simp only [← Finset.coe_inter, pooledPopulation_real]
  have h1 : (subjectA ∩ predicateC ∩ (Finset.univ ∩ contextOneᶜ)).card = 0 := by decide
  have h3 : (subjectA ∩ (Finset.univ ∩ contextOneᶜ)).card = 0 := by decide
  rw [h1, h3]
  simp

/-- Pooled over both contexts, the middle term (everyone) no longer screens the subject off from the predicate:
`P(C | A ∩ B) = 1` while `P(C | B) = 1/2`, a departure of `1/2`. -/
theorem pooled_departureInside :
    departureInside pooledPopulation (subjectA : Set (Fin 4)) univ (predicateC : Set (Fin 4)) = 1 / 2 := by
  unfold departureInside condProb
  rw [← Finset.coe_univ]
  simp only [← Finset.coe_inter, pooledPopulation_real]
  have h1 : (predicateC ∩ (subjectA ∩ Finset.univ)).card = 2 := by decide
  have h2 : (subjectA ∩ Finset.univ).card = 2 := by decide
  have h3 : (predicateC ∩ Finset.univ).card = 2 := by decide
  have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  rw [h1, h2, h3, h4]
  norm_num

end Finite

end Mettapedia.ProbabilityTheory.TermLogic
