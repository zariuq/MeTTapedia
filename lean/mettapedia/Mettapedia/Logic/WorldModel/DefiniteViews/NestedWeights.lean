module

public import Mettapedia.Logic.WorldModel.DefiniteViews.RandomOrder
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Weights that look ahead

A set of views leaves some ways open to answer the first questions.  How likely should each of them be?
Counting ways to continue is good for one number of questions and bad for the others.  Here the weight of
a beginning is a *power* of the sum of the weights of its continuations, with an exponent of at most one
that depends on the number of questions.  This is McFadden's nested choice (1978).  For finitely many
questions X. Bai, C. Coester and R. Cosson (*Unweighted layered graph traversal*, SODA 2025, Lemmas 2.2 and
2.3) use it on trees and bound what moves at a branching by the loss of a weighted entropy; the discrete steps
below replace their continuous motion.

* `weight`: the weight of a beginning, the limit of `lookAhead` over more and more questions, so that
  infinitely many questions are allowed.  It is zero
  exactly for beginnings that no view in the set has.
* `belief`: go from question to question, each time choosing an answer in proportion to its weight.
* `weighted_loss_le`: when the set of views shrinks, what the continuations of `u` lose, weighted by their
  probabilities, is at most the reciprocal of the exponent times what `u` itself loses.  This is Bernoulli's
  inequality.
* `sum_expectedLoss_le`: along any shrinking sequence of non-empty sets, the losses at level `k` add up to
  at most `log (a 0 * bound 0)` times the product of the reciprocals of the first `k` exponents.  The
  sequence is arbitrary; it may depend on the weights.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter
open scoped Topology

universe uA

/-- One exponent for every number of questions, and a bound for the weights that result. -/
structure Exponents (A : ℕ → Type uA) [∀ q, Fintype (A q)] where
  exponent : ℕ → ℝ
  bound : ℕ → ℝ
  positive : ∀ k, 0 < exponent k
  le_one : ∀ k, exponent k ≤ 1
  one_le_bound : ∀ k, 1 ≤ bound k
  bounded : ∀ k, (Fintype.card (A (k + 1)) * bound (k + 1)) ^ exponent k ≤ bound k

section Weights

variable {A : ℕ → Type uA}

/-- Some view in `K` begins with the answers `u`. -/
def Begins (K : Set (∀ q, A q)) {k : ℕ} (u : ∀ i : Fin k, A i) : Prop := ∃ x ∈ K, beginning k x = u

theorem Begins.mono {K K' : Set (∀ q, A q)} (sub : K' ⊆ K) {k : ℕ} {u : ∀ i : Fin k, A i}
    (begins : Begins K' u) : Begins K u := begins.imp fun _ => And.imp_left (@sub _)

theorem Begins.shorten {K : Set (∀ q, A q)} {k : ℕ} {v : ∀ i : Fin (k + 1), A i} (begins : Begins K v) :
    Begins K (shorten v) := by
  obtain ⟨x, member, rfl⟩ := begins
  exact ⟨x, member, rfl⟩

variable [∀ q, Fintype (A q)]

open Classical in
/-- The ways to continue the answers `u` by one answer. -/
noncomputable def extensions {k : ℕ} (u : ∀ i : Fin k, A i) : Finset (∀ i : Fin (k + 1), A i) :=
  Finset.univ.filter fun v => shorten v = u

@[simp] theorem mem_extensions {k : ℕ} {u : ∀ i : Fin k, A i} {v : ∀ i : Fin (k + 1), A i} :
    v ∈ extensions u ↔ shorten v = u := by simp [extensions]

theorem card_extensions_le {k : ℕ} (u : ∀ i : Fin k, A i) : (extensions u).card ≤ Fintype.card (A k) := by
  classical
  refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (A k)))
    (fun w => w (Fin.last k)) (fun _ _ => Finset.mem_univ _) fun w member w' member' same => ?_
  have before := (mem_extensions.mp member).trans (mem_extensions.mp member').symm
  exact funext fun i => Fin.lastCases (motive := fun i => w i = w' i) same (fun i => congrFun before i) i

theorem Begins.exists_extension {K : Set (∀ q, A q)} {k : ℕ} {u : ∀ i : Fin k, A i} (begins : Begins K u) :
    ∃ v ∈ extensions u, Begins K v := by
  obtain ⟨x, member, same⟩ := begins
  exact ⟨beginning (k + 1) x, mem_extensions.mpr same, x, member, rfl⟩

open Classical in
/-- The weight of a beginning, when only `J` further questions are considered: one if some view has this
beginning, and then, question by question, a power of the sum over all continuations. -/
noncomputable def lookAhead (exponent : ℕ → ℝ) (K : Set (∀ q, A q)) :
    ℕ → ∀ {k : ℕ}, (∀ i : Fin (k + 1), A i) → ℝ
  | 0, _, v => if Begins K v then 1 else 0
  | J + 1, k, v => (∑ w ∈ extensions v, lookAhead exponent K J w) ^ exponent k

variable (E : Exponents A) {K K' : Set (∀ q, A q)}

theorem lookAhead_nonneg (J : ℕ) {k : ℕ} (v : ∀ i : Fin (k + 1), A i) :
    0 ≤ lookAhead E.exponent K J v := by
  induction J generalizing k with
  | zero => rw [lookAhead]; split <;> norm_num
  | succ J ih => exact Real.rpow_nonneg (Finset.sum_nonneg fun w _ => ih w) _

theorem lookAhead_eq_zero (J : ℕ) {k : ℕ} {v : ∀ i : Fin (k + 1), A i} (none : ¬ Begins K v) :
    lookAhead E.exponent K J v = 0 := by
  induction J generalizing k with
  | zero => exact ite_eq_right none
  | succ J ih =>
    have zero : ∑ w ∈ extensions v, lookAhead E.exponent K J w = 0 :=
      Finset.sum_eq_zero fun w member => ih fun begins => none (mem_extensions.mp member ▸ begins.shorten)
    rw [lookAhead, zero]
    exact Real.zero_rpow (E.positive k).ne'

theorem one_le_lookAhead (J : ℕ) {k : ℕ} {v : ∀ i : Fin (k + 1), A i} (begins : Begins K v) :
    1 ≤ lookAhead E.exponent K J v := by
  induction J generalizing k with
  | zero => exact (ite_eq_left begins).ge
  | succ J ih =>
    obtain ⟨w, member, begins⟩ := begins.exists_extension
    refine Real.one_le_rpow ((ih begins).trans ?_) (E.positive k).le
    exact Finset.single_le_sum (f := fun w => lookAhead E.exponent K J w)
      (fun w _ => lookAhead_nonneg E J w) member

theorem lookAhead_le_bound (J : ℕ) {k : ℕ} (v : ∀ i : Fin (k + 1), A i) :
    lookAhead E.exponent K J v ≤ E.bound k := by
  induction J generalizing k with
  | zero =>
    have := E.one_le_bound k
    rw [lookAhead]
    split <;> linarith
  | succ J ih =>
    refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun w _ => lookAhead_nonneg E J w) ?_
      (E.positive k).le) (E.bounded k)
    refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => ih w).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_extensions_le v)
      (zero_le_one.trans (E.one_le_bound _))

theorem lookAhead_mono (sub : K' ⊆ K) (J : ℕ) {k : ℕ} (v : ∀ i : Fin (k + 1), A i) :
    lookAhead E.exponent K' J v ≤ lookAhead E.exponent K J v := by
  induction J generalizing k with
  | zero =>
    by_cases begins : Begins K' v
    · exact (ite_eq_left begins).le.trans (one_le_lookAhead E 0 (begins.mono sub))
    · exact (ite_eq_right begins).le.trans (lookAhead_nonneg E 0 v)
  | succ J ih =>
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun w _ => lookAhead_nonneg E J w)
      (Finset.sum_le_sum fun w _ => ih w) (E.positive k).le

theorem lookAhead_monotone {k : ℕ} (v : ∀ i : Fin (k + 1), A i) :
    Monotone fun J => lookAhead E.exponent K J v := by
  refine monotone_nat_of_le_succ fun J => ?_
  induction J generalizing k with
  | zero =>
    by_cases begins : Begins K v
    · exact (ite_eq_left begins).le.trans (one_le_lookAhead E 1 begins)
    · exact (ite_eq_right begins).le.trans (lookAhead_nonneg E 1 v)
  | succ J ih =>
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun w _ => lookAhead_nonneg E J w)
      (Finset.sum_le_sum fun w _ => ih w) (E.positive k).le

/-- **The weight of a beginning**: how much the views in `K` leave open behind it. -/
noncomputable def weight (K : Set (∀ q, A q)) {k : ℕ} (v : ∀ i : Fin (k + 1), A i) : ℝ :=
  ⨆ J, lookAhead E.exponent K J v

/-- The weights of all continuations together. -/
noncomputable def mass (K : Set (∀ q, A q)) {k : ℕ} (u : ∀ i : Fin k, A i) : ℝ :=
  ∑ v ∈ extensions u, weight E K v

theorem bddAbove_lookAhead {k : ℕ} (v : ∀ i : Fin (k + 1), A i) :
    BddAbove (range fun J => lookAhead E.exponent K J v) :=
  ⟨E.bound k, by rintro _ ⟨J, rfl⟩; exact lookAhead_le_bound E J v⟩

theorem tendsto_lookAhead {k : ℕ} (v : ∀ i : Fin (k + 1), A i) :
    Tendsto (fun J => lookAhead E.exponent K J v) atTop (𝓝 (weight E K v)) :=
  tendsto_atTop_ciSup (lookAhead_monotone E v) (bddAbove_lookAhead E v)

/-- The weight is a power of the sum of the weights of all continuations. -/
theorem weight_eq {k : ℕ} (v : ∀ i : Fin (k + 1), A i) : weight E K v = mass E K v ^ E.exponent k := by
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_lookAhead E v)) ?_
  change Tendsto (fun J => (∑ w ∈ extensions v, lookAhead E.exponent K J w) ^ E.exponent k) atTop _
  exact (tendsto_finsetSum _ fun w _ => tendsto_lookAhead E w).rpow_const (Or.inr (E.positive k).le)

theorem weight_nonneg {k : ℕ} (v : ∀ i : Fin (k + 1), A i) : 0 ≤ weight E K v :=
  (lookAhead_nonneg E 0 v).trans (le_ciSup (bddAbove_lookAhead E v) 0)

theorem weight_eq_zero {k : ℕ} {v : ∀ i : Fin (k + 1), A i} (none : ¬ Begins K v) : weight E K v = 0 := by
  simp only [weight, lookAhead_eq_zero E _ none, ciSup_const]

theorem one_le_weight {k : ℕ} {v : ∀ i : Fin (k + 1), A i} (begins : Begins K v) : 1 ≤ weight E K v :=
  (one_le_lookAhead E 0 begins).trans (le_ciSup (bddAbove_lookAhead E v) 0)

theorem weight_le_bound {k : ℕ} (v : ∀ i : Fin (k + 1), A i) : weight E K v ≤ E.bound k :=
  ciSup_le fun J => lookAhead_le_bound E J v

theorem weight_mono (sub : K' ⊆ K) {k : ℕ} (v : ∀ i : Fin (k + 1), A i) : weight E K' v ≤ weight E K v :=
  ciSup_mono (bddAbove_lookAhead E v) fun J => lookAhead_mono E sub J v

theorem mass_nonneg {k : ℕ} (u : ∀ i : Fin k, A i) : 0 ≤ mass E K u :=
  Finset.sum_nonneg fun v _ => weight_nonneg E v

theorem one_le_mass {k : ℕ} {u : ∀ i : Fin k, A i} (begins : Begins K u) : 1 ≤ mass E K u := by
  obtain ⟨v, member, begins⟩ := begins.exists_extension
  exact (one_le_weight E begins).trans
    (Finset.single_le_sum (f := fun v => weight E K v) (fun v _ => weight_nonneg E v) member)

theorem mass_le {k : ℕ} (u : ∀ i : Fin k, A i) : mass E K u ≤ Fintype.card (A k) * E.bound k := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => weight_le_bound E v).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_extensions_le u)
    (zero_le_one.trans (E.one_le_bound _))

theorem mass_mono (sub : K' ⊆ K) {k : ℕ} (u : ∀ i : Fin k, A i) : mass E K' u ≤ mass E K u :=
  Finset.sum_le_sum fun v _ => weight_mono E sub v

/-! ## What is lost when views are excluded -/

/-- The relative loss of weight behind `u` when `K` shrinks to `K'`. -/
noncomputable def loss (K K' : Set (∀ q, A q)) {k : ℕ} (u : ∀ i : Fin k, A i) : ℝ :=
  1 - mass E K' u / mass E K u

theorem loss_nonneg (sub : K' ⊆ K) {k : ℕ} (u : ∀ i : Fin k, A i) : 0 ≤ loss E K K' u :=
  sub_nonneg.mpr (div_le_one_of_le₀ (mass_mono E sub u) (mass_nonneg E u))

/-- **Bernoulli's inequality**, for a power with exponent at most one: its relative loss times its size is at
most `β⁻¹` times what the power loses. -/
theorem rpow_mul_loss_le {z z' β : ℝ} (nonneg : 0 ≤ z') (le : z' ≤ z) (positive : 0 < β) (le_one : β ≤ 1) :
    z ^ β * (1 - z' / z) ≤ β⁻¹ * (z ^ β - z' ^ β) := by
  rcases (nonneg.trans le).eq_or_lt with zero | large
  · obtain rfl : z' = 0 := le_antisymm (zero ▸ le) nonneg
    simp [← zero, Real.zero_rpow positive.ne']
  have ratio : 0 ≤ z' / z := div_nonneg nonneg large.le
  have bernoulli := rpow_one_add_le_one_add_mul_self (s := z' / z - 1) (by linarith) positive.le le_one
  rw [add_sub_cancel] at bernoulli
  have split : z' ^ β = z ^ β * (z' / z) ^ β := by
    rw [← Real.mul_rpow large.le ratio, mul_div_cancel₀ _ large.ne']
  rw [split, le_inv_mul_iff₀ positive]
  have := mul_le_mul_of_nonneg_left bernoulli (Real.rpow_nonneg large.le β)
  nlinarith

/-- **What the continuations lose is paid by what the beginning loses.** -/
theorem weighted_loss_le (sub : K' ⊆ K) {k : ℕ} (u : ∀ i : Fin k, A i) :
    ∑ v ∈ extensions u, weight E K v / mass E K u * loss E K K' v ≤
      (E.exponent k)⁻¹ * loss E K K' u := by
  have inverse : 0 ≤ (E.exponent k)⁻¹ := inv_nonneg.mpr (E.positive k).le
  rcases (mass_nonneg E (K := K) u).eq_or_lt with zero | large
  · simp only [← zero, div_zero, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg inverse (loss_nonneg E sub u)
  have each (v : ∀ i : Fin (k + 1), A i) : weight E K v / mass E K u * loss E K K' v ≤
      (E.exponent k)⁻¹ * (weight E K v - weight E K' v) / mass E K u := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ large.le
    rw [weight_eq E, weight_eq E]
    exact rpow_mul_loss_le (mass_nonneg E v) (mass_mono E sub v) (E.positive k) (E.le_one k)
  refine (Finset.sum_le_sum fun v _ => each v).trans (le_of_eq ?_)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib]
  change (E.exponent k)⁻¹ * (mass E K u - mass E K' u) / mass E K u = _
  rw [loss, mul_div_assoc, sub_div, div_self large.ne']

/-- **The probability of a beginning** when, question by question, each answer is chosen in proportion to its
weight. -/
noncomputable def belief (K : Set (∀ q, A q)) : ∀ {k : ℕ}, (∀ i : Fin k, A i) → ℝ
  | 0, _ => 1
  | _ + 1, v => belief K (shorten v) * (weight E K v / mass E K (shorten v))

theorem belief_nonneg {k : ℕ} (u : ∀ i : Fin k, A i) : 0 ≤ belief E K u := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (ih _) (div_nonneg (weight_nonneg E u) (mass_nonneg E _))

/-- Only what is still possible gets a positive probability. -/
theorem belief_eq_zero {k : ℕ} {v : ∀ i : Fin (k + 1), A i} (none : ¬ Begins K v) : belief E K v = 0 := by
  rw [belief, weight_eq_zero E none, zero_div, mul_zero]

/-- The probabilities of the continuations of `u` add up to the probability of `u`. -/
theorem sum_belief_extensions (nonempty : K.Nonempty) {k : ℕ} (u : ∀ i : Fin k, A i) :
    ∑ v ∈ extensions u, belief E K v = belief E K u := by
  have pull : ∑ v ∈ extensions u, belief E K v =
      belief E K u * (∑ v ∈ extensions u, weight E K v / mass E K u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v member => ?_
    rw [belief, mem_extensions.mp member]
  rw [pull, ← Finset.sum_div]
  change belief E K u * (mass E K u / mass E K u) = _
  by_cases begins : Begins K u
  · rw [div_self (zero_lt_one.trans_le (one_le_mass E begins)).ne', mul_one]
  · cases k with
    | zero =>
      obtain ⟨x, member⟩ := nonempty
      exact absurd ⟨x, member, funext fun i => i.elim0⟩ begins
    | succ k => rw [belief_eq_zero E begins, zero_mul]

/-- The loss at level `k`, averaged with the probabilities of the beginnings of length `k`. -/
noncomputable def expectedLoss (K K' : Set (∀ q, A q)) (k : ℕ) : ℝ :=
  ∑ u : ∀ i : Fin k, A i, belief E K u * loss E K K' u

theorem expectedLoss_nonneg (sub : K' ⊆ K) (k : ℕ) : 0 ≤ expectedLoss E K K' k :=
  Finset.sum_nonneg fun u _ => mul_nonneg (belief_nonneg E u) (loss_nonneg E sub u)

/-- **From one level to the next** the average loss grows at most by the reciprocal of the exponent. -/
theorem expectedLoss_succ_le (sub : K' ⊆ K) (k : ℕ) :
    expectedLoss E K K' (k + 1) ≤ (E.exponent k)⁻¹ * expectedLoss E K K' k := by
  classical
  calc expectedLoss E K K' (k + 1)
      = ∑ u : ∀ i : Fin k, A i, ∑ v ∈ extensions u, belief E K v * loss E K K' v :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ u : ∀ i : Fin k, A i, belief E K u *
          ∑ v ∈ extensions u, weight E K v / mass E K u * loss E K K' v := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v member => ?_
        rw [belief, mem_extensions.mp member, mul_assoc]
    _ ≤ ∑ u : ∀ i : Fin k, A i, belief E K u * ((E.exponent k)⁻¹ * loss E K K' u) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (weighted_loss_le E sub u) (belief_nonneg E u)
    _ = (E.exponent k)⁻¹ * expectedLoss E K K' k := by
        rw [expectedLoss, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring

/-- At the root the losses add up to at most the logarithm of the largest possible weight. -/
theorem sum_expectedLoss_zero_le {K : ℕ → Set (∀ q, A q)}
    (nonempty : ∀ n, (K n).Nonempty) (N : ℕ) :
    ∑ n ∈ Finset.range N, expectedLoss E (K n) (K (n + 1)) 0 ≤ Real.log (Fintype.card (A 0) * E.bound 0) := by
  let root : ∀ i : Fin 0, A i := fun i => i.elim0
  have begins (n : ℕ) : Begins (K n) root := (nonempty n).imp fun x member => ⟨member, funext fun i => i.elim0⟩
  have positive (n : ℕ) : 0 < mass E (K n) root := zero_lt_one.trans_le (one_le_mass E (begins n))
  have step (n : ℕ) : expectedLoss E (K n) (K (n + 1)) 0 ≤
      Real.log (mass E (K n) root) - Real.log (mass E (K (n + 1)) root) := by
    have whole : expectedLoss E (K n) (K (n + 1)) 0 = loss E (K n) (K (n + 1)) root := by
      rw [expectedLoss, Fintype.sum_eq_single root fun u other => absurd (funext fun i => i.elim0) other,
        belief, one_mul]
    have := Real.one_sub_inv_le_log_of_pos (div_pos (positive n) (positive (n + 1)))
    rwa [inv_div, Real.log_div (positive n).ne' (positive (n + 1)).ne', ← loss, ← whole] at this
  calc ∑ n ∈ Finset.range N, expectedLoss E (K n) (K (n + 1)) 0
      ≤ ∑ n ∈ Finset.range N, (Real.log (mass E (K n) root) - Real.log (mass E (K (n + 1)) root)) :=
        Finset.sum_le_sum fun n _ => step n
    _ = Real.log (mass E (K 0) root) - Real.log (mass E (K N) root) := by rw [Finset.sum_range_sub']
    _ ≤ Real.log (mass E (K 0) root) := sub_le_self _ (Real.log_nonneg (one_le_mass E (begins N)))
    _ ≤ _ := Real.log_le_log (positive 0) (mass_le E root)

/-- **The losses at every level are bounded**, along every shrinking sequence of non-empty sets. -/
theorem sum_expectedLoss_le {K : ℕ → Set (∀ q, A q)} (shrinking : Antitone K)
    (nonempty : ∀ n, (K n).Nonempty) (k N : ℕ) :
    ∑ n ∈ Finset.range N, expectedLoss E (K n) (K (n + 1)) k ≤
      Real.log (Fintype.card (A 0) * E.bound 0) * ∏ i ∈ Finset.range k, (E.exponent i)⁻¹ := by
  induction k with
  | zero => simpa using sum_expectedLoss_zero_le E nonempty N
  | succ k ih =>
    calc ∑ n ∈ Finset.range N, expectedLoss E (K n) (K (n + 1)) (k + 1)
        ≤ ∑ n ∈ Finset.range N, (E.exponent k)⁻¹ * expectedLoss E (K n) (K (n + 1)) k :=
          Finset.sum_le_sum fun n _ => expectedLoss_succ_le E (shrinking (Nat.le_succ n)) k
      _ = (E.exponent k)⁻¹ * ∑ n ∈ Finset.range N, expectedLoss E (K n) (K (n + 1)) k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (E.exponent k)⁻¹ *
            (Real.log (Fintype.card (A 0) * E.bound 0) * ∏ i ∈ Finset.range k, (E.exponent i)⁻¹) :=
          mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr (E.positive k).le)
      _ = _ := by rw [Finset.prod_range_succ]; ring

end Weights

end Mettapedia.Logic.WorldModel.DefiniteViews
