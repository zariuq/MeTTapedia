module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic

/-!
# Semantic collapse: sharpening, exogenous floors, and memory

Conversations between language-model agents have been reported to lose diversity round
after round (measured, for example, with the Vendi score), whatever the prompting. An
informal argument holds that a system made only of language models is a constrained
automaton that must collapse, and that adding memory or self-modification (Turing
completeness) makes collapse avoidable. This file proves a precise version on a finite set
of outcomes `ι`. A distribution is a function `p : ι → ℝ` with nonnegative values summing
to `1` (`IsDist`); `maxProb p` is its largest probability and `modes p` the set of outcomes
that attain it.

**Collapse comes from the dynamics.** Mode-seeking is modelled by sharpening with an
exponent `k ≥ 2`, `sharpen k p i = p i ^ k / ∑ j, p j ^ k`: each round samples the
previous round's distribution at temperature `1 / k`.

* `sharpen_isDist`: sharpening maps distributions to distributions;
* `sharpen_iterate_apply`: `n` rounds give `p i ^ (k ^ n) / ∑ j, p j ^ (k ^ n)`;
* `sharpen_iterate_tendsto_zero`: every outcome below the largest probability vanishes;
* `sharpen_iterate_mass_modes`: the mass on the maximal outcomes tends to `1`;
* `sharpen_iterate_tendsto_single`: when the maximum is attained by one outcome only, the
  iterates converge to the point mass on it;
* `sharpen_iterate_entropy`: the Shannon entropy tends to the logarithm of the number of
  maximal outcomes, which is `0` when the maximum is attained only once.

**An exogenous source keeps a floor.** Let `S` be any map from distributions to
distributions, and mix every round with a fixed distribution `q` from outside the system,
`mixStep S ε q p = (1 - ε) • S p + ε • q` with `0 < ε ≤ 1`. Nothing else is assumed about
`S`.

* `mixStep_isDist`, `mixStep_iterate_isDist`: the mixed step maps distributions to
  distributions, so every round is a distribution;
* `floor_le_mixStep_iterate`: from the first round on, outcome `i` keeps probability at
  least `ε * q i`;
* `maxProb_mixStep_iterate_le`, `minEntropy_mixStep_iterate`: the largest probability
  stays at most `(1 - ε) + ε * maxProb q`, so the min-entropy stays at least
  `-log ((1 - ε) + ε * maxProb q)`;
* `floor_minEntropy_pos`: that bound is positive unless `q` is a point mass;
* `card_support_le_mixStep_iterate`: at least as many outcomes as `q` supports keep
  probability at least `ε` times the smallest positive value of `q`.

**Memory and computational power change neither result.** A system keeps a memory of an
arbitrary type `Mem`, infinite types included, next to its distribution, and updates it
by an arbitrary map `f`.

* `memory_sharpen_collapse`: if the distribution is sharpened every round, it collapses
  as above, whatever `f`;
* `memory_mix_floor`: if every round takes any distribution `g m p` computed from the
  memory and the current distribution and mixes it with `q`, the floor holds, whatever
  `f` and `g`.

The memory may record the whole history, and `f` and `g` are arbitrary functions,
computable or not, so neither unbounded memory nor Turing completeness enters either
conclusion. What decides between collapse and a floor is the update applied to the
distribution: sharpening of its own output, or a fixed share of information from outside.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.InformationTheory.SharpeningCollapse

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-! ## Distributions -/

/-- `p` is a probability distribution on the finite type `ι`. -/
def IsDist (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The largest probability of `p`. -/
noncomputable def maxProb (p : ι → ℝ) : ℝ := ⨆ i, p i

/-- The maximal outcomes of `p`: those whose probability is `maxProb p`. -/
noncomputable def modes (p : ι → ℝ) : Finset ι := Finset.univ.filter fun i => p i = maxProb p

/-- Shannon entropy in nats. -/
noncomputable def entropy (p : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

/-- Min-entropy in nats: minus the logarithm of the largest probability. -/
noncomputable def minEntropy (p : ι → ℝ) : ℝ := -Real.log (maxProb p)

variable {p q r : ι → ℝ}

theorem le_maxProb (p : ι → ℝ) (i : ι) : p i ≤ maxProb p :=
  le_ciSup (Finite.bddAbove_range p) i

omit [Fintype ι] in
theorem maxProb_le [Nonempty ι] {c : ℝ} (h : ∀ i, p i ≤ c) : maxProb p ≤ c :=
  ciSup_le h

theorem exists_eq_maxProb [Nonempty ι] (p : ι → ℝ) : ∃ i, p i = maxProb p :=
  exists_eq_ciSup_of_finite

theorem mem_modes {i : ι} : i ∈ modes p ↔ p i = maxProb p := by
  simp [modes]

namespace IsDist

theorem le_one (hp : IsDist p) (i : ι) : p i ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

theorem exists_pos (hp : IsDist p) : ∃ i, 0 < p i := by
  by_contra h
  have : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => not_lt.1 fun hi => h ⟨i, hi⟩
  linarith [hp.2]

theorem nonempty (hp : IsDist p) : Nonempty ι :=
  let ⟨i, _⟩ := hp.exists_pos
  ⟨i⟩

theorem maxProb_pos (hp : IsDist p) : 0 < maxProb p :=
  let ⟨i, hi⟩ := hp.exists_pos
  hi.trans_le (le_maxProb p i)

theorem modes_nonempty (hp : IsDist p) : (modes p).Nonempty := by
  have := hp.nonempty
  obtain ⟨i, hi⟩ := exists_eq_maxProb p
  exact ⟨i, mem_modes.2 hi⟩

theorem sum_pow_pos (hp : IsDist p) (m : ℕ) : 0 < ∑ j, p j ^ m := by
  obtain ⟨i, hi⟩ := hp.exists_pos
  exact Finset.sum_pos' (fun j _ => pow_nonneg (hp.1 j) m) ⟨i, Finset.mem_univ i, pow_pos hi m⟩

/-- A distribution that puts probability `1` on one outcome is the point mass on it. -/
theorem eq_single_of_one_le [DecidableEq ι] (hq : IsDist q) {i : ι} (hi : 1 ≤ q i) :
    q = Pi.single i 1 := by
  have hqi : q i = 1 := le_antisymm (hq.le_one i) hi
  have hrest : ∑ j ∈ Finset.univ.erase i, q j = 0 := by
    have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
    rw [hq.2, hqi] at h
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hq.1 j] at hrest
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hqi]
  · rw [Pi.single_eq_of_ne hj]
    exact hrest j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

end IsDist

/-! ## Sharpening collapses onto the maximal outcomes -/

/-- Sharpening with exponent `k`: raise every probability to the power `k` and renormalize.
This is sampling the current distribution at temperature `1 / k`; for `k ≥ 2` it is
mode-seeking. -/
noncomputable def sharpen (k : ℕ) (p : ι → ℝ) (i : ι) : ℝ := p i ^ k / ∑ j, p j ^ k

/-- Sharpening maps distributions to distributions. -/
theorem sharpen_isDist (k : ℕ) (hp : IsDist p) : IsDist (sharpen k p) := by
  have hZ := hp.sum_pow_pos k
  refine ⟨fun i => div_nonneg (pow_nonneg (hp.1 i) k) hZ.le, ?_⟩
  unfold sharpen
  rw [← Finset.sum_div, div_self hZ.ne']

/-- Sharpening twice is sharpening once with the product of the exponents. -/
theorem sharpen_sharpen (a b : ℕ) (hp : IsDist p) :
    sharpen a (sharpen b p) = sharpen (b * a) p := by
  have hZ : (∑ j, p j ^ b) ^ a ≠ 0 := pow_ne_zero a (hp.sum_pow_pos b).ne'
  funext i
  simp only [sharpen, div_pow, ← pow_mul]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hZ]

theorem sharpen_iterate (k : ℕ) (hp : IsDist p) (n : ℕ) :
    (sharpen k)^[n] p = sharpen (k ^ n) p := by
  induction n with
  | zero =>
    funext i
    simp [sharpen, hp.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sharpen_sharpen _ _ hp, pow_succ]

/-- `n` rounds of sharpening with exponent `k` are one sharpening with exponent `k ^ n`. -/
theorem sharpen_iterate_apply (k : ℕ) (hp : IsDist p) (n : ℕ) (i : ι) :
    (sharpen k)^[n] p i = p i ^ (k ^ n) / ∑ j, p j ^ (k ^ n) := by
  rw [sharpen_iterate k hp n]
  rfl

theorem sharpen_iterate_isDist (k : ℕ) (hp : IsDist p) (n : ℕ) :
    IsDist ((sharpen k)^[n] p) := by
  rw [sharpen_iterate k hp n]
  exact sharpen_isDist _ hp

/-- Under repeated sharpening, every outcome whose probability is below the largest one
vanishes. -/
theorem sharpen_iterate_tendsto_zero {k : ℕ} (hk : 2 ≤ k) (hp : IsDist p) {i : ι}
    (hi : p i < maxProb p) : Tendsto (fun n => (sharpen k)^[n] p i) atTop (𝓝 0) := by
  have := hp.nonempty
  obtain ⟨i₀, hi₀⟩ := exists_eq_maxProb p
  have hM := hp.maxProb_pos
  have hr0 : 0 ≤ p i / maxProb p := div_nonneg (hp.1 i) hM.le
  have hr1 : p i / maxProb p < 1 := (div_lt_one hM).2 hi
  have hlim : Tendsto (fun n : ℕ => (p i / maxProb p) ^ (k ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < k))
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · rw [sharpen_iterate_apply k hp]
    exact div_nonneg (pow_nonneg (hp.1 i) _) (hp.sum_pow_pos _).le
  · rw [sharpen_iterate_apply k hp, div_pow]
    refine div_le_div_of_nonneg_left (pow_nonneg (hp.1 i) _) (pow_pos hM _) ?_
    rw [← hi₀]
    exact Finset.single_le_sum (fun j _ => pow_nonneg (hp.1 j) _) (Finset.mem_univ i₀)

/-- Under repeated sharpening, the total mass on the maximal outcomes tends to `1`. -/
theorem sharpen_iterate_mass_modes {k : ℕ} (hk : 2 ≤ k) (hp : IsDist p) :
    Tendsto (fun n => ∑ i ∈ modes p, (sharpen k)^[n] p i) atTop (𝓝 1) := by
  have hrest : Tendsto
      (fun n => ∑ i ∈ Finset.univ.filter (fun i => ¬p i = maxProb p), (sharpen k)^[n] p i)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ.filter fun i => ¬p i = maxProb p)
      fun i hi => sharpen_iterate_tendsto_zero hk hp
        (lt_of_le_of_ne (le_maxProb p i) (Finset.mem_filter.1 hi).2)
  have hsplit : ∀ n, ∑ i ∈ modes p, (sharpen k)^[n] p i =
      1 - ∑ i ∈ Finset.univ.filter (fun i => ¬p i = maxProb p), (sharpen k)^[n] p i := by
    intro n
    have h1 := (sharpen_iterate_isDist k hp n).2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p i = maxProb p)] at h1
    unfold modes
    linarith
  simp_rw [hsplit]
  simpa using tendsto_const_nhds.sub hrest

/-- When the maximum is attained by `i₀` only, repeated sharpening converges to the point
mass on `i₀`. -/
theorem sharpen_iterate_tendsto_single [DecidableEq ι] {k : ℕ} (hk : 2 ≤ k) (hp : IsDist p)
    {i₀ : ι} (h : ∀ j, j ≠ i₀ → p j < p i₀) :
    Tendsto (fun n => (sharpen k)^[n] p) atTop (𝓝 (Pi.single i₀ 1)) := by
  have := hp.nonempty
  have hmax : maxProb p = p i₀ := le_antisymm
    (maxProb_le fun j => if hj : j = i₀ then (congrArg p hj).le else (h j hj).le)
    (le_maxProb p i₀)
  have hmodes : modes p = {i₀} := by
    ext j
    rw [mem_modes, Finset.mem_singleton, hmax]
    refine ⟨fun hj => ?_, fun hj => congrArg p hj⟩
    by_contra hne
    exact (h j hne).ne hj
  rw [tendsto_pi_nhds]
  intro j
  by_cases hj : j = i₀
  · subst hj
    have h1 := sharpen_iterate_mass_modes hk hp
    rw [hmodes] at h1
    simpa using h1
  · rw [Pi.single_eq_of_ne hj]
    exact sharpen_iterate_tendsto_zero hk hp (hmax ▸ h j hj)

/-- Under repeated sharpening, the Shannon entropy tends to the logarithm of the number of
maximal outcomes. -/
theorem sharpen_iterate_entropy {k : ℕ} (hk : 2 ≤ k) (hp : IsDist p) :
    Tendsto (fun n => entropy ((sharpen k)^[n] p)) atTop (𝓝 (Real.log (modes p).card)) := by
  set c : ℝ := ((modes p).card : ℝ) with hc_def
  have hc : 0 < c := Nat.cast_pos.2 hp.modes_nonempty.card_pos
  have hmode : ∀ i ∈ modes p, Tendsto (fun n => (sharpen k)^[n] p i) atTop (𝓝 (1 / c)) := by
    intro i hi
    have hsum : ∀ n, ∑ j ∈ modes p, (sharpen k)^[n] p j = c * (sharpen k)^[n] p i := by
      intro n
      rw [Finset.sum_congr rfl fun j hj => ?_, Finset.sum_const, nsmul_eq_mul]
      rw [sharpen_iterate_apply k hp, sharpen_iterate_apply k hp, mem_modes.1 hi,
        mem_modes.1 hj]
    have h1 := (sharpen_iterate_mass_modes hk hp).const_mul (1 / c)
    simp only [hsum, mul_one] at h1
    refine h1.congr fun n => ?_
    field_simp
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), Tendsto
      (fun n => Real.negMulLog ((sharpen k)^[n] p i)) atTop
      (𝓝 (if p i = maxProb p then Real.negMulLog (1 / c) else 0)) := by
    intro i _
    split_ifs with hi
    · exact (Real.continuous_negMulLog.tendsto _).comp (hmode i (mem_modes.2 hi))
    · have hlt : p i < maxProb p := lt_of_le_of_ne (le_maxProb p i) hi
      have h0 := (Real.continuous_negMulLog.tendsto 0).comp
        (sharpen_iterate_tendsto_zero hk hp hlt)
      rw [Real.negMulLog_zero] at h0
      exact h0
  have hval : ∑ i, (if p i = maxProb p then Real.negMulLog (1 / c) else 0) = Real.log c := by
    rw [← Finset.sum_filter]
    change ∑ i ∈ modes p, Real.negMulLog (1 / c) = Real.log c
    rw [Finset.sum_const, nsmul_eq_mul, ← hc_def, Real.negMulLog, one_div, Real.log_inv,
      neg_mul_neg, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hlim : Tendsto (fun n => ∑ i, Real.negMulLog ((sharpen k)^[n] p i)) atTop
      (𝓝 (∑ i, (if p i = maxProb p then Real.negMulLog (1 / c) else 0))) :=
    tendsto_finsetSum Finset.univ hterm
  rw [hval] at hlim
  exact hlim

/-! ## An exogenous source keeps a floor -/

section Floor

variable {ε : ℝ}

omit [Fintype ι] in
theorem mix_apply (i : ι) : ((1 - ε) • r + ε • q) i = (1 - ε) * r i + ε * q i := rfl

/-- Mixing a distribution with the distribution `q` gives a distribution. -/
theorem mix_isDist (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : IsDist q) (hr : IsDist r) :
    IsDist ((1 - ε) • r + ε • q) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [mix_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hε1) (hr.1 i)) (mul_nonneg hε0 (hq.1 i))
  · simp only [mix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hr.2, hq.2]
    ring

omit [Fintype ι] in
/-- After mixing in `q` with weight `ε`, outcome `i` has probability at least `ε * q i`. -/
theorem floor_le_mix (hε1 : ε ≤ 1) (hr : ∀ i, 0 ≤ r i) (i : ι) :
    ε * q i ≤ ((1 - ε) • r + ε • q) i := by
  rw [mix_apply]
  have := mul_nonneg (sub_nonneg.2 hε1) (hr i)
  linarith

/-- After mixing in `q` with weight `ε`, no outcome has probability above
`(1 - ε) + ε * maxProb q`. -/
theorem mix_le (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : IsDist r) (i : ι) :
    ((1 - ε) • r + ε • q) i ≤ (1 - ε) + ε * maxProb q := by
  rw [mix_apply]
  have h1 := mul_le_mul_of_nonneg_left (hr.le_one i) (sub_nonneg.2 hε1)
  have h2 := mul_le_mul_of_nonneg_left (le_maxProb q i) hε0
  linarith

/-- One round of an arbitrary dynamics `S`, then mixing in the exogenous distribution `q`
with weight `ε`. -/
noncomputable def mixStep (S : (ι → ℝ) → ι → ℝ) (ε : ℝ) (q p : ι → ℝ) : ι → ℝ :=
  (1 - ε) • S p + ε • q

variable {S : (ι → ℝ) → ι → ℝ}

/-- The mixed step maps distributions to distributions. -/
theorem mixStep_isDist (hS : ∀ p, IsDist p → IsDist (S p)) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hq : IsDist q) (hp : IsDist p) : IsDist (mixStep S ε q p) :=
  mix_isDist hε0 hε1 hq (hS p hp)

/-- Every round of the mixed dynamics is a distribution. -/
theorem mixStep_iterate_isDist (hS : ∀ p, IsDist p → IsDist (S p)) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hq : IsDist q) (hp : IsDist p) (n : ℕ) :
    IsDist ((mixStep S ε q)^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact mixStep_isDist hS hε0 hε1 hq ih

/-- The floor: from the first round on, every outcome keeps probability at least `ε * q i`,
whatever the dynamics `S`. -/
theorem floor_le_mixStep_iterate (hS : ∀ p, IsDist p → IsDist (S p)) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hq : IsDist q) (hp : IsDist p) {n : ℕ} (hn : 1 ≤ n) (i : ι) :
    ε * q i ≤ (mixStep S ε q)^[n] p i := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact floor_le_mix hε1 (hS _ (mixStep_iterate_isDist hS hε0.le hε1 hq hp n)).1 i

/-- From the first round on, the largest probability is at most
`(1 - ε) + ε * maxProb q`. -/
theorem maxProb_mixStep_iterate_le (hS : ∀ p, IsDist p → IsDist (S p)) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hq : IsDist q) (hp : IsDist p) {n : ℕ} (hn : 1 ≤ n) :
    maxProb ((mixStep S ε q)^[n] p) ≤ (1 - ε) + ε * maxProb q := by
  have := hp.nonempty
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact maxProb_le (mix_le hε0.le hε1 (hS _ (mixStep_iterate_isDist hS hε0.le hε1 hq hp n)))

/-- From the first round on, the min-entropy is at least `-log ((1 - ε) + ε * maxProb q)`. -/
theorem minEntropy_mixStep_iterate (hS : ∀ p, IsDist p → IsDist (S p)) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hq : IsDist q) (hp : IsDist p) {n : ℕ} (hn : 1 ≤ n) :
    -Real.log ((1 - ε) + ε * maxProb q) ≤ minEntropy ((mixStep S ε q)^[n] p) :=
  neg_le_neg (Real.log_le_log (mixStep_iterate_isDist hS hε0.le hε1 hq hp n).maxProb_pos
    (maxProb_mixStep_iterate_le hS hε0 hε1 hq hp hn))

/-- The min-entropy floor is positive unless `q` is a point mass. -/
theorem floor_minEntropy_pos [DecidableEq ι] (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hq : IsDist q)
    (hq1 : ∀ i, q ≠ Pi.single i 1) : 0 < -Real.log ((1 - ε) + ε * maxProb q) := by
  have := hq.nonempty
  obtain ⟨i, hi⟩ := exists_eq_maxProb q
  have hlt : maxProb q < 1 := by
    rw [← hi]
    by_contra h
    exact hq1 i (hq.eq_single_of_one_le (not_lt.1 h))
  have hpos : 0 < (1 - ε) + ε * maxProb q := by
    have := mul_pos hε0 hq.maxProb_pos
    linarith
  have hlt1 : (1 - ε) + ε * maxProb q < 1 := by
    have := mul_lt_mul_of_pos_left hlt hε0
    linarith
  exact neg_pos.2 (Real.log_neg hpos hlt1)

/-- From the first round on, at least as many outcomes as `q` supports keep probability at
least `ε * c`, for any `c` below every positive value of `q` (in particular the smallest
one). -/
theorem card_support_le_mixStep_iterate (hS : ∀ p, IsDist p → IsDist (S p)) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hq : IsDist q) (hp : IsDist p) {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : ∀ i, 0 < q i → c ≤ q i) :
    (Finset.univ.filter fun i => 0 < q i).card ≤
      (Finset.univ.filter fun i => ε * c ≤ (mixStep S ε q)^[n] p i).card := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, (mul_le_mul_of_nonneg_left (hc i hi.2) hε0.le).trans
    (floor_le_mixStep_iterate hS hε0 hε1 hq hp hn i)⟩

end Floor

/-! ## Memory changes neither result -/

section Memory

variable {Mem : Type*}

/-- A system with a memory of type `Mem`, updated by an arbitrary `f`, whose distribution is
sharpened with exponent `k` every round. -/
noncomputable def memSharpen (f : Mem → (ι → ℝ) → Mem) (k : ℕ) (s : Mem × (ι → ℝ)) :
    Mem × (ι → ℝ) :=
  (f s.1 s.2, sharpen k s.2)

theorem memSharpen_iterate_snd (f : Mem → (ι → ℝ) → Mem) (k n : ℕ) (s : Mem × (ι → ℝ)) :
    ((memSharpen f k)^[n] s).2 = (sharpen k)^[n] s.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- Memory does not prevent collapse: whatever the memory type and the memory update `f`,
if the distribution is sharpened every round, every outcome below the largest probability
vanishes, the mass on the maximal outcomes tends to `1`, and the entropy tends to the
logarithm of the number of maximal outcomes. -/
theorem memory_sharpen_collapse (f : Mem → (ι → ℝ) → Mem) {k : ℕ} (hk : 2 ≤ k)
    (hp : IsDist p) (m : Mem) :
    (∀ i, p i < maxProb p →
      Tendsto (fun n => ((memSharpen f k)^[n] (m, p)).2 i) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∑ i ∈ modes p, ((memSharpen f k)^[n] (m, p)).2 i) atTop (𝓝 1) ∧
    Tendsto (fun n => entropy ((memSharpen f k)^[n] (m, p)).2) atTop
      (𝓝 (Real.log (modes p).card)) := by
  simp only [memSharpen_iterate_snd]
  exact ⟨fun i hi => sharpen_iterate_tendsto_zero hk hp hi, sharpen_iterate_mass_modes hk hp,
    sharpen_iterate_entropy hk hp⟩

/-- A system with a memory of type `Mem`, updated by an arbitrary `f`, whose next
distribution is any distribution `g m p` computed from the memory and the current
distribution, mixed with the exogenous `q` with weight `ε`. -/
noncomputable def memMix (f : Mem → (ι → ℝ) → Mem) (g : Mem → (ι → ℝ) → ι → ℝ) (ε : ℝ)
    (q : ι → ℝ) (s : Mem × (ι → ℝ)) : Mem × (ι → ℝ) :=
  (f s.1 s.2, (1 - ε) • g s.1 s.2 + ε • q)

/-- Memory cannot break the floor: whatever the memory type, the memory update `f` and the
distribution update `g`, from the first round on every outcome keeps probability at least
`ε * q i` and the min-entropy stays at least `-log ((1 - ε) + ε * maxProb q)`. -/
theorem memory_mix_floor (f : Mem → (ι → ℝ) → Mem) (g : Mem → (ι → ℝ) → ι → ℝ)
    (hg : ∀ m p, IsDist p → IsDist (g m p)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq : IsDist q) (hp : IsDist p) (m : Mem) {n : ℕ} (hn : 1 ≤ n) :
    (∀ i, ε * q i ≤ ((memMix f g ε q)^[n] (m, p)).2 i) ∧
    -Real.log ((1 - ε) + ε * maxProb q) ≤ minEntropy ((memMix f g ε q)^[n] (m, p)).2 := by
  have hinv : ∀ n, IsDist ((memMix f g ε q)^[n] (m, p)).2 := by
    intro n
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mix_isDist hε0.le hε1 hq (hg _ _ ih)
  have := hp.nonempty
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hr := hg ((memMix f g ε q)^[n] (m, p)).1 _ (hinv n)
  have hd := hinv (n + 1)
  rw [Function.iterate_succ_apply'] at hd ⊢
  exact ⟨floor_le_mix hε1 hr.1, neg_le_neg (Real.log_le_log hd.maxProb_pos
    (maxProb_le (mix_le hε0.le hε1 hr)))⟩

end Memory

end Mettapedia.InformationTheory.SharpeningCollapse
