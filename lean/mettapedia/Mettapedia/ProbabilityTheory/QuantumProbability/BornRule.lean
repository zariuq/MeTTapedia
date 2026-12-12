module

public import Mettapedia.ProbabilityTheory.Hypercube.SubspaceLogic

/-!
# The Born rule: what amplitudes do and do not fix

L. G. Meredith (*Finding Mind*, draft, Ch. 33 and Ch. 39) holds that complex amplitudes give
interference and do not by themselves give the Born rule. This module makes both halves precise.

## Weights on amplitudes

A weight `p : ℂ → ℝ` reads a probability off each amplitude of a state. `NormalizedIn n p` asks
that the weights of the amplitudes of every unit vector of `ℂⁿ` sum to `1`: every measurement
context with `n` outcomes is a probability distribution.

* `normalizedIn_two_three_iff`: a weight that is nonnegative on the unit disc and normalized in
  every context with two and with three outcomes is the Born weight `|z|²` on the unit disc, and
  conversely. `normalizedIn_all_iff`: the same with every dimension.
* The proof: contexts with two outcomes make `p` depend on `|z|²` only; contexts with three
  outcomes make the resulting function of `|z|²` additive; a nonnegative additive function on
  `[0, 1]` with value `1` at `1` is the identity (`eq_self_of_additive`).
* Controls: `normalizedIn_normSq` (Born weights are normalized in every dimension);
  `normalizedIn_two_not_sufficient` (`stepWeight`, normalized in dimension two only, not Born);
  `normalizedIn_three_not_sufficient` (`thirdWeight`, the constant `1/3`, normalized in dimension
  three only, not Born).

So the principle that yields Born weights is noncontextual normalization across measurement
contexts of different sizes; the amplitudes of a single context size do not fix it.

## Measures on the subspace lattice

* `IsSubspaceMeasure`: normalized, nonnegative, additive on orthogonal subspaces
  (`IsSubspaceMeasure.map_bot`: `μ ⊥ = 0`). `IsBornOnLines`: some matrix `ρ` gives every line
  the weight `re (v* ρ v) / ‖v‖²`.
* Positive controls: `bornMeasure_isSubspaceMeasure` and `bornMeasure_isBornOnLines` (the Born
  measure `K ↦ ‖P_K ψ‖²` of a unit vector; `starProjection_sup_apply` gives additivity). Negative
  control: `not_isSubspaceMeasure_indicator`.
* `twoLevel ℓ t`: weight `t` on a line `ℓ`, `1 - t` on `ℓᗮ`, `1/2` on every other line. On a
  plane it is a measure (`twoLevel_isSubspaceMeasure`); on a qubit it is of Born form exactly when
  `t = 1/2` (`twoLevel_isBornOnLines_iff`).
* `isSubspaceMeasure_iff_of_finrank_eq_two`: on a plane, a measure is exactly a frame function on
  orthogonal pairs of lines; nothing couples one pair to another.
* `exists_isSubspaceMeasure_not_isBornOnLines`: **Gleason's theorem fails for a qubit.**
* `exists_isSubspaceMeasure_two_valued`: a `{0, 1}`-valued measure on a qubit's subspace lattice;
  negative control `bornMeasure_single_not_two_valued`.

Gleason's theorem (A. M. Gleason, "Measures on the closed subspaces of a Hilbert space",
J. Math. Mech. 6 (1957) 885–893) is the counterpart in dimension at least three: there every
measure on the subspace lattice is `K ↦ tr (ρ P_K)` for a density matrix `ρ`. It is not
formalized here. The Kochen–Specker theorem (S. Kochen and E. P. Specker, "The problem of hidden
variables in quantum mechanics", J. Math. Mech. 17 (1967) 59–87), which also follows from
Gleason's, rules out `{0, 1}`-valued measures in dimension at least three; on a qubit there is one
(`twoValued`, `exists_isSubspaceMeasure_two_valued`).

In both halves the Born rule is fixed by how measurement contexts constrain one another: contexts
of sizes two and three for weights on amplitudes, orthogonal bases sharing a line for measures on
subspaces. On a qubit two distinct orthogonal pairs of lines share no line, and a measure is
unconstrained from one pair to the next (`isSubspaceMeasure_iff_of_finrank_eq_two`).

The subspace lattice and its embedding of the hypercube's quantum vertex are in
`Mettapedia.ProbabilityTheory.Hypercube.SubspaceLogic`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.ProbabilityTheory.QuantumProbability.BornRule

open Mettapedia.ProbabilityTheory.Hypercube.SubspaceLogic
open Module (finrank)
open scoped InnerProductSpace Matrix

/-! ## A nonnegative additive function on the unit interval is the identity -/

/-- A function on `[0, 1]` that is nonnegative, additive and `1` at `1` is the identity: it is
monotone, it is `k/m` at `k/m`, and the rationals squeeze it. -/
theorem eq_self_of_additive {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f t)
    (hadd : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → f (a + b) = f a + f b) (h1 : f 1 = 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : f t = t := by
  have f0 : f 0 = 0 := by
    have := hadd 0 0 le_rfl le_rfl (by norm_num)
    rw [add_zero] at this
    linarith
  have mono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → f a ≤ f b := by
    intro a b ha hab hb
    have := hadd a (b - a) ha (by linarith) (by linarith)
    rw [add_sub_cancel] at this
    linarith [hf (b - a) (by linarith) (by linarith)]
  have nsmul : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → k * x ≤ 1 → f (k * x) = k * f x := by
    intro k x hx
    induction k with
    | zero => simp [f0]
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      have hk' : (k : ℝ) * x ≤ 1 := by nlinarith
      rw [add_mul, one_mul, hadd (k * x) x (by positivity) hx (by linarith), ih hk']
      ring
  have frac : ∀ k m : ℕ, 0 < m → k ≤ m → f (k / m) = k / m := by
    intro k m hm hkm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hunit : f (1 / m) = 1 / m := by
      have := nsmul m (1 / m) (by positivity) (by rw [mul_one_div, div_self hm'.ne'])
      rw [mul_one_div, div_self hm'.ne', h1] at this
      rw [eq_div_iff hm'.ne']
      linarith
    have := nsmul k (1 / m) (by positivity)
      (by rw [mul_one_div]; exact div_le_one_of_le₀ (by exact_mod_cast hkm) hm'.le)
    rwa [mul_one_div, hunit, mul_one_div] at this
  have lower : ∀ s, 0 ≤ s → s ≤ 1 → s ≤ f s := by
    intro s hs hs₁
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    have hm : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hk₁ : (⌊s * (n + 1 : ℕ)⌋₊ : ℝ) ≤ s * (n + 1 : ℕ) := Nat.floor_le (by positivity)
    have hk₂ : s * (n + 1 : ℕ) < ⌊s * (n + 1 : ℕ)⌋₊ + 1 := Nat.lt_floor_add_one _
    have hkm : ⌊s * (n + 1 : ℕ)⌋₊ ≤ n + 1 := by
      have : (⌊s * (n + 1 : ℕ)⌋₊ : ℝ) ≤ (n + 1 : ℕ) := hk₁.trans (by nlinarith)
      exact_mod_cast this
    have hks : (⌊s * (n + 1 : ℕ)⌋₊ : ℝ) / (n + 1 : ℕ) ≤ s := by
      rw [div_le_iff₀ hm]
      exact hk₁
    have hfs := mono _ s (by positivity) hks hs₁
    rw [frac _ (n + 1) (by omega) hkm] at hfs
    have hlt' : s < (⌊s * (n + 1 : ℕ)⌋₊ : ℝ) / (n + 1 : ℕ) + 1 / (n + 1 : ℕ) := by
      rw [← add_div, lt_div_iff₀ hm]
      exact hk₂
    push_cast at hn hlt' hfs
    linarith
  have hsum := hadd t (1 - t) ht₀ (by linarith) (by linarith)
  rw [add_sub_cancel, h1] at hsum
  linarith [lower t ht₀ ht₁, lower (1 - t) (by linarith) (by linarith)]

/-! ## Born weights from noncontextual normalization -/

/-- A weight `p` on amplitudes is **normalized in dimension `n`** when, for every unit vector of
`ℂⁿ`, the weights of its amplitudes sum to `1`: every measurement context with `n` outcomes,
read from the amplitudes alone, is a probability distribution. -/
def NormalizedIn (n : ℕ) (p : ℂ → ℝ) : Prop :=
  ∀ ψ : EuclideanSpace ℂ (Fin n), ‖ψ‖ = 1 → ∑ i, p (ψ i) = 1

theorem normalizedIn_iff {n : ℕ} {p : ℂ → ℝ} :
    NormalizedIn n p ↔
      ∀ v : Fin n → ℂ, ∑ i, Complex.normSq (v i) = 1 → ∑ i, p (v i) = 1 := by
  constructor
  · intro h v hv
    have := h (WithLp.toLp 2 v) (by
      rw [EuclideanSpace.norm_eq]
      simp [← Complex.normSq_eq_norm_sq, hv])
    simpa using this
  · intro h ψ hψ
    apply h
    have := EuclideanSpace.norm_sq_eq ψ
    rw [hψ] at this
    simp [Complex.normSq_eq_norm_sq, ← this]

theorem NormalizedIn.two {p : ℂ → ℝ} (h : NormalizedIn 2 p) {a b : ℂ}
    (hab : Complex.normSq a + Complex.normSq b = 1) : p a + p b = 1 := by
  simpa [Fin.sum_univ_two] using normalizedIn_iff.1 h ![a, b] (by simpa [Fin.sum_univ_two])

theorem NormalizedIn.three {p : ℂ → ℝ} (h : NormalizedIn 3 p) {a b c : ℂ}
    (habc : Complex.normSq a + Complex.normSq b + Complex.normSq c = 1) :
    p a + p b + p c = 1 := by
  simpa [Fin.sum_univ_three] using
    normalizedIn_iff.1 h ![a, b, c] (by simpa [Fin.sum_univ_three])

/-- The Born weight is normalized in every dimension. -/
theorem normalizedIn_of_eqOn_disc {p : ℂ → ℝ} (hp : ∀ z, ‖z‖ ≤ 1 → p z = Complex.normSq z)
    (n : ℕ) : NormalizedIn n p := by
  intro ψ hψ
  have := EuclideanSpace.norm_sq_eq ψ
  rw [hψ] at this
  rw [Finset.sum_congr rfl fun i _ => hp _ (hψ ▸ PiLp.norm_apply_le ψ i)]
  simp [Complex.normSq_eq_norm_sq, ← this]

theorem normalizedIn_normSq (n : ℕ) : NormalizedIn n Complex.normSq :=
  normalizedIn_of_eqOn_disc (fun _ _ => rfl) n

/-- **Born weights from noncontextual normalization.** A weight on amplitudes that is
nonnegative on the unit disc and normalized in every context with two and with three outcomes
is the Born weight `|z|²` on the unit disc; conversely the Born weight is normalized in every
dimension. -/
theorem normalizedIn_two_three_iff {p : ℂ → ℝ} :
    ((∀ z, ‖z‖ ≤ 1 → 0 ≤ p z) ∧ NormalizedIn 2 p ∧ NormalizedIn 3 p) ↔
      ∀ z, ‖z‖ ≤ 1 → p z = Complex.normSq z := by
  refine ⟨fun ⟨hp, h₂, h₃⟩ => ?_, fun h =>
    ⟨fun z hz => (h z hz).symm ▸ Complex.normSq_nonneg z, normalizedIn_of_eqOn_disc h 2,
      normalizedIn_of_eqOn_disc h 3⟩⟩
  have nsq : ∀ t : ℝ, 0 ≤ t → Complex.normSq ((Real.sqrt t : ℝ) : ℂ) = t := fun t ht => by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt ht]
  have compl : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      p ((Real.sqrt t : ℝ) : ℂ) + p ((Real.sqrt (1 - t) : ℝ) : ℂ) = 1 := fun t ht ht₁ =>
    h₂.two (by rw [nsq t ht, nsq (1 - t) (by linarith)]; ring)
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p ((Real.sqrt t : ℝ) : ℂ) = t := by
    intro t ht ht₁
    have hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
        p ((Real.sqrt (a + b) : ℝ) : ℂ) =
          p ((Real.sqrt a : ℝ) : ℂ) + p ((Real.sqrt b : ℝ) : ℂ) := by
      intro a b ha hb hab
      have e₃ := h₃.three (a := ((Real.sqrt a : ℝ) : ℂ)) (b := ((Real.sqrt b : ℝ) : ℂ))
        (c := ((Real.sqrt (1 - (a + b)) : ℝ) : ℂ))
        (by rw [nsq a ha, nsq b hb, nsq _ (by linarith)]; ring)
      have e₂ := compl (a + b) (by linarith) hab
      linarith
    have f0 : p ((Real.sqrt 0 : ℝ) : ℂ) = 0 := by
      have := hadd 0 0 le_rfl le_rfl (by norm_num)
      rw [add_zero] at this
      linarith
    have f1 : p ((Real.sqrt 1 : ℝ) : ℂ) = 1 := by
      have := compl 0 le_rfl zero_le_one
      rw [f0, sub_zero] at this
      linarith
    exact eq_self_of_additive (f := fun t => p ((Real.sqrt t : ℝ) : ℂ))
      (fun s hs hs₁ => hp _ (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.2 hs₁))
      hadd f1 ht ht₁
  intro z hz
  have hz₂ : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have e₁ := h₂.two (a := z) (b := ((Real.sqrt (1 - Complex.normSq z) : ℝ) : ℂ))
    (by rw [nsq _ (by linarith)]; ring)
  have e₂ := compl (Complex.normSq z) (Complex.normSq_nonneg z) hz₂
  rw [key _ (Complex.normSq_nonneg z) hz₂] at e₂
  linarith

/-- **Noncontextual normalization across all measurement contexts forces Born weights.** -/
theorem normalizedIn_all_iff {p : ℂ → ℝ} :
    ((∀ z, ‖z‖ ≤ 1 → 0 ≤ p z) ∧ ∀ n, NormalizedIn n p) ↔
      ∀ z, ‖z‖ ≤ 1 → p z = Complex.normSq z :=
  ⟨fun ⟨hp, h⟩ => normalizedIn_two_three_iff.1 ⟨hp, h 2, h 3⟩, fun h =>
    ⟨(normalizedIn_two_three_iff.2 h).1, normalizedIn_of_eqOn_disc h⟩⟩

/-! ### Controls: one context size alone does not force Born weights -/

/-- A weight that reads only whether an amplitude is `0`, a unit, or strictly between. -/
noncomputable def stepWeight (z : ℂ) : ℝ :=
  if z = 0 then 0 else if ‖z‖ < 1 then 1 / 2 else 1

theorem stepWeight_nonneg (z : ℂ) : 0 ≤ stepWeight z := by
  unfold stepWeight
  split_ifs <;> norm_num

theorem stepWeight_normalizedIn_two : NormalizedIn 2 stepWeight := by
  rw [normalizedIn_iff]
  intro v hv
  simp only [Fin.sum_univ_two, Complex.normSq_eq_norm_sq] at hv ⊢
  have n₀ := norm_nonneg (v 0)
  have n₁ := norm_nonneg (v 1)
  unfold stepWeight
  by_cases h₀ : v 0 = 0
  · have hv1 : ‖v 1‖ = 1 := by
      rw [h₀, norm_zero] at hv
      nlinarith
    have : v 1 ≠ 0 := fun h => by rw [h, norm_zero] at hv1; exact zero_ne_one hv1
    simp [h₀, this, hv1]
  · by_cases hl : ‖v 0‖ < 1
    · have pos₀ : 0 < ‖v 0‖ := norm_pos_iff.2 h₀
      have h₁ : v 1 ≠ 0 := fun h => by
        rw [h, norm_zero] at hv
        nlinarith
      have hl₁ : ‖v 1‖ < 1 := by nlinarith
      simp only [h₀, h₁, hl, hl₁, ite_false, ite_true]
      norm_num
    · have h₁ : v 1 = 0 := by
        rw [← norm_eq_zero]
        nlinarith
      simp [h₀, hl, h₁]

theorem stepWeight_not_normalizedIn_three : ¬ NormalizedIn 3 stepWeight := by
  rw [normalizedIn_iff]
  intro h
  have := h ![2 / 3, 2 / 3, 1 / 3] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num [Complex.normSq_apply])
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, stepWeight] at this
  norm_num at this

/-- A weight equal to `1/3` on every amplitude. -/
noncomputable def thirdWeight (_ : ℂ) : ℝ := 1 / 3

theorem thirdWeight_normalizedIn_three : NormalizedIn 3 thirdWeight := by
  intro ψ _
  simp [thirdWeight]

theorem thirdWeight_not_normalizedIn_two : ¬ NormalizedIn 2 thirdWeight := by
  rw [normalizedIn_iff]
  intro h
  have := h ![1, 0] (by simp [Fin.sum_univ_two])
  simp only [Fin.sum_univ_two, thirdWeight] at this
  norm_num at this

/-- **Contexts with two outcomes alone do not force Born weights.** -/
theorem normalizedIn_two_not_sufficient :
    ∃ p : ℂ → ℝ, (∀ z, 0 ≤ p z) ∧ NormalizedIn 2 p ∧ ¬ NormalizedIn 3 p ∧
      ∃ z, ‖z‖ ≤ 1 ∧ p z ≠ Complex.normSq z :=
  ⟨stepWeight, stepWeight_nonneg, stepWeight_normalizedIn_two,
    stepWeight_not_normalizedIn_three, 1 / 2, by norm_num, by
      simp only [stepWeight]
      norm_num [Complex.normSq_apply]⟩

/-- **Contexts with three outcomes alone do not force Born weights.** -/
theorem normalizedIn_three_not_sufficient :
    ∃ p : ℂ → ℝ, (∀ z, 0 ≤ p z) ∧ NormalizedIn 3 p ∧ ¬ NormalizedIn 2 p ∧
      ∃ z, ‖z‖ ≤ 1 ∧ p z ≠ Complex.normSq z :=
  ⟨thirdWeight, fun _ => by norm_num [thirdWeight], thirdWeight_normalizedIn_three,
    thirdWeight_not_normalizedIn_two, 0, by norm_num, by norm_num [thirdWeight]⟩

/-! ## Measures on the subspace lattice -/

section SubspaceMeasure

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A **probability measure on the subspace lattice**: normalized, nonnegative, and additive on
orthogonal subspaces. Gleason (1957) calls its restriction to unit vectors a frame function. -/
structure IsSubspaceMeasure (μ : Submodule 𝕜 E → ℝ) : Prop where
  map_top : μ ⊤ = 1
  nonneg : ∀ K, 0 ≤ μ K
  map_sup : ∀ K L : Submodule 𝕜 E, K ≤ Lᗮ → μ (K ⊔ L) = μ K + μ L

theorem IsSubspaceMeasure.map_bot {μ : Submodule 𝕜 E → ℝ} (h : IsSubspaceMeasure μ) :
    μ ⊥ = 0 := by
  have := h.map_sup ⊥ ⊥ bot_le
  rw [sup_bot_eq] at this
  linarith

/-- The projection onto the join of orthogonal subspaces is the sum of the projections. -/
theorem starProjection_sup_apply [FiniteDimensional 𝕜 E] {K L : Submodule 𝕜 E} (h : K ≤ Lᗮ)
    (ψ : E) : (K ⊔ L).starProjection ψ = K.starProjection ψ + L.starProjection ψ := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.add_mem_sup (K.starProjection_apply_mem ψ) (L.starProjection_apply_mem ψ)
  · intro w hw
    obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.1 hw
    have e₁ : ⟪ψ - K.starProjection ψ, k⟫_𝕜 = 0 := K.starProjection_inner_eq_zero ψ k hk
    have e₂ : ⟪ψ - L.starProjection ψ, l⟫_𝕜 = 0 := L.starProjection_inner_eq_zero ψ l hl
    have e₃ : ⟪L.starProjection ψ, k⟫_𝕜 = 0 :=
      Submodule.inner_right_of_mem_orthogonal (L.starProjection_apply_mem ψ) (h hk)
    have e₄ : ⟪K.starProjection ψ, l⟫_𝕜 = 0 :=
      Submodule.inner_left_of_mem_orthogonal hl (h (K.starProjection_apply_mem ψ))
    rw [inner_add_right,
      show ψ - (K.starProjection ψ + L.starProjection ψ) =
        (ψ - K.starProjection ψ) - L.starProjection ψ by abel, inner_sub_left, e₁, e₃,
      show (ψ - K.starProjection ψ) - L.starProjection ψ =
        (ψ - L.starProjection ψ) - K.starProjection ψ by abel, inner_sub_left, e₂, e₄]
    simp

variable (𝕜) in
/-- The **Born measure** of a vector `ψ`: the squared length of its projection on each
subspace. -/
noncomputable def bornMeasure [FiniteDimensional 𝕜 E] (ψ : E) (K : Submodule 𝕜 E) : ℝ :=
  ‖K.starProjection ψ‖ ^ 2

/-- **Positive control**: the Born measure of a unit vector is a measure on the subspace
lattice. -/
theorem bornMeasure_isSubspaceMeasure [FiniteDimensional 𝕜 E] {ψ : E} (hψ : ‖ψ‖ = 1) :
    IsSubspaceMeasure (bornMeasure 𝕜 ψ) where
  map_top := by simp [bornMeasure, Submodule.starProjection_top, hψ]
  nonneg _ := sq_nonneg _
  map_sup K L h := by
    have horth : ⟪K.starProjection ψ, L.starProjection ψ⟫_𝕜 = 0 :=
      Submodule.inner_left_of_mem_orthogonal (L.starProjection_apply_mem ψ)
        (h (K.starProjection_apply_mem ψ))
    simp only [bornMeasure]
    rw [starProjection_sup_apply h, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- **A negative control**: weight `1` on every nonzero subspace is not additive. -/
theorem not_isSubspaceMeasure_indicator :
    ¬ IsSubspaceMeasure (fun K : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) =>
      if K = ⊥ then (0 : ℝ) else 1) := by
  intro h
  have e₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 := by simp
  have e₁ : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ≠ 0 := by simp
  have horth : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1⟫_ℂ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have hle : ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ≤
      (ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ))ᗮ :=
    (orthogonal_span_singleton_eq (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 2)) e₀ e₁ horth).ge
  have := h.map_sup _ _ hle
  simp at this

/-- `μ` is **of Born form on lines** when some matrix `ρ` gives the weight of the line of every
nonzero `v` as the normalized quadratic form `re (v* ρ v) / ‖v‖²`. -/
def IsBornOnLines {ι : Type*} [Fintype ι] (μ : Submodule 𝕜 (EuclideanSpace 𝕜 ι) → ℝ) : Prop :=
  ∃ ρ : Matrix ι ι 𝕜, ∀ v : EuclideanSpace 𝕜 ι, v ≠ 0 →
    μ (𝕜 ∙ v) = RCLike.re (star (WithLp.ofLp v) ⬝ᵥ ρ *ᵥ WithLp.ofLp v) / ‖v‖ ^ 2

/-- **Positive control**: the Born measure of `ψ` is of Born form, with `ρ = ψ ψ*`. -/
theorem bornMeasure_isBornOnLines {ι : Type*} [Fintype ι] (ψ : EuclideanSpace 𝕜 ι) :
    IsBornOnLines (bornMeasure 𝕜 ψ) := by
  refine ⟨Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)), fun v _ => ?_⟩
  rw [bornMeasure, norm_sq_starProjection_span]
  congr 1
  have : star (WithLp.ofLp v) ⬝ᵥ Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) *ᵥ
      WithLp.ofLp v = ⟪v, ψ⟫_𝕜 * (starRingEnd 𝕜) ⟪v, ψ⟫_𝕜 := by
    simp only [dotProduct, Matrix.mulVec, PiLp.inner_apply,
      RCLike.inner_apply, map_sum, map_mul, RCLike.conj_conj, Finset.sum_mul, Finset.mul_sum,
      Pi.star_apply, RCLike.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
    ring
  rw [this, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

end SubspaceMeasure

/-! ## Gleason's theorem fails for a qubit -/

section Rank

variable {R V : Type*} [DivisionRing R] [AddCommGroup V] [Module R V]

theorem ne_bot_of_finrank_eq_one {K : Submodule R V} (hK : finrank R K = 1) : K ≠ ⊥ := by
  rintro rfl
  rw [finrank_bot] at hK
  exact zero_ne_one hK

theorem ne_top_of_finrank_eq_one (hV : finrank R V = 2) {K : Submodule R V}
    (hK : finrank R K = 1) : K ≠ ⊤ := by
  rintro rfl
  rw [finrank_top, hV] at hK
  omega

end Rank

section TwoLevel

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

open Classical in
/-- The **two-level measure** of a line `ℓ` with weight `t`: `t` on `ℓ`, `1 - t` on `ℓᗮ`, `1/2`
on every other line, `0` on `⊥` and `1` on `⊤`. -/
noncomputable def twoLevel (ℓ : Submodule 𝕜 E) (t : ℝ) (K : Submodule 𝕜 E) : ℝ :=
  if K = ⊥ then 0 else if K = ⊤ then 1 else if K = ℓ then t else if K = ℓᗮ then 1 - t else 1 / 2

variable [FiniteDimensional 𝕜 E]

/-- A line is not its own orthocomplement. -/
theorem ne_orthogonal_of_finrank_eq_one {L : Submodule 𝕜 E} (hL : finrank 𝕜 L = 1) : L ≠ Lᗮ :=
  fun h => ne_bot_of_finrank_eq_one hL (by rw [← L.inf_orthogonal_eq_bot, ← h, inf_idem])

/-- On a line and its orthocomplement the two-level measure sums to `1`. -/
theorem twoLevel_orthogonal_add (hE : finrank 𝕜 E = 2) {ℓ L : Submodule 𝕜 E}
    (hℓ : finrank 𝕜 ℓ = 1) (hL : finrank 𝕜 L = 1) (t : ℝ) :
    twoLevel ℓ t Lᗮ + twoLevel ℓ t L = 1 := by
  have hL' := finrank_orthogonal_of_finrank_eq_one hE hL
  have hℓℓ : ℓ ≠ ℓᗮ := ne_orthogonal_of_finrank_eq_one hℓ
  unfold twoLevel
  rw [ite_eq_right (ne_bot_of_finrank_eq_one hL'), ite_eq_right (ne_top_of_finrank_eq_one hE hL'),
    ite_eq_right (ne_bot_of_finrank_eq_one hL), ite_eq_right (ne_top_of_finrank_eq_one hE hL)]
  by_cases h₁ : L = ℓ
  · subst h₁
    simp [hℓℓ.symm]
  · by_cases h₂ : L = ℓᗮ
    · subst h₂
      simp [Submodule.orthogonal_orthogonal, h₁]
    · have h₃ : Lᗮ ≠ ℓ := fun h => h₂ (by rw [← h, Submodule.orthogonal_orthogonal])
      have h₄ : Lᗮ ≠ ℓᗮ := fun h =>
        h₁ (by rw [← L.orthogonal_orthogonal, h, ℓ.orthogonal_orthogonal])
      rw [ite_eq_right h₃, ite_eq_right h₄, ite_eq_right h₁, ite_eq_right h₂]
      norm_num

/-- **On a plane, a measure on the subspace lattice is a frame function on orthogonal pairs**:
exactly a nonnegative function, `0` on `⊥` and `1` on `⊤`, whose values on a line and its
orthocomplement sum to `1`. Nothing couples one orthogonal pair of lines to another. -/
theorem isSubspaceMeasure_iff_of_finrank_eq_two (hE : finrank 𝕜 E = 2)
    {μ : Submodule 𝕜 E → ℝ} :
    IsSubspaceMeasure μ ↔ μ ⊥ = 0 ∧ μ ⊤ = 1 ∧ (∀ K, 0 ≤ μ K) ∧
      ∀ L : Submodule 𝕜 E, finrank 𝕜 L = 1 → μ Lᗮ + μ L = 1 := by
  constructor
  · intro h
    refine ⟨h.map_bot, h.map_top, h.nonneg, fun L _ => ?_⟩
    rw [← h.map_sup Lᗮ L le_rfl, sup_comm, Submodule.sup_orthogonal_of_hasOrthogonalProjection,
      h.map_top]
  · rintro ⟨hbot, htop, hnn, hline⟩
    refine ⟨htop, hnn, fun K L h => ?_⟩
    by_cases hK : K = ⊥
    · rw [hK, bot_sup_eq, hbot, zero_add]
    by_cases hL : L = ⊥
    · rw [hL, sup_bot_eq, hbot, add_zero]
    have pK : 0 < finrank 𝕜 K := Nat.pos_of_ne_zero fun h0 => hK (Submodule.finrank_eq_zero.1 h0)
    have pL : 0 < finrank 𝕜 L := Nat.pos_of_ne_zero fun h0 => hL (Submodule.finrank_eq_zero.1 h0)
    have hle := Submodule.finrank_mono h
    have hsum := L.finrank_add_finrank_orthogonal
    have hL₁ : finrank 𝕜 L = 1 := by omega
    have hKL : K = Lᗮ := Submodule.eq_of_le_of_finrank_eq h (by omega)
    rw [hKL, sup_comm, Submodule.sup_orthogonal_of_hasOrthogonalProjection, htop, hline L hL₁]

/-- **The two-level measure is a measure on the subspace lattice** of a plane. -/
theorem twoLevel_isSubspaceMeasure (hE : finrank 𝕜 E = 2) {ℓ : Submodule 𝕜 E}
    (hℓ : finrank 𝕜 ℓ = 1) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsSubspaceMeasure (twoLevel ℓ t) := by
  have htop : (⊤ : Submodule 𝕜 E) ≠ ⊥ := fun h =>
    ne_bot_of_finrank_eq_one hℓ (eq_bot_iff.2 (h ▸ le_top))
  refine (isSubspaceMeasure_iff_of_finrank_eq_two hE).2 ⟨by simp [twoLevel], by
    simp [twoLevel, htop], fun K => ?_, fun L hL => twoLevel_orthogonal_add hE hℓ hL t⟩
  unfold twoLevel
  split_ifs <;> linarith

open Classical in
/-- A **two-valued measure** on a plane: on each orthogonal pair of lines, weight `1` on the line
that comes first in a well-ordering of the subspaces and `0` on the other. -/
noncomputable def twoValued (K : Submodule 𝕜 E) : ℝ :=
  if K = ⊥ then 0 else if K = ⊤ then 1 else if WellOrderingRel K Kᗮ then 1 else 0

omit [FiniteDimensional 𝕜 E] in
theorem twoValued_eq_zero_or_one (K : Submodule 𝕜 E) : twoValued K = 0 ∨ twoValued K = 1 := by
  unfold twoValued
  split_ifs <;> simp

/-- **The two-valued measure is a measure on the subspace lattice** of a plane: the
Kochen–Specker obstruction is absent in dimension two. -/
theorem twoValued_isSubspaceMeasure (hE : finrank 𝕜 E = 2) :
    IsSubspaceMeasure (twoValued : Submodule 𝕜 E → ℝ) := by
  have hpos : 0 < finrank 𝕜 E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  have htop : (⊤ : Submodule 𝕜 E) ≠ ⊥ := top_ne_bot
  refine (isSubspaceMeasure_iff_of_finrank_eq_two hE).2 ⟨by simp [twoValued], by
    simp [twoValued, htop], fun K => ?_, fun L hL => ?_⟩
  · rcases twoValued_eq_zero_or_one K with h | h <;> simp [h]
  · have hL' := finrank_orthogonal_of_finrank_eq_one hE hL
    unfold twoValued
    rw [ite_eq_right (ne_bot_of_finrank_eq_one hL'), ite_eq_right (ne_top_of_finrank_eq_one hE hL'),
      ite_eq_right (ne_bot_of_finrank_eq_one hL), ite_eq_right (ne_top_of_finrank_eq_one hE hL),
      Submodule.orthogonal_orthogonal]
    rcases trichotomous_of WellOrderingRel L Lᗮ with h | h | h
    · rw [ite_eq_right (asymm h), ite_eq_left h]
      norm_num
    · exact absurd h (ne_orthogonal_of_finrank_eq_one hL)
    · rw [ite_eq_left h, ite_eq_right (asymm h)]
      norm_num

end TwoLevel



section QubitGleason

variable {𝕜 : Type*} [RCLike 𝕜]

theorem ne_zero_of_apply_ne_zero {ι : Type*} {v : EuclideanSpace 𝕜 ι} {i : ι} (h : v i ≠ 0) :
    v ≠ 0 := by
  rintro rfl
  simp at h

theorem twoLevel_span_of_ne_zero {t : ℝ} {v : EuclideanSpace 𝕜 (Fin 2)} (h₀ : v 0 ≠ 0)
    (h₁ : v 1 ≠ 0) :
    twoLevel (𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) t (𝕜 ∙ v) = 1 / 2 := by
  have hv : v ≠ 0 := ne_zero_of_apply_ne_zero h₀
  have e₀ : EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) ≠ 0 := by simp
  have e₁ : EuclideanSpace.single (1 : Fin 2) (1 : 𝕜) ≠ 0 := by simp
  have hperp := orthogonal_span_singleton_eq (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := 2)) e₀ e₁
    (by simp [EuclideanSpace.inner_single_left])
  have n₀ : 𝕜 ∙ v ≠ 𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) := fun h => by
    have hm : v ∈ 𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) := by
      rw [← h]
      exact Submodule.mem_span_singleton_self v
    exact h₁ (mem_span_single_iff.1 hm 1 (by decide))
  have n₁ : 𝕜 ∙ v ≠ (𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜))ᗮ := fun h => by
    have hm : v ∈ 𝕜 ∙ EuclideanSpace.single (1 : Fin 2) (1 : 𝕜) := by
      rw [← hperp, ← h]
      exact Submodule.mem_span_singleton_self v
    exact h₀ (mem_span_single_iff.1 hm 0 (by decide))
  unfold twoLevel
  rw [ite_eq_right (ne_bot_of_finrank_eq_one (finrank_span_singleton hv)),
    ite_eq_right (ne_top_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := 2)) (finrank_span_singleton hv)),
    ite_eq_right n₀, ite_eq_right n₁]

theorem twoLevel_span_single_zero {t : ℝ} :
    twoLevel (𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) t
      (𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) = t := by
  have e₀ : EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) ≠ 0 := by simp
  unfold twoLevel
  rw [ite_eq_right (ne_bot_of_finrank_eq_one (finrank_span_singleton e₀)),
    ite_eq_right (ne_top_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := 2)) (finrank_span_singleton e₀)),
    ite_eq_left rfl]

theorem twoLevel_span_single_one {t : ℝ} :
    twoLevel (𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) t
      (𝕜 ∙ EuclideanSpace.single (1 : Fin 2) (1 : 𝕜)) = 1 - t := by
  have e₀ : EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) ≠ 0 := by simp
  have e₁ : EuclideanSpace.single (1 : Fin 2) (1 : 𝕜) ≠ 0 := by simp
  have hperp := orthogonal_span_singleton_eq (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := 2)) e₀ e₁
    (by simp [EuclideanSpace.inner_single_left])
  have h01 : (𝕜 ∙ EuclideanSpace.single (1 : Fin 2) (1 : 𝕜)) ≠
      𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) := fun h => by
    have hm : EuclideanSpace.single (1 : Fin 2) (1 : 𝕜) ∈
        𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) := by
      rw [← h]
      exact Submodule.mem_span_singleton_self _
    have := mem_span_single_iff.1 hm 1 (by decide)
    simp at this
  unfold twoLevel
  rw [ite_eq_right (ne_bot_of_finrank_eq_one (finrank_span_singleton e₁)),
    ite_eq_right (ne_top_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := 2)) (finrank_span_singleton e₁)),
    ite_eq_right h01, ite_eq_left hperp.symm]

/-- **Born form of the two-level measure.** On a qubit, the two-level measure of the line `⟨e₀⟩`
with weight `t` is of Born form on lines exactly when `t = 1/2`, the maximally mixed state. -/
theorem twoLevel_isBornOnLines_iff {t : ℝ} :
    IsBornOnLines (twoLevel (𝕜 ∙ EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) t) ↔ t = 1 / 2 := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have a := hρ (EuclideanSpace.single 0 1) (by simp)
    have d := hρ (EuclideanSpace.single 1 1) (by simp)
    have b := hρ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
      (ne_zero_of_apply_ne_zero (i := 0) (by simp))
    have c := hρ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2)
      (ne_zero_of_apply_ne_zero (i := 0) (by simp))
    rw [twoLevel_span_of_ne_zero (by simp) (by simp)] at b c
    rw [twoLevel_span_single_zero, EuclideanSpace.norm_sq_eq] at a
    rw [twoLevel_span_single_one, EuclideanSpace.norm_sq_eq] at d
    rw [EuclideanSpace.norm_sq_eq] at b c
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at a b c d
    norm_num at a b c d
    linarith
  · rintro rfl
    refine ⟨((1 / 2 : ℝ) : 𝕜) • 1, fun v hv => ?_⟩
    have hvv : RCLike.re (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v) = ‖v‖ ^ 2 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      RCLike.re_ofReal_mul, hvv]
    rw [mul_div_assoc, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)), mul_one]
    unfold twoLevel
    rw [ite_eq_right (ne_bot_of_finrank_eq_one (finrank_span_singleton hv)),
      ite_eq_right (ne_top_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := 2)) (finrank_span_singleton hv))]
    split_ifs <;> norm_num

/-- **Gleason's theorem fails for a qubit.** There is a probability measure on the subspace
lattice of `ℂ²` (with `μ ⊥ = 0` by `IsSubspaceMeasure.map_bot`) that is not of Born form: weight
`1` on `⟨e₀⟩`, `0` on `⟨e₁⟩` and `1/2` on every other line. The lines of `e₀`, `e₁`, `e₀ + e₁`
and `e₀ + 2e₁` already rule out every matrix `ρ`.

Gleason's theorem (A. M. Gleason, "Measures on the closed subspaces of a Hilbert space",
J. Math. Mech. 6 (1957) 885–893) is the counterpart in dimension at least three: there every
such measure is `K ↦ tr (ρ P_K)` for a density matrix `ρ`. It is not formalized here. -/
theorem exists_isSubspaceMeasure_not_isBornOnLines :
    ∃ μ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) → ℝ, IsSubspaceMeasure μ ∧ ¬ IsBornOnLines μ := by
  have e₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 := by simp
  refine ⟨twoLevel (ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1,
    twoLevel_isSubspaceMeasure (E := EuclideanSpace ℂ (Fin 2)) (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 2))
      (finrank_span_singleton e₀) zero_le_one le_rfl, fun h => ?_⟩
  have := twoLevel_isBornOnLines_iff.1 h
  norm_num at this

/-- **The Kochen–Specker obstruction is absent for a qubit.** There is a `{0, 1}`-valued measure
on the subspace lattice of `ℂ²`. The Kochen–Specker theorem rules such measures out in dimension
at least three; it is not formalized here. -/
theorem exists_isSubspaceMeasure_two_valued :
    ∃ μ : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) → ℝ,
      IsSubspaceMeasure μ ∧ ∀ K, μ K = 0 ∨ μ K = 1 :=
  ⟨twoValued, twoValued_isSubspaceMeasure (E := EuclideanSpace ℂ (Fin 2))
    (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 2)), twoValued_eq_zero_or_one⟩

/-- **Negative control**: the Born measure of a basis vector is not two-valued; it gives the
rotated line `⟨e₀ + e₁⟩` the weight `1/2`. -/
theorem bornMeasure_single_not_two_valued :
    bornMeasure ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (ℂ ∙ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) = 1 / 2 := by
  rw [bornMeasure, norm_sq_starProjection_span, inner_add_left, EuclideanSpace.norm_sq_eq]
  simp [EuclideanSpace.inner_single_left, Fin.sum_univ_two]
  norm_num

end QubitGleason


end Mettapedia.ProbabilityTheory.QuantumProbability.BornRule
