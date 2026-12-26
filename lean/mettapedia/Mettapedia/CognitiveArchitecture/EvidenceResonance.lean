module

public import Mettapedia.Cybernetics.DistinctionCalculus.EvidenceContexts
public import Mettapedia.Cybernetics.DistinctionCalculus.Weighted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Evidence, conflict and complex coordinates

An appraisal is a bounded pair of support and opposition for a particular
proposal, from a particular perspective. The complex coordinate is the one
in B. Goertzel, *Modeling Non-Dual Experience with Paraconsistent Logic and
Nonlinear Resonance*, equations (8) and (12). The two axes are anchored.
The coordinate change preserves information about one appraisal. Even a
perfectly coherent aggregate can conceal whose interests are at stake.

We use the existing distinction calculus, including its non-explosive
evidence semantics. No action preference or physical dynamics is implied.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.Appraisal
open Mettapedia.Cybernetics.DistinctionCalculus
open ComplexConjugate

noncomputable section

abbrev View := PBit ℝ

def encode (v : View) : ℂ := ⟨v.bias, v.support + v.opposition - 1⟩

/-- Recover both original channels. The imaginary component alone does
not measure simultaneous support and opposition. -/
theorem recover (v : View) :
    (1 + (encode v).im + (encode v).re) / 2 = v.support ∧
    (1 + (encode v).im - (encode v).re) / 2 = v.opposition := by
  simp only [encode, PBit.bias]
  constructor <;> ring

/-- The change of coordinates is a similarity of the existing evidence space. -/
theorem distance (v w : View) :
    Complex.normSq (encode v - encode w) = 4 * v.distSq w := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, encode,
    PBit.bias, PBit.distSq]
  ring

/-- All four corners have maximal squared length. -/
theorem maximal_iff (v : View) :
    Complex.normSq (encode v) ≤ 1 ∧ (Complex.normSq (encode v) = 1 ↔
      (v.support = 0 ∨ v.support = 1) ∧ (v.opposition = 0 ∨ v.opposition = 1)) := by
  have p := mul_nonneg v.support_nonneg (sub_nonneg.mpr v.support_le_one)
  have n := mul_nonneg v.opposition_nonneg (sub_nonneg.mpr v.opposition_le_one)
  simp only [Complex.normSq_apply, encode, PBit.bias]
  refine ⟨by linarith, ?_⟩
  have corner (x : ℝ) : x * (1 - x) = 0 ↔ x = 0 ∨ x = 1 := by
    rw [mul_eq_zero, sub_eq_zero, eq_comm (a := 1)]
  rw [← corner, ← corner]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h, k⟩
    linarith

/-- Four corrections to the imaginary components in sections 5.5 and 5.6. -/
theorem worked_values :
    let v : View := ⟨0.15, 0.80, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let w : View := ⟨0.25, 0.65, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let x : View := ⟨0.30, 0.65, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let y : View := ⟨0.35, 0.55, by norm_num, by norm_num, by norm_num, by norm_num⟩
    (encode v).im = -0.05 ∧ (encode w).im = -0.10 ∧
    (encode x).im = -0.05 ∧ (encode y).im = -0.10 := by
  norm_num [encode]

/-- Equation (1) with probabilistic OR. This is independent of the gain
product in the distinction calculus. -/
def sequential (v w : View) : View :=
  ⟨v.support * w.support, 1 - (1 - v.opposition) * (1 - w.opposition),
    mul_nonneg v.support_nonneg w.support_nonneg,
    (mul_le_of_le_one_left w.support_nonneg v.support_le_one).trans w.support_le_one,
    sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr w.opposition_le_one)
      (sub_le_self _ v.opposition_nonneg)).trans (sub_le_self _ w.opposition_nonneg)),
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr v.opposition_le_one)
      (sub_nonneg.mpr w.opposition_le_one))⟩

/-- A map preserving arbitrary joins must preserve the empty join. Under
the componentwise evidence order this is possible for left composition
by a view exactly when the view has zero opposition. -/
theorem preserves_bottom_iff (v : View) :
    sequential v .neither = .neither ↔ v.opposition = 0 := by
  simp [sequential, PBit.neither]

/-- The concrete sequential operation is not complex multiplication under
the displayed encoding. This says nothing about alternative encodings. -/
theorem composition_obstruction :
    sequential .both .both = .both ∧
    encode (sequential .both .both) ≠ encode .both * encode .both := by
  have h : sequential .both .both = .both := by simp [sequential, PBit.both]
  refine ⟨h, ?_⟩
  rw [h]
  intro eq
  have := congrArg Complex.re eq
  norm_num [Complex.mul_re, encode, PBit.bias, PBit.both] at this

variable {ι : Type} [Fintype ι]

def mean (w : Distribution ι ℝ) (f : ι → ℝ) : ℝ := ∑ i, w.weight i * f i

def center (w : Distribution ι ℝ) (z : ι → ℂ) : ℂ :=
  ∑ i, (w.weight i : ℂ) * z i

def resonance (w : Distribution ι ℝ) (z : ι → ℂ) : ℝ :=
  Complex.normSq (center w z) - ∑ i, Complex.normSq ((w.weight i : ℂ) * z i)

/-- Equation (12) cannot separate approval, rejection, ignorance and
contradiction, even with access to all relative phases. -/
theorem rotation (w : Distribution ι ℝ) (z : ι → ℂ) (u : ℂ) (hu : Complex.normSq u = 1) :
    resonance w (fun i => u * z i) = resonance w z := by
  have h : center w (fun i => u * z i) = u * center w z := by
    unfold center
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold resonance
  rw [h, Complex.normSq_mul, hu, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, Complex.normSq_mul, hu, one_mul]

/-- Simultaneous evidence within each perspective. -/
def withinConflict (w : Distribution ι ℝ) (v : ι → View) : ℝ :=
  mean w fun i => (v i).conflict

/-- Only the opposing residuals after matching each perspective's own
evidence can be attributed to disagreement across perspectives. -/
def betweenConflict (w : Distribution ι ℝ) (v : ι → View) : ℝ :=
  min (mean w fun i => max (v i).bias 0)
      (mean w fun i => max (-(v i).bias) 0)

def pooledConflict (w : Distribution ι ℝ) (v : ι → View) : ℝ :=
  min (mean w fun i => (v i).support) (mean w fun i => (v i).opposition)

/-- Exactly how much conflict is attributed to the wrong level by
averaging the channels before taking their minimum. -/
theorem conflict_decomposition (w : Distribution ι ℝ) (v : ι → View) :
    pooledConflict w v = withinConflict w v + betweenConflict w v := by
  unfold pooledConflict withinConflict betweenConflict
  have shift (x y z : ℝ) : x + min y z = min (x+y) (x+z) := by
    rcases le_total y z with h|h
    · rw [min_eq_left h, min_eq_left (by linarith : x+y ≤ x+z)]
    · rw [min_eq_right h, min_eq_right (by linarith : x+z ≤ x+y)]
  rw [shift]
  unfold mean
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add]
    dsimp only
    unfold PBit.conflict PBit.bias
    rcases le_total (v i).support (v i).opposition with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add]
    dsimp only
    unfold PBit.conflict PBit.bias
    rw [neg_sub]
    rcases le_total (v i).support (v i).opposition with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]

private theorem residual_pos (w : Distribution ι ℝ) (f : ι → ℝ) :
    0 < mean w (fun i => max (f i) 0) ↔ ∃ i, 0 < w.weight i ∧ 0 < f i := by
  have nn (i : ι) : 0 ≤ w.weight i * max (f i) 0 :=
    mul_nonneg (w.nonnegative _) (le_max_right _ _)
  constructor
  · intro h
    by_contra! no
    apply h.ne'
    apply Finset.sum_eq_zero
    intro i _
    rcases (w.nonnegative i).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · simp [max_eq_right (no i hp)]
  · rintro ⟨i, hw, hf⟩
    exact (mul_pos hw (lt_max_of_lt_left hf)).trans_le
      (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i))

/-- This quantity is positive exactly when two perspectives carrying
positive weight have strictly opposing net judgments. -/
theorem between_pos_iff (w : Distribution ι ℝ) (v : ι → View) :
    0 < betweenConflict w v ↔
      (∃ i, 0 < w.weight i ∧ 0 < (v i).bias) ∧
      (∃ j, 0 < w.weight j ∧ (v j).bias < 0) := by
  unfold betweenConflict
  rw [lt_min_iff, residual_pos w (fun i => (v i).bias),
    residual_pos w (fun i => -(v i).bias)]
  simp

/-- Splitting a source into labels, preserving its total weight, preserves
both components. No new evidence was supplied. -/
theorem split_invariant {κ : Type} [Fintype κ] [DecidableEq ι]
    (w : Distribution ι ℝ) (w' : Distribution κ ℝ) (source : κ → ι)
    (mass : ∀ i, ∑ j : κ with source j = i, w'.weight j = w.weight i) (v : ι → View) :
    withinConflict w' (v ∘ source) = withinConflict w v ∧
    betweenConflict w' (v ∘ source) = betweenConflict w v := by
  have avg (f : ι → ℝ) : mean w' (f ∘ source) = mean w f := by
    unfold mean
    rw [← Finset.sum_fiberwise Finset.univ source]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mass i, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j h
    rw [Function.comp_apply, (Finset.mem_filter.mp h).2]
  exact ⟨avg (fun i => (v i).conflict), congrArg₂ min
    (avg (fun i => max (v i).bias 0)) (avg (fun i => max (-(v i).bias) 0))⟩

def half : Distribution Bool ℝ where
  weight _ := 1/2
  nonnegative _ := by norm_num
  normalized := by simp

/-- Equal complex means and Eq. (12) can mask opposed diagnoses. The
first pair disagrees. In the second one view carries conflicting evidence
and the other has no evidence. -/
theorem aggregation_collision :
    ∃ a b : Bool → View,
      center half (encode ∘ a) = center half (encode ∘ b) ∧
      resonance half (encode ∘ a) = resonance half (encode ∘ b) ∧
      pooledConflict half a = pooledConflict half b ∧
      (withinConflict half a, betweenConflict half a) = (0, 1/2) ∧
      (withinConflict half b, betweenConflict half b) = (1/2, 0) := by
  refine ⟨fun i => if i then .supported else .opposed,
    fun i => if i then .both else .neither, ?_⟩
  norm_num [center, half, encode, PBit.bias, PBit.supported, PBit.opposed,
    PBit.both, PBit.neither, resonance, withinConflict, betweenConflict,
    pooledConflict, mean, PBit.conflict, Complex.normSq_apply, Complex.ext_iff,
    Complex.mul_re, Complex.mul_im]

/-- Even the sign of the interference cannot diagnose agreement on an
action. Small opposing biases share a large negative imaginary coordinate. -/
theorem positive_despite_opposition :
    ∃ v : Bool → View, 0 < resonance half (encode ∘ v) ∧
      0 < betweenConflict half v ∧ withinConflict half v = 0 := by
  let x : View := ⟨0.1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨fun i => if i then x else x.neg, ?_⟩
  norm_num [x, center, half, encode, PBit.bias, PBit.neg, resonance,
    withinConflict, betweenConflict, mean, PBit.conflict, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, min_def, max_def]

/-! ## When distinct contexts have a common realization

A channel describes a shared, measured feature. For a finite family, use
Gram entries formed from actual features. The computation agrees with the
squared length after superposition and cannot have negative energy. This
is a geometric identity. It makes no prediction about physical coupling
between people, nor does the energy measure welfare.
-/

variable {κ : Type} [Fintype κ]

def gram (feature : ι → κ → ℂ) (i j : ι) : ℂ :=
  ∑ k, conj (feature i k) * feature j k

def form (K : ι → ι → ℂ) (a : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (a i) * a j * K i j

theorem form_gram (feature : ι → κ → ℂ) (a : ι → ℂ) :
    form (gram feature) a =
      ((∑ k, Complex.normSq (∑ i, a i * feature i k) : ℝ) : ℂ) := by
  unfold form gram
  simp only [Finset.mul_sum]
  rw [Complex.ofReal_sum]
  simp only [Complex.normSq_eq_conj_mul_self, map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun k i => ∑ j,
    conj (a i) * conj (feature i k) * (a j * feature j k))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A phase convention can change if the coefficient changes inversely.
The physical or semantic axes of the p-bit encoding are fixed separately. -/
theorem rephase (feature : ι → κ → ℂ) (a u : ι → ℂ)
    (unit : ∀ i, Complex.normSq (u i) = 1) :
    form (gram fun i k => u i * feature i k) (fun i => conj (u i) * a i) =
      form (gram feature) a := by
  rw [form_gram, form_gram]
  have cancel (i : ι) (k : κ) :
      conj (u i) * a i * (u i * feature i k) = a i * feature i k := by
    have hu : conj (u i) * u i = 1 := by rw [← Complex.normSq_eq_conj_mul_self, unit]; simp
    rw [mul_mul_mul_comm, hu, one_mul]
  simp_rw [cancel]

/-- Three separate unit features cannot be pairwise exactly opposite.
Each proposed pair on its own is realizable. -/
theorem inconsistent_overlaps :
    ¬ ∃ g : Fin 3 → κ → ℂ, ∀ i j, gram g i j = if i = j then 1 else -1 := by
  rintro ⟨g, hg⟩
  have pos : 0 ≤ (form (gram g) (fun _ => 1)).re := by
    rw [form_gram, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  norm_num [form, hg, Fin.sum_univ_succ] at pos

/-- Equation (12) grows when the same weighted contribution is relabelled
as two half-contributions. The total and all other contributions stay fixed. -/
theorem split_bonus (total z : ℂ) (others : ℝ) :
    (Complex.normSq total - (others + 2 * Complex.normSq (z / 2))) -
    (Complex.normSq total - (others + Complex.normSq z)) =
    Complex.normSq z / 2 := by
  rw [map_div₀]
  norm_num [Complex.normSq_apply]
  ring

end
end Mettapedia.CognitiveArchitecture.Appraisal
