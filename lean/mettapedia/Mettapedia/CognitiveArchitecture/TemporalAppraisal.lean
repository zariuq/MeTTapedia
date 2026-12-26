module

public import Mettapedia.CognitiveArchitecture.EvidenceResonance

/-!
# Temporal interference and the information in dispersion

A complex coordinate for simultaneous support and opposition leaves both
numbers recoverable. The additional mechanism here is a **transition** on a
memory state. Order effects can then distinguish histories that agree on all
static symmetric statistics. The identical recurrence is implemented on two
real channels, so the effect does not establish a need for complex scalars.

We also distinguish dispersion across reports from missing reports. Weights
are probabilities over sources, with no assumption that a source is reliable.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Mettapedia.CognitiveArchitecture.TemporalAppraisal

open Mettapedia.Cybernetics.DistinctionCalculus
open Mettapedia.CognitiveArchitecture.Appraisal

/-- Incorporate each new observation after transforming the previous state. -/
def memory (r : ℂ) (z : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => r * memory r z n + z n

def channels (a b : ℝ) (x y : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | n + 1 =>
    let s := channels a b x y n
    (a * s.1 - b * s.2 + x n, b * s.1 + a * s.2 + y n)

/-- Exact realization at every time, including noncontracting gains. -/
theorem real_realization (r : ℂ) (z : ℕ → ℂ) (n : ℕ) :
    channels r.re r.im (fun t => (z t).re) (fun t => (z t).im) n =
      ((memory r z n).re, (memory r z n).im) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [channels, memory, ih, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, add_comm]

/-- Difference in squared response when the same observations arrive in
opposite order. The first term is ordinary recency. The second depends
on signed area, hence on mixing the two channels. -/
theorem order_gap (r x y : ℂ) :
    Complex.normSq (r*x+y) - Complex.normSq (r*y+x) =
    (Complex.normSq r - 1) * (Complex.normSq x - Complex.normSq y) +
      4*r.im*(x.re*y.im-x.im*y.re) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.add_im, Complex.mul_im]
  ring

/-- Equal input power eliminates recency as an explanation. The two
witnesses are unambiguous support and simultaneous full evidence on
both sides. -/
theorem detects_order_iff (r : ℂ) :
    (∃ x y : View, Complex.normSq (encode x) = Complex.normSq (encode y) ∧
      Complex.normSq (r * encode x + encode y) ≠
        Complex.normSq (r * encode y + encode x)) ↔ r.im ≠ 0 := by
  constructor
  · rintro ⟨x, y, eq, ne⟩ zero
    apply ne
    apply sub_eq_zero.mp
    rw [order_gap, eq, zero]
    ring
  · intro nonzero
    have same : Complex.normSq (encode .supported) = Complex.normSq (encode .both) := by
      norm_num [Complex.normSq_apply, encode, PBit.supported, PBit.both, PBit.bias]
    refine ⟨.supported, .both, same, ?_⟩
    intro eq
    have h := order_gap r (encode .supported) (encode .both)
    rw [eq, same] at h
    norm_num [encode, PBit.supported, PBit.both, PBit.bias] at h
    exact nonzero (by linarith)

/-- A finite impulse response expansion for the memory state. -/
theorem convolution (r : ℂ) (z : ℕ → ℂ) (n : ℕ) :
    memory r z n = ∑ t ∈ Finset.range n, r^(n-1-t) * z t := by
  induction n with
  | zero => simp [memory]
  | succ n ih =>
    rw [memory, ih, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show n+1-1-i = (n-1-i)+1 by omega, pow_succ', mul_assoc]
    · simp

variable {ι : Type} [Fintype ι]

def variance (w : Distribution ι ℝ) (f : ι → ℝ) :=
  mean w fun i => (f i - mean w f)^2

def spread (w : Distribution ι ℝ) (v : ι → View) :=
  mean w (fun i => Complex.normSq (encode (v i))) -
    Complex.normSq (center w (encode ∘ v))

def volume (v : View) := v.support + v.opposition

theorem variance_eq (w : Distribution ι ℝ) (f : ι → ℝ) :
    variance w f = mean w (fun i => (f i)^2) - (mean w f)^2 := by
  have point (i : ι) : w.weight i * (f i - mean w f)^2 =
      w.weight i * (f i)^2 - (w.weight i * f i) * (2 * mean w f) +
      w.weight i * (mean w f)^2 := by ring
  unfold variance
  change (∑ i, w.weight i * (f i - mean w f)^2) = _
  simp_rw [point]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    w.normalized]
  unfold mean
  ring

theorem variance_zero_iff (w : Distribution ι ℝ) (f : ι → ℝ) :
    variance w f = 0 ↔ ∀ i, 0 < w.weight i → f i = mean w f := by
  unfold variance
  change (∑ i, w.weight i * (f i - mean w f)^2) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (w.nonnegative i) (sq_nonneg _)]
  constructor
  · intro h i hi
    have z := (mul_eq_zero.mp (h i (Finset.mem_univ _))).resolve_left hi.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · intro h i _
    rcases (w.nonnegative i).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [h i hp, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]

/-- The two axes of dispersion have different interpretations. The second
measures heterogeneity in evidence volume, not absence of a particular voice. -/
theorem spread_axes (w : Distribution ι ℝ) (v : ι → View) :
    spread w v = variance w (fun i => (v i).bias) + variance w (volume ∘ v) := by
  have re : (center w (encode ∘ v)).re = mean w (fun i => (v i).bias) := by
    change Complex.reCLM (∑ i, (w.weight i : ℂ) * encode (v i)) = _
    rw [map_sum]
    simp [mean, Complex.mul_re, encode]
  have im : (center w (encode ∘ v)).im = mean w (volume ∘ v) - 1 := by
    change Complex.imCLM (∑ i, (w.weight i : ℂ) * encode (v i)) = _
    rw [map_sum]
    simp [mean, Complex.mul_im, encode, volume, mul_sub,
      Finset.sum_sub_distrib, w.normalized]
  have point (i : ι) :
      w.weight i * Complex.normSq (encode (v i)) =
      w.weight i * (v i).bias^2 + w.weight i * (volume (v i))^2 -
      w.weight i * volume (v i) * 2 + w.weight i := by
    simp only [Complex.normSq_apply, encode, volume]
    ring
  unfold spread
  rw [Complex.normSq_apply, re, im, variance_eq, variance_eq]
  unfold mean
  simp only [point, Function.comp_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, w.normalized]
  ring

/-- A distribution-preserving regrouping of duplicate reports leaves
both the dispersion of bias and the dispersion of evidence volume unchanged. -/
theorem spread_split {κ : Type} [Fintype κ] [DecidableEq ι]
    (w : Distribution ι ℝ) (w' : Distribution κ ℝ) (source : κ → ι)
    (mass : ∀ i, ∑ j : κ with source j = i, w'.weight j = w.weight i) (v : ι → View) :
    spread w' (v ∘ source) = spread w v := by
  have avg (f : ι → ℝ) : mean w' (f ∘ source) = mean w f := by
    unfold mean
    rw [← Finset.sum_fiberwise Finset.univ source]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mass i, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j h
    rw [Function.comp_apply, (Finset.mem_filter.mp h).2]
  have var (f : ι → ℝ) : variance w' (f ∘ source) = variance w f := by
    rw [variance_eq, variance_eq, avg]
    exact congrArg (fun x => x - (mean w f)^2) (avg (fun i => (f i)^2))
  rw [spread_axes, spread_axes]
  exact congrArg₂ (· + ·) (var fun i => (v i).bias) (var (volume ∘ v))

/-- The two ways of distributing the same support (one certain voice
and one absent, versus two mild endorsements) have different dispersion. -/
theorem dispersion_separates :
    ∃ a b : Bool → View,
      center half (encode ∘ a) = center half (encode ∘ b) ∧
      withinConflict half a = withinConflict half b ∧
      betweenConflict half a = betweenConflict half b ∧
      variance half (volume ∘ a) = 1/4 ∧ variance half (volume ∘ b) = 0 := by
  refine ⟨fun i => if i then .supported else .neither,
    fun _ => ⟨1/2, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  norm_num [center, half, encode, PBit.bias, PBit.supported, PBit.neither, volume,
    variance, withinConflict, betweenConflict, mean, PBit.conflict, Complex.ext_iff,
    Complex.mul_re, Complex.mul_im, min_def, max_def]

def missing (v : ι → View) : Prop := ∃ i, volume (v i) = 0

def thirds : Distribution (Fin 3) ℝ where
  weight _ := 1/3
  nonnegative _ := by norm_num
  normalized := by norm_num [Fin.sum_univ_succ]

/-- An aggregate observer can know the mean, both conflicts, both
variances, and even equation (12), and still not know whether anyone's
report is empty. The support triples are (0,3/4,3/4) and (1,1/4,1/4).
Opposition is zero throughout. -/
theorem missing_not_identified :
    ∃ a b : Fin 3 → View, missing a ∧ ¬missing b ∧
      center thirds (encode ∘ a) = center thirds (encode ∘ b) ∧
      withinConflict thirds a = withinConflict thirds b ∧
      betweenConflict thirds a = betweenConflict thirds b ∧
      variance thirds (fun i => (a i).bias) = variance thirds (fun i => (b i).bias) ∧
      variance thirds (volume ∘ a) = variance thirds (volume ∘ b) ∧
      resonance thirds (encode ∘ a) = resonance thirds (encode ∘ b) := by
  let x : View := ⟨3/4, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let y : View := ⟨1/4, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨fun i => if i = 0 then .neither else x, fun i => if i = 0 then .supported else y,
    ⟨0, by simp [volume, PBit.neither]⟩, ?_, ?_⟩
  · rintro ⟨i, h⟩
    by_cases hi : i = 0 <;> norm_num [volume, hi, PBit.supported, y] at h
  · norm_num [x, y, center, thirds, encode, PBit.bias, PBit.supported, PBit.neither,
      variance, withinConflict, betweenConflict, mean, PBit.conflict, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im, min_def, max_def, volume, Fin.sum_univ_succ,
      resonance, Complex.normSq_apply]

end Mettapedia.CognitiveArchitecture.TemporalAppraisal
end
