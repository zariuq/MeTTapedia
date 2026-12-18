module

public import Mettapedia.Algorithms.FiniteBayesReduction

/-!
# What an accepted posterior can forget

This is the likelihood proportionality test at the support of a fixed
prior. A second prior may delete hypotheses without breaking the test.
In that case it preserves even the refusal at zero evidence. Expanding
the support may expose information which the posterior could not retain.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Algorithms.FiniteBayes

variable {S : Type*} (prior first second : S → ℚ)

def ProportionalOn :=
  ∃ k : ℚ, 0 < k ∧ ∀ s, prior s ≠ 0 → first s = k * second s

variable [Fintype S]

theorem update_of_proportional
    (nonneg : ∀ s, 0 ≤ first s) (nonneg' : ∀ s, 0 ≤ second s)
    (proportion : ProportionalOn prior first second) :
    update prior first = update prior second := by
  obtain ⟨k,pos,scale⟩ := proportion
  have weighed (s : S) : prior s * first s = k * (prior s * second s) := by
    by_cases h : prior s = 0
    · simp [h]
    · rw [scale s h, mul_left_comm]
  have mass : normalizer prior first = k * normalizer prior second := by
    simp only [normalizer, Finset.mul_sum,weighed]
  simp only [update, mass, nonneg, nonneg', mul_pos_iff_of_pos_left pos]
  split
  · congr 1
    funext s
    rw [weighed,mul_div_mul_left _ _ pos.ne']
  · rfl

theorem accepted_iff_proportional (out₁ out₂ : S → ℚ)
    (one : update prior first = some out₁) (two : update prior second = some out₂) :
    out₁ = out₂ ↔ ProportionalOn prior first second := by
  obtain ⟨_,nn,pos,formula⟩ := update_accepted _ _ _ one
  obtain ⟨_,nn',pos',formula'⟩ := update_accepted _ _ _ two
  constructor
  · intro eq
    refine ⟨normalizer prior first / normalizer prior second, div_pos pos pos',?_⟩
    intro s h
    have e := congrFun (formula.symm.trans (eq.trans formula')) s
    have cross := (div_eq_div_iff pos.ne' pos'.ne').mp e
    rw [mul_assoc, mul_assoc] at cross
    have rel := mul_left_cancel₀ h cross
    rw [div_mul_eq_mul_div,eq_div_iff pos'.ne',mul_comm (normalizer prior first)]
    exact rel
  · intro same
    exact Option.some.inj (one.symm.trans ((update_of_proportional prior first second nn nn'
      same).trans two))

/-- This conclusion also covers cases where both fresh predictions
refuse for lack of evidence. It compares new answers to each other;
it does not assert that a prior edit leaves either answer unchanged. -/
theorem smaller_prior {out : S → ℚ}
    (one : update prior first = some out) (two : update prior second = some out)
    (revised : S → ℚ) (sub : ∀ s, revised s ≠ 0 → prior s ≠ 0) :
    update revised first = update revised second := by
  obtain ⟨k,pos,h⟩ := (accepted_iff_proportional prior first second _ _ one two).mp rfl
  exact update_of_proportional _ _ _ (update_accepted _ _ _ one).2.1
    (update_accepted _ _ _ two).2.1 ⟨k,pos,fun s m => h s (sub s m)⟩

open Mettapedia.Cybernetics.ApproximateAdequacy

theorem neutral (ok : IsDistribution prior) :
    update prior (fun _ => 1) = some prior := by
  have check := (checkDistribution_iff _).mpr ok
  have mass : normalizer prior (fun _ => 1) = 1 := by simpa [normalizer] using ok.sum_eq_one
  simp [update,mass,check]

/-- Every pair of likelihoods safely identified at one prior remains
interchangeable after revision iff the new prior introduces no new
support. A single previously impossible state is a separating test. -/
theorem reuse_iff (ok : IsDistribution prior) (revised : S → ℚ) (ok' : IsDistribution revised) :
    (∀ a b out, update prior a = some out → update prior b = some out →
      update revised a = update revised b) ↔
      ∀ s, revised s ≠ 0 → prior s ≠ 0 := by
  classical
  constructor
  · intro reuse s added missing
    let mask : S → ℚ := fun t => if s = t then 0 else 1
    have old : update prior mask = some prior := by
      rw [← neutral prior ok]
      have nonneg : ∀ t, 0 ≤ mask t := by intro t; unfold mask; split <;> simp
      apply update_of_proportional _ _ _ nonneg (fun _ => zero_le_one)
      refine ⟨1,zero_lt_one,?_⟩
      intro t ht
      have ne : s ≠ t := by rintro rfl; contradiction
      simp [mask,ne]
    have new := (reuse mask _ _ old (neutral prior ok)).trans (neutral revised ok')
    have eq := congrFun (update_accepted _ _ _ new).2.2.2 s
    exact added (by simpa [mask] using eq)
  · intro sub a b _ one two
    exact smaller_prior prior a b one two revised sub

namespace Controls

open FiniteBayesReduction

theorem expansion :
    let a := fun _ : Fin 2 => (1 : ℚ)
    let b := twoMass 0 1
    let old := twoMass 0 1
    let fresh := twoMass (1/2) (1/2)
    update old a = some old ∧ update old b = some old ∧
    update fresh a = some fresh ∧ update fresh b = some old ∧ fresh ≠ old := by
  intro a b old fresh
  have valid := twoMass_distribution 0 1 (by norm_num) (by norm_num) (by norm_num)
  have fair := twoMass_distribution (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨neutral old valid,?_,neutral fresh fair,?_,?_⟩
  · exact update_twoMass _ _ 0 1 valid (by norm_num) (by norm_num) (by norm_num)
      0 1 (by norm_num) (by norm_num)
  · exact update_twoMass _ _ 0 1 fair (by norm_num) (by norm_num) (by norm_num)
      0 1 (by norm_num) (by norm_num)
  · intro eq
    have bad : (1/2 : ℚ) = 0 := congrFun eq 0
    norm_num at bad

end Controls
end Mettapedia.Algorithms.FiniteBayes
