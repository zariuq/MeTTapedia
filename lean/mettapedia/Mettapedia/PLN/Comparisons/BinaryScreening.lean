module

public import Mettapedia.ProbabilityTheory.BayesianInference.BinaryCharts
public import Mettapedia.PLN.Core.CompletePLN

/-!
# Screening and the missing triple

Every finite binary PLN model projects to the interval of compatible
three-event extensions. At most one extension screens off the two ends
given the middle event on both positive-mass branches. Equality of the
two answers need not imply this stronger statement.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.PLN.Comparisons.BinaryScreening

open Mettapedia.InformationTheory Mettapedia.InformationTheory.FiniteRV
open Mettapedia.ProbabilityTheory.BayesianInference.BinaryCharts
open Mettapedia.PLN.Core.CompletePLN Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDerivation

variable {n : ℕ} (J : JointDistribution n) (a b c : Fin n)

def prior : Prob (Fin (2 ^ n)) :=
  ⟨J.prob, J.prob_nonneg, J.prob_sum_one⟩

def project (i : Fin (2 ^ n)) : World :=
  (worldToAssignment n i a, worldToAssignment n i b, worldToAssignment n i c)

def chart : Chart :=
  ⟨marginalProb J a, marginalProb J b, marginalProb J c,
    jointProb2 J a b, jointProb2 J a c, jointProb2 J b c⟩

def joint := Prob.coarsen (prior J) (project a b c)

private theorem test (f : World → Prop) [DecidablePred f] :
    ∑ w, (if f w then (joint J a b c).1 w else 0) =
      ∑ i, if f (project a b c i) then J.prob i else 0 := by
  have swap (r : ℝ) (P : Prop) [Decidable P] :
      (if P then r else 0) = r * (if P then 1 else 0) := by split <;> simp
  have h := Prob.coarsen_expectation (prior J) (project a b c) (fun w => if f w then 1 else 0)
  simp only [← swap] at h
  exact h

theorem projected :
    observe (joint J a b c) = chart J a b c ∧
      (joint J a b c).1 (true,true,true) = jointProb3 J a b c := by
  constructor
  · ext
    · simpa [Fintype.sum_prod_type, observe, chart, marginalProb, jointProb2, jointProb3,
        project] using! test J a b c (fun w => w.1)
    · simpa [Fintype.sum_prod_type, observe, chart, marginalProb, jointProb2, jointProb3,
        project] using! test J a b c (fun w => w.2.1)
    · simpa [Fintype.sum_prod_type, observe, chart, marginalProb, jointProb2, jointProb3,
        project] using! test J a b c (fun w => w.2.2)
    · simpa [Fintype.sum_prod_type, observe, chart, marginalProb, jointProb2, jointProb3,
        project] using! test J a b c (fun w => w.1 ∧ w.2.1)
    · simpa [Fintype.sum_prod_type, observe, chart, marginalProb, jointProb2, jointProb3,
        project] using! test J a b c (fun w => w.1 ∧ w.2.2)
    · simpa [Fintype.sum_prod_type, observe, chart, marginalProb, jointProb2, jointProb3,
        project] using! test J a b c (fun w => w.2.1 ∧ w.2.2)
  · simpa [Fintype.sum_prod_type, observe, chart, marginalProb, jointProb2, jointProb3,
      project] using! test J a b c (fun w => w.1 ∧ w.2.1 ∧ w.2.2)

theorem full_range :
    lower (chart J a b c) ≤ jointProb3 J a b c ∧
      jointProb3 J a b c ≤ upper (chart J a b c) := by
  have h := admissible (joint J a b c)
  rw [(projected J a b c).1, (projected J a b c).2] at h
  exact h

def yes (q : Chart) : ℝ := q.ab * (q.bc / q.b)

def no (q : Chart) : ℝ := (q.a - q.ab) * ((q.c - q.bc) / (1 - q.b))

def screens (q : Chart) (t : ℝ) : Prop := t = yes q ∧ q.ac - t = no q

def estimate (q : Chart) : ℝ := (yes q + no q) / q.a

/-- Which joint laws in this fibre can justify screening? The point
answer alone does not constrain the free coordinate. -/
theorem screen_iff (q : Chart) (t : ℝ) (possible : q.a ≠ 0) :
    screens q t ↔ estimate q = q.ac / q.a ∧ t = yes q := by
  unfold screens estimate
  rw [div_left_inj₀ possible]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem same_query_different_grounds :
    let q : Chart := ⟨1/2,1/2,1/2,1/4,1/4,1/4⟩
    estimate q = q.ac / q.a ∧ screens q (1/8) ∧ ¬screens q 0 ∧
      (0 : ℝ) ∈ Set.Icc (lower q) (upper q) ∧
      (1/8 : ℝ) ∈ Set.Icc (lower q) (upper q) := by
  norm_num [screens, estimate, yes, no, lower, upper, cap, min_def, max_def]

/-- On a coherent projection this is the existing PLN rule. -/
theorem estimate_pln (possible : marginalProb J a ≠ 0) :
    estimate (chart J a b c) =
      plnDeductionStrength (condProb J b a) (condProb J c b)
        (marginalProb J b) (marginalProb J c) := by
  rw [← screeningDeduction_eq_plnDeductionStrength, screeningDeduction,
    condProbNeg_from_readouts, marginal_mul_condProb]
  have bc : condProb J c b = jointProb2 J b c / marginalProb J b := by
    unfold condProb
    rw [jointProb2_comm J c b]
    dsimp only
    split <;> simp_all
  have ab : condProb J b a = jointProb2 J a b / marginalProb J a := by
    simp [condProb, possible, jointProb2_comm J b a]
  rw [bc, ab]
  simp only [estimate, chart, yes, no]
  field_simp

theorem sufficient (possible : marginalProb J a ≠ 0)
    (h : screens (chart J a b c) (jointProb3 J a b c)) :
    plnDeductionStrength (condProb J b a) (condProb J c b)
      (marginalProb J b) (marginalProb J c) = completeDeduction J a b c := by
  rw [← estimate_pln J a b c possible,
    ((screen_iff _ _ possible).mp h).1, complete_deduction_exact]
  simp [condProb, chart, possible, jointProb2_comm J c a]

end Mettapedia.PLN.Comparisons.BinaryScreening
