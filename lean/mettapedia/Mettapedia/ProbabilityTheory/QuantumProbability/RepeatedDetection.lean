module

public import Mettapedia.ProbabilityTheory.QuantumProbability.FiniteInstrument
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Repeated measured first detection

One fixed instrument is applied on each tick. The surviving operator sums
the unnormalized branches of histories on which every reported outcome has
missed. Its trace retains exactly the missing probability. Tick zero is the
first application of the instrument.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.ProbabilityTheory.QuantumProbability.RepeatedDetection
open Matrix Finset Filter Mettapedia.InformationTheory
open scoped Matrix BigOperators ComplexOrder Topology
variable {n : Nat} {J O : Type} [Fintype J] [Fintype O] [DecidableEq O]
abbrev Operator (n : Nat) := Matrix (Fin n) (Fin n) ℂ

noncomputable def sandwich (V : Operator n) : Operator n →ₗ[ℝ] Operator n where
  toFun A := V * A * Vᴴ
  map_add' _ _ := by simp [mul_add,add_mul]
  map_smul' _ _ := by simp

noncomputable def branch (I : FiniteInstrument n n J O) (o : O) : Operator n →ₗ[ℝ] Operator n :=
  ∑ j ∈ univ.filter (fun j => I.visible j = o), sandwich (I.channel.operator j)

omit [Fintype O] in
theorem branch_density (I : FiniteInstrument n n J O) (o : O) (ρ : DensityMatrix n) :
    branch I o ρ.ρ = I.operation o ρ := by simp [branch,sandwich,FiniteInstrument.operation]

omit [Fintype O] in
theorem branch_positive (I : FiniteInstrument n n J O) (o : O) {A : Operator n} (positive : A.PosSemidef) :
    (branch I o A).PosSemidef := by
  simp only [branch,LinearMap.sum_apply]
  exact Matrix.posSemidef_sum _ fun j _ => positive.mul_mul_conjTranspose_same (I.channel.operator j)

noncomputable def selected (I : FiniteInstrument n n J O) (keep : O → Bool) : Operator n →ₗ[ℝ] Operator n :=
  ∑ o ∈ univ.filter (fun o => keep o = true), branch I o

theorem selected_apply (I : FiniteInstrument n n J O) (keep : O → Bool) (A : Operator n) :
    selected I keep A = ∑ o ∈ univ.filter (fun o => keep o = true),
      ∑ j ∈ univ.filter (fun j => I.visible j = o), I.channel.operator j * A * (I.channel.operator j)ᴴ := by
  simp [selected,branch,sandwich]

theorem selected_positive (I : FiniteInstrument n n J O) (keep : O → Bool) {A : Operator n} (positive : A.PosSemidef) :
    (selected I keep A).PosSemidef := by
  simp only [selected,LinearMap.sum_apply]
  exact Matrix.posSemidef_sum _ fun o _ => branch_positive I o positive

noncomputable def weight : Operator n →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ)

theorem weight_nonneg {A : Operator n} (positive : A.PosSemidef) : 0 ≤ weight A :=
  (Complex.nonneg_iff.mp positive.trace_nonneg).1

theorem split (I : FiniteInstrument n n J O) (hit : O → Bool) (A : Operator n) :
    selected I hit A + selected I (fun o => !(hit o)) A = I.channel.actMatrix A := by
  simp only [selected,LinearMap.sum_apply,Finset.sum_filter]
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ o, branch I o A := Finset.sum_congr rfl fun o _ => by cases hit o <;> simp
    _ = I.channel.actMatrix A := by
      simp only [branch,LinearMap.sum_apply,sandwich,LinearMap.coe_mk,AddHom.coe_mk]
      exact Finset.sum_fiberwise Finset.univ I.visible _

variable (I : FiniteInstrument n n J O) (hit : O → Bool)

noncomputable def surviving (t : Nat) := (selected I (fun o => !(hit o))) ^ t

theorem surviving_zero (A : Operator n) : surviving I hit 0 A = A := rfl

theorem surviving_succ (t : Nat) (A : Operator n) :
    surviving I hit (t+1) A = selected I (fun o => !(hit o)) (surviving I hit t A) := by
  rw [surviving,pow_succ']; rfl

theorem surviving_succ_first (t : Nat) (A : Operator n) :
    surviving I hit (t+1) A = surviving I hit t (selected I (fun o => !(hit o)) A) := by
  rw [surviving,pow_succ]; rfl

theorem surviving_positive {A : Operator n} (h : A.PosSemidef) (t : Nat) : (surviving I hit t A).PosSemidef := by
  induction t with
  | zero => exact h
  | succ t ih => rw [surviving_succ]; exact selected_positive _ _ ih

/-- Survival through t measurements and first detection at measurement t+1,
respectively. Both use unnormalized positive operators. -/
noncomputable def survival (ρ : DensityMatrix n) (t : Nat) : ℝ := weight (surviving I hit t ρ.ρ)
noncomputable def first (ρ : DensityMatrix n) (t : Nat) : ℝ := weight (selected I hit (surviving I hit t ρ.ρ))

theorem survival_initial (ρ : DensityMatrix n) : survival I hit ρ 0 = 1 := congrArg Complex.re ρ.trace_one

theorem survival_nonneg (ρ : DensityMatrix n) (t : Nat) : 0 ≤ survival I hit ρ t :=
  weight_nonneg (surviving_positive I hit ρ.posSemidef t)

theorem first_nonneg (ρ : DensityMatrix n) (t : Nat) : 0 ≤ first I hit ρ t :=
  weight_nonneg (selected_positive I hit (surviving_positive I hit ρ.posSemidef t))

theorem balance (ρ : DensityMatrix n) (t : Nat) : first I hit ρ t + survival I hit ρ (t+1) = survival I hit ρ t := by
  unfold first survival
  rw [surviving_succ,← map_add,split]
  exact congrArg Complex.re (I.channel.trace_actMatrix _)

theorem telescope (ρ : DensityMatrix n) (h : Nat) : (∑ t ∈ range h, first I hit ρ t) + survival I hit ρ h = 1 := by
  induction h with
  | zero => simp [survival_initial]
  | succ h ih => rw [Finset.sum_range_succ,add_assoc,balance,ih]

theorem survival_antitone (ρ : DensityMatrix n) : Antitone (survival I hit ρ) := by
  apply antitone_nat_of_succ_le
  intro t
  linarith [balance I hit ρ t,first_nonneg I hit ρ t]

noncomputable def never (ρ : DensityMatrix n) : ℝ := ⨅ t, survival I hit ρ t

theorem survival_limit (ρ : DensityMatrix n) : Tendsto (survival I hit ρ) atTop (𝓝 (never I hit ρ)) :=
  tendsto_atTop_ciInf (survival_antitone I hit ρ) ⟨0,fun _ ⟨t,x⟩ => x ▸ survival_nonneg I hit ρ t⟩

theorem first_hasSum (ρ : DensityMatrix n) : HasSum (first I hit ρ) (1 - never I hit ρ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (first_nonneg I hit ρ) _).mpr
  have values : (fun h => ∑ t ∈ range h, first I hit ρ t) = fun h => 1 - survival I hit ρ h := by
    funext h
    linarith [telescope I hit ρ h]
  rw [values]
  exact tendsto_const_nhds.sub (survival_limit I hit ρ)

theorem eventual (ρ : DensityMatrix n) : (∑' t, first I hit ρ t) = 1 - never I hit ρ :=
  (first_hasSum I hit ρ).tsum_eq

theorem never_nonneg (ρ : DensityMatrix n) : 0 ≤ never I hit ρ :=
  le_ciInf (survival_nonneg I hit ρ)

/-- A probability law of the first recorded measurement index. The extra
outcome is non-detection through every finite measurement. -/
noncomputable def timeLaw (ρ : DensityMatrix n) : PMF (Option Nat) := by
  let mass : Option Nat → ENNReal
    | none => ENNReal.ofReal (never I hit ρ)
    | some t => ENNReal.ofReal (first I hit ρ t)
  have parts : ∑' o, mass o = (∑' t, ENNReal.ofReal (first I hit ρ t)) + ENNReal.ofReal (never I hit ρ) := by
    let e : Option Nat ≃ Nat ⊕ Unit := (Equiv.optionEquivSumPUnit Nat)
    rw [← e.symm.tsum_eq mass,Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp [e,mass,tsum_fintype]
  refine ⟨mass,?_⟩
  have sum := first_hasSum I hit ρ
  apply (ENNReal.summable.hasSum_iff).mpr
  rw [parts,← ENNReal.ofReal_tsum_of_nonneg (first_nonneg I hit ρ) sum.summable,
    ← ENNReal.ofReal_add (tsum_nonneg (first_nonneg I hit ρ)) (never_nonneg I hit ρ),sum.tsum_eq,sub_add_cancel,ENNReal.ofReal_one]

@[simp] theorem timeLaw_at (ρ : DensityMatrix n) (t : Nat) : timeLaw I hit ρ (some t) = ENNReal.ofReal (first I hit ρ t) := rfl
@[simp] theorem timeLaw_never (ρ : DensityMatrix n) : timeLaw I hit ρ none = ENNReal.ofReal (never I hit ρ) := rfl

/-- One real measurement per requested tick. Every hit receives a unit mark
in the existing finite plan, so its output records whether a detection occurred. -/
def plan (count : Nat) : DetectionPlan n Unit :=
  DetectionPlan.stamp (List.replicate count (I,hit)) (fun _ => ())

open DetectionPlan (hitReport)

theorem plan_survival (ρ : DensityMatrix n) (h : Nat) :
    (DetectionPlan.seek hitReport (plan I hit h) ρ).1 false = survival I hit ρ h := by
  induction h generalizing ρ with
  | zero =>
    change (Prob.dirac false).1 false = survival I hit ρ 0
    rw [survival_initial]; simp
  | succ h ih =>
    let L := (weight (n := n)).comp (surviving I hit h)
    rw [show plan I hit (h+1) = .measure I (fun o => if hit o then some () else none) (plan I hit h) by
      simp [plan,List.replicate_succ,DetectionPlan.stamp],DetectionPlan.seek]
    rw [survival,surviving_succ_first]
    change _ = L (selected I (fun o => !(hit o)) ρ.ρ)
    simp only [selected,LinearMap.sum_apply,map_sum,Finset.sum_filter,FiniteInstrument.sample,Prob.bind_apply]
    apply Finset.sum_congr rfl
    intro o _
    by_cases pos : 0 < I.mass ρ o
    · rw [dite_eq_left pos]
      cases hit o with
      | true => simp [hitReport]
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,ih,branch_density]
        change I.mass ρ o * L (I.posterior ρ o pos).ρ = L (I.operation o ρ)
        rw [← I.posterior_scaled ρ o pos,map_smul,smul_eq_mul]
    · have zero := le_antisymm (le_of_not_gt pos) (I.mass_nonneg ρ o)
      rw [dite_eq_right pos]
      change I.mass ρ o * _ = _
      cases hit o <;> simp [zero,branch_density,I.impossible_operation ρ o zero]

theorem plan_detection (ρ : DensityMatrix n) (h : Nat) :
    (DetectionPlan.seek hitReport (plan I hit h) ρ).1 true = ∑ t ∈ range h, first I hit ρ t := by
  have total := (DetectionPlan.seek hitReport (plan I hit h) ρ).2.2
  rw [Fintype.sum_bool,plan_survival] at total
  linarith [telescope I hit ρ h]

theorem recorded_detection (ρ : DensityMatrix n) (h : Nat) :
    (DetectionPlan.record hitReport (plan I hit h) none ρ).1 true = ∑ t ∈ range h, first I hit ρ t := by
  rw [← DetectionPlan.first_detection,plan_detection]

/-- Every finite cumulative probability of the normalized detection-time
law is the actual finite experiment's recorded detection probability. -/
theorem timeLaw_prefix (ρ : DensityMatrix n) (h : Nat) :
    ∑ t ∈ range h, timeLaw I hit ρ (some t) =
      ENNReal.ofReal ((DetectionPlan.record hitReport (plan I hit h) none ρ).1 true) := by
  simp only [timeLaw_at,recorded_detection]
  exact (ENNReal.ofReal_sum_of_nonneg (fun t _ => first_nonneg I hit ρ t)).symm

/-- Differences between successive measured-plan probabilities recover
the first-time mass assigned to this precise tick. -/
theorem first_from_plans (ρ : DensityMatrix n) (h : Nat) :
    (DetectionPlan.seek hitReport (plan I hit (h+1)) ρ).1 true -
      (DetectionPlan.seek hitReport (plan I hit h) ρ).1 true = first I hit ρ h := by
  rw [plan_detection,plan_detection,Finset.sum_range_succ,add_sub_cancel_left]

theorem measured_limit (ρ : DensityMatrix n) :
    Tendsto (fun h => (DetectionPlan.record hitReport (plan I hit h) none ρ).1 true)
      atTop (𝓝 (1 - never I hit ρ)) := by
  simpa only [recorded_detection] using (first_hasSum I hit ρ).tendsto_sum_nat

end Mettapedia.ProbabilityTheory.QuantumProbability.RepeatedDetection
