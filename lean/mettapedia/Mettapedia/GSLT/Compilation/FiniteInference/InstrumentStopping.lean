module

public import Mettapedia.GSLT.Compilation.FiniteInference.MeasuredStopping
public import Mettapedia.ProbabilityTheory.QuantumProbability.FiniteInstrument

public meta import Mettapedia.GSLT.Compilation.FiniteInference.MeasuredStopping
import all Mettapedia.GSLT.Compilation.FiniteInference.MeasuredStopping
public meta import Mettapedia.ProbabilityTheory.QuantumProbability.FiniteInstrument
import all Mettapedia.ProbabilityTheory.QuantumProbability.FiniteInstrument
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

/-! # Basis measurements and subspace detectors

The repeated basis experiment is an instance of first detection by a
finite instrument. A yes/no detector testing a single rail has the same
immediate yes/no statistics as measuring every rail and then reporting
only whether that rail was occupied.
-/

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteInference.InstrumentStopping

open Mettapedia.ProbabilityTheory.QuantumProbability Mettapedia.InformationTheory Matrix
open scoped BigOperators Matrix ComplexOrder
variable {n : Nat}

theorem basis_law (ρ : DensityMatrix n) : (FiniteInstrument.basis n).outcomes ρ = ρ.readout := by
  apply Subtype.ext
  funext i
  change ((FiniteInstrument.basis n).operation i ρ).trace.re = _
  rw [FiniteInstrument.basis_operation,MeasuredStopping.outcome_mass]

private theorem ext_state {n : Nat} {ρ σ : DensityMatrix n} (mat : ρ.ρ = σ.ρ) : ρ = σ := by
  cases ρ; cases σ; cases mat; rfl

theorem basis_post (ρ : DensityMatrix n) (i : Fin n) (pos : 0 < (FiniteInstrument.basis n).mass ρ i) :
    (FiniteInstrument.basis n).posterior ρ i pos = MeasuredStopping.posterior ρ i := by
  have law : (FiniteInstrument.basis n).mass ρ i = ρ.readout.1 i :=
    congrFun (congrArg Subtype.val (basis_law ρ)) i
  rw [MeasuredStopping.posterior,dite_eq_left (law ▸ pos)]
  apply ext_state
  change ((FiniteInstrument.basis n).mass ρ i)⁻¹ • (FiniteInstrument.basis n).operation i ρ =
    (projectedState ρ (basisProjector i)).trace.re⁻¹ • projectedState ρ (basisProjector i)
  rw [FiniteInstrument.mass,FiniteInstrument.basis_operation]

variable {J : Type} [Fintype J]

private def mark (goal : Fin n → Bool) (i : Fin n) : Option Unit := if goal i then some () else none
open DetectionPlan (hitReport)

/-- Initially measure the basis, then evolve and remeasure for every channel. -/
noncomputable def monitored (goal : Fin n → Bool) : List (KrausChannel n n J) → DetectionPlan n Unit
  | [] => .measure (FiniteInstrument.basis n) (mark goal) .done
  | k::ks => .measure (FiniteInstrument.basis n) (mark goal) (.evolve k (monitored goal ks))

private theorem seen_mark (seen : Option Unit) (goal : Fin n → Bool) (i : Fin n) :
    (seen.orElse fun _ => mark goal i).isSome = (seen.isSome || goal i) := by
  cases seen <;> cases g : goal i <;> simp [mark,g]

theorem records_basis (goal : Fin n → Bool) (ks : List (KrausChannel n n J)) (ρ : DensityMatrix n) (seen : Option Unit) :
    DetectionPlan.record hitReport (monitored goal ks) seen ρ = MeasuredStopping.run goal ks seen.isSome ρ := by
  induction ks generalizing ρ seen with
  | nil =>
    rw [monitored,DetectionPlan.record,MeasuredStopping.run,← basis_law]
    apply FiniteInstrument.sample_eq_bind
    intro i pos
    exact congrArg Prob.dirac (seen_mark seen goal i)
  | cons k ks ih =>
    rw [monitored,DetectionPlan.record,MeasuredStopping.run,← basis_law]
    apply FiniteInstrument.sample_eq_bind
    intro i pos
    rw [DetectionPlan.record,ih,seen_mark,basis_post]

theorem seeks_basis (goal : Fin n → Bool) (ks : List (KrausChannel n n J)) (ρ : DensityMatrix n) :
    DetectionPlan.seek hitReport (monitored goal ks) ρ =
      Prob.bind ρ.readout (Mettapedia.ProbabilityTheory.Hypercube.FiniteStopping.seek goal
        (ks.map KrausChannel.basisKernel)) := by
  rw [DetectionPlan.first_detection, records_basis]
  exact MeasuredStopping.first_detection goal ks ρ

private theorem projector_sq (i : Fin n) : basisProjector i * basisProjector i = basisProjector i := by simp [basisProjector]

noncomputable def detectedRail (i : Fin n) := FiniteInstrument.binary (basisProjector i) (basisProjector_hermitian i) (projector_sq i)

noncomputable def fineReported (i : Fin n) := (FiniteInstrument.basis n).relabel (fun j => decide (j = i))

/-- Equality of the immediate click probability, for every input density. -/
theorem equal_click (i : Fin n) (ρ : DensityMatrix n) :
    (detectedRail i).outcomes ρ = (fineReported i).outcomes ρ := by
  have yes : ((detectedRail i).outcomes ρ).1 true = ρ.readout.1 i := by
    change ((detectedRail i).operation true ρ).trace.re = _
    rw [detectedRail,FiniteInstrument.binary_yes,MeasuredStopping.outcome_mass]
  have scan : ((fineReported i).outcomes ρ).1 true = ρ.readout.1 i := by
    rw [fineReported,FiniteInstrument.relabel_outcomes,basis_law,Prob.coarsen_apply,FiniteRV.pushforward_eq_sum_ite]
    simp
  apply Subtype.ext
  funext o
  cases o with
  | true => exact yes.trans scan.symm
  | false =>
    have h := ((detectedRail i).outcomes ρ).2.2
    have k := ((fineReported i).outcomes ρ).2.2
    rw [Fintype.sum_bool,yes] at h
    rw [Fintype.sum_bool,scan] at k
    linarith

/-- The nonselective basis measurement removes off-diagonal entries. -/
theorem basis_dephasing (ρ : DensityMatrix n) :
    ((FiniteInstrument.basis n).channel.act ρ).ρ = Matrix.diagonal (fun i => ρ.ρ i i) := by
  rw [← (FiniteInstrument.basis n).forget ρ]
  simp_rw [FiniteInstrument.basis_operation,MeasuredStopping.projected_basis]
  ext a b
  by_cases h : a = b
  · subst b; simp [Matrix.sum_apply,Matrix.single]
  · have disjoint (c : Fin n) : ¬ (c = a ∧ c = b) := fun pair => h (pair.1.symm.trans pair.2)
    simp [Matrix.sum_apply,Matrix.single,h,disjoint]

namespace ThreeRails

/-- A coherent state supported on the first two rails, with equal positive
amplitudes. The matrix is simultaneously a density and a projection. -/
private def vector : Fin 3 → ℂ := ![1,1,0]
private noncomputable def plusMatrix := (1/2 : ℝ) • Matrix.vecMulVec vector (star vector)

private theorem entry (i j : Fin 3) : plusMatrix i j = if i = 2 ∨ j = 2 then 0 else (1/2 : ℂ) := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff,plusMatrix,vector,Matrix.vecMulVec,Complex.real_smul]

private theorem positive : plusMatrix.PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star vector).smul (by norm_num : 0 ≤ (1/2 : ℝ))

private theorem trace_one : plusMatrix.trace = 1 := by
  norm_num [Fin.ext_iff,Matrix.trace,Matrix.diag,Fin.sum_univ_three,entry]

private theorem square : plusMatrix * plusMatrix = plusMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff,Matrix.mul_apply,Fin.sum_univ_three,entry]

noncomputable def input : DensityMatrix 3 := DensityMatrix.ofPosSemidef plusMatrix positive trace_one

/-- The later detector tests whether the initial superposition was preserved. -/
noncomputable def interference := FiniteInstrument.binary plusMatrix positive.isHermitian square

private theorem click (ρ : DensityMatrix 3) :
    (interference.outcomes ρ).1 true = (ρ.ρ * plusMatrix).trace.re := by
  change (interference.operation true ρ).trace.re = _
  rw [interference,FiniteInstrument.binary_yes,projectedState_mass ρ positive.isHermitian square]

/-- A negative answer of the third-rail detector projects onto the span
of the first two rails. -/
theorem complement : 1 - basisProjector (2 : Fin 3) = basisProjector 0 + basisProjector 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff,basisProjector,Matrix.single,Matrix.one_apply]

private theorem annihilates : basisProjector (2 : Fin 3) * plusMatrix = 0 ∧
    plusMatrix * basisProjector (2 : Fin 3) = 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff,basisProjector,Matrix.single,Matrix.mul_apply,Fin.sum_univ_three,entry]

theorem coarse_preserves : ((detectedRail (2 : Fin 3)).channel.act input).ρ = input.ρ := by
  rw [← (detectedRail (2 : Fin 3)).forget input,Fintype.sum_bool]
  simp only [detectedRail,FiniteInstrument.binary_yes,FiniteInstrument.binary_no,projectedState,
    input,DensityMatrix.ofPosSemidef,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(basisProjector_hermitian _).eq,
    one_sub_mul,mul_sub,mul_one,annihilates.1,annihilates.2,zero_mul,sub_zero,zero_add]

/-- The instruments have the same immediate recorded law. A subsequent
interference test succeeds with probability one after the coarse detector
and one half after individually measuring and forgetting the rail. -/
theorem interference_observed :
    (detectedRail (2 : Fin 3)).outcomes input = (fineReported (2 : Fin 3)).outcomes input ∧
    (interference.outcomes ((detectedRail (2 : Fin 3)).channel.act input)).1 true = 1 ∧
    (interference.outcomes ((fineReported (2 : Fin 3)).channel.act input)).1 true = 1/2 := by
  refine ⟨equal_click _ _,?_,?_⟩
  · rw [click,coarse_preserves]
    change (plusMatrix * plusMatrix).trace.re = 1
    rw [square,trace_one]
    rfl
  · rw [click]
    change ((((FiniteInstrument.basis 3).channel.act input).ρ * plusMatrix).trace).re = _
    rw [basis_dephasing]
    norm_num [Fin.ext_iff,Matrix.trace,Matrix.diag,Fin.sum_univ_three,input,DensityMatrix.ofPosSemidef,entry,
      Complex.div_re,Complex.div_im]

private noncomputable def response : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] ℝ where
  toFun A := (A * plusMatrix).trace.re
  map_add' a b := by simp [add_mul,Matrix.trace_add]
  map_smul' w a := by simp [Matrix.trace_smul,Complex.real_smul,Complex.mul_re]

/-- Record the first device's result without stopping there. A positive
interference test at the next measurement is the requested detection. -/
noncomputable def experiment {J : Type} [Fintype J] (device : FiniteInstrument 3 3 J Bool) : DetectionPlan 3 Unit :=
  .measure device (fun _ => none) (.measure interference (fun yes => if yes then some () else none) .done)

private theorem last_test (σ : DensityMatrix 3) :
    DetectionPlan.seek hitReport (DetectionPlan.measure interference (fun yes => if yes then some () else none) .done) σ =
      interference.outcomes σ := by
  refine (interference.sample_eq_bind σ (hitReport (none : Option Unit)) _ Prob.dirac ?_).trans (Prob.bind_dirac_right _)
  intro yes _
  cases yes <;> rfl

private theorem experiment_mass {J : Type} [Fintype J] (device : FiniteInstrument 3 3 J Bool) :
    (DetectionPlan.seek hitReport (experiment device) input).1 true =
      (interference.outcomes (device.channel.act input)).1 true := by
  have run : DetectionPlan.seek hitReport (experiment device) input =
      device.sample input (hitReport (none : Option Unit)) (fun _ => interference.outcomes) := by
    apply congrArg (device.sample input (hitReport (none : Option Unit)))
    funext _ σ
    exact last_test σ
  rw [run]
  exact device.sample_linear input _ _ true response click

/-- Equality of the two immediate click statistics does not determine
a common law of first detection for the rest of the schedule. -/
theorem different_detection :
    (DetectionPlan.seek hitReport (experiment (detectedRail (2 : Fin 3))) input).1 true = 1 ∧
    (DetectionPlan.seek hitReport (experiment (fineReported (2 : Fin 3))) input).1 true = 1/2 := by
  rw [experiment_mass,experiment_mass]
  exact interference_observed.2

end ThreeRails

end Mettapedia.GSLT.Compilation.FiniteInference.InstrumentStopping

end
