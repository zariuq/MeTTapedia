module

public import Mettapedia.ProbabilityTheory.QuantumProbability.RepeatedDetection
public import Mettapedia.GSLT.Compilation.FiniteInference.Quantum

@[expose] public section

/-! # Dark, partial and bright repeated detectors

A Lüders detector without further mixing leaves its missed component
dark. Inserting the same unitary rotation before each measurement permits
further detection and gives a geometric first-detection law.
-/

set_option autoImplicit false
namespace Mettapedia.ProbabilityTheory.QuantumProbability.RepeatedDetection
open Matrix Finset Filter Mettapedia.InformationTheory
open scoped Matrix BigOperators ComplexOrder Topology
open Mettapedia.GSLT.Compilation.FiniteInference.Controls (rotationChannel)
open Mettapedia.GSLT.Amplitude (rotation)

variable {n : Nat}
section Projection
variable (P : Operator n) (self : P.IsHermitian) (idem : P*P=P)

private theorem select_yes (A : Operator n) :
    selected (FiniteInstrument.binary P self idem) id A = P * A * Pᴴ := by
  simp [selected_apply,FiniteInstrument.binary,Finset.sum_filter]

private theorem select_no (A : Operator n) :
    selected (FiniteInstrument.binary P self idem) (fun o => !(id o)) A = (1-P) * A * (1-P)ᴴ := by
  simp [selected_apply,FiniteInstrument.binary,Finset.sum_filter]

/-- After a miss on an orthogonal projection, repeating it without
an intervening evolution cannot detect a hit. -/
theorem projector_late_zero (ρ : DensityMatrix n) (t : Nat) :
    first (FiniteInstrument.binary P self idem) id ρ (t+1) = 0 := by
  unfold first
  rw [surviving_succ,select_no,select_yes]
  have disjoint : P * (1 - P) = 0 := by rw [mul_sub,mul_one,idem,sub_self]
  simp [← Matrix.mul_assoc,disjoint]

theorem projector_eventual (ρ : DensityMatrix n) :
    (∑' t, first (FiniteInstrument.binary P self idem) id ρ t) = (ρ.ρ * P).trace.re := by
  rw [tsum_eq_single 0 (fun t different => by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero different
    exact projector_late_zero P self idem ρ k),first,surviving_zero,select_yes]
  exact congrArg Complex.re (projectedState_mass ρ self idem)

end Projection

namespace Controls

theorem projector_idem (j : Fin 2) : basisProjector j * basisProjector j = basisProjector j := by simp [basisProjector]

noncomputable def railOne := FiniteInstrument.binary (basisProjector (1 : Fin 2)) (basisProjector_hermitian _) (projector_idem _)

theorem dark : (∑' t, first railOne id (basisDensity 0) t) = 0 := by
  rw [railOne,projector_eventual,trace_mul_basisProjector]
  simp [basisDensity,DensityMatrix.ofPosSemidef,basisProjector,Matrix.single]

/-- Rotate once and then apply the same rail detector forever. The
orthogonal remainder survives every later measurement. -/
theorem partial_detection : (∑' t, first railOne id (rotationChannel.act (basisDensity 0)) t) = 16/25 := by
  rw [railOne,projector_eventual,trace_mul_basisProjector]
  simp only [KrausChannel.act,KrausChannel.actMatrix,rotationChannel,DensityMatrix.ofPosSemidef,basisDensity,
    basisProjector,Fintype.sum_unique,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  norm_num [rotation,Matrix.single,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]

/-- The Kraus operators first rotate and then record the rail. -/
noncomputable def rotating : FiniteInstrument 2 2 (Fin 2) (Fin 2) where
  visible := id
  channel :=
    { operator := fun j => basisProjector j * rotation
      complete := by
        have sq (j : Fin 2) : (basisProjector j)ᴴ * basisProjector j = basisProjector j := by
          rw [(basisProjector_hermitian j).eq,projector_idem]
        have rails : (∑ j : Fin 2, basisProjector j) = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two,basisProjector,Matrix.single,Matrix.one_apply]
        have isometry : rotationᴴ * rotation = 1 := by
          simpa [rotationChannel] using rotationChannel.complete
        calc
          _ = ∑ j : Fin 2, rotationᴴ * basisProjector j * rotation := by
            apply Finset.sum_congr rfl
            intro j _
            simp only [Matrix.conjTranspose_mul]
            rw [←Matrix.mul_assoc,Matrix.mul_assoc _ _ (basisProjector j),sq]
          _ = rotationᴴ * (∑ j : Fin 2, basisProjector j) * rotation := by
            rw [Finset.mul_sum,Finset.sum_mul]
          _ = 1 := by rw [rails,mul_one,isometry] }

def onOne (j : Fin 2) := decide (j = 1)

private theorem quiet_on_zero :
    selected rotating (fun j => !(onOne j)) (basisDensity 0).ρ = (9/25 : ℝ) • (basisDensity 0).ρ := by
  simp only [selected_apply,rotating,Finset.sum_filter,Fin.sum_univ_two,onOne,id_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff,basisDensity,DensityMatrix.ofPosSemidef,basisProjector,Matrix.single,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fin.sum_univ_two,rotation,Complex.real_smul,Complex.star_def,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,map_ofNat]

theorem surviving_geometric (t : Nat) :
    surviving rotating onOne t (basisDensity 0).ρ = (9/25 : ℝ)^t • (basisDensity 0).ρ := by
  induction t with
  | zero => simp [surviving_zero]
  | succ t ih => rw [surviving_succ,ih,map_smul,quiet_on_zero,smul_smul,pow_succ]

theorem geometric_survival (t : Nat) : survival rotating onOne (basisDensity 0) t = (9/25 : ℝ)^t := by
  unfold survival
  rw [surviving_geometric,map_smul]
  have one : weight (basisDensity (n := 2) 0).ρ = 1 := congrArg Complex.re (basisDensity _).trace_one
  simp [one]

theorem geometric_first (t : Nat) :
    first rotating onOne (basisDensity 0) t = (9/25 : ℝ)^t * (16/25) := by
  have conserved := balance rotating onOne (basisDensity 0) t
  rw [geometric_survival,geometric_survival,pow_succ] at conserved
  linarith

theorem bright : (∑' t, first rotating onOne (basisDensity 0) t) = 1 := by
  rw [eventual]
  have decays : Tendsto (fun t : Nat => (9/25 : ℝ)^t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have recorded := survival_limit rotating onOne (basisDensity 0)
  simp_rw [show survival rotating onOne (basisDensity 0) = fun t => (9/25 : ℝ)^t from funext geometric_survival] at recorded
  rw [tendsto_nhds_unique recorded decays,sub_zero]

/-- The probability of the distinguished never-detected outcome in
each of the three experiments. -/
theorem never_outcomes :
    timeLaw railOne id (basisDensity 0) none = 1 ∧
    timeLaw railOne id (rotationChannel.act (basisDensity 0)) none = ENNReal.ofReal (9/25) ∧
    timeLaw rotating onOne (basisDensity 0) none = 0 := by
  have d : never railOne id (basisDensity 0) = 1 := by linarith [eventual railOne id (basisDensity 0),dark]
  have p : never railOne id (rotationChannel.act (basisDensity 0)) = 9/25 := by
    linarith [eventual railOne id (rotationChannel.act (basisDensity 0)),partial_detection]
  have b : never rotating onOne (basisDensity 0) = 0 := by linarith [eventual rotating onOne (basisDensity 0),bright]
  simp [d,p,b]

end Controls
end Mettapedia.ProbabilityTheory.QuantumProbability.RepeatedDetection

end
