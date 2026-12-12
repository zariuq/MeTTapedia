module

public import Mettapedia.GSLT.Compilation.FiniteInference.Quantum
public import Mettapedia.ProbabilityTheory.Hypercube.FiniteStopping

@[expose] public section

/-! # First detection with repeated basis measurements

A measurement is performed initially and after every channel. The
conditional density is computed by the projective update. After a
positive-probability outcome its value depends only on that outcome.
This gives a finite classical first-passage kernel for the monitored
experiment. Inserting such a measurement into a coherent experiment is
a separate question about its effect on the subsequent Born readout.
-/

namespace Mettapedia.GSLT.Compilation.FiniteInference.MeasuredStopping

open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.QuantumProbability
open Mettapedia.ProbabilityTheory.Hypercube
open scoped Matrix ComplexOrder

variable {n : Nat} {J : Type*} [Fintype J]

theorem projected_basis (ρ : DensityMatrix n) (i : Fin n) :
    projectedState ρ (basisProjector i) = Matrix.single i i (ρ.ρ i i) := by
  simp [projectedState, basisProjector]

theorem outcome_mass (ρ : DensityMatrix n) (i : Fin n) :
    (projectedState ρ (basisProjector i)).trace.re = ρ.readout.1 i := by
  rw [projected_basis]
  simp

private theorem density_ext {ρ σ : DensityMatrix n} (h : ρ.ρ = σ.ρ) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

theorem positive_posterior (ρ : DensityMatrix n) (i : Fin n) (positive : 0 < ρ.readout.1 i) :
    conditionOnProjection ρ (basisProjector i) ((outcome_mass ρ i).symm ▸ positive) = basisDensity i := by
  apply density_ext
  change (projectedState ρ (basisProjector i)).trace.re⁻¹ • projectedState ρ (basisProjector i) = basisProjector i
  rw [outcome_mass, projected_basis, Matrix.smul_single]
  have diagonal : ρ.ρ i i = (ρ.readout.1 i : ℂ) := by
    apply Complex.ext
    · rfl
    · exact ((Complex.nonneg_iff.mp (ρ.posSemidef.diag_nonneg (i := i))).2).symm
  rw [diagonal, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ positive.ne']
  rfl

/-- The continuation at an impossible outcome has zero weight. -/
noncomputable def posterior (ρ : DensityMatrix n) (i : Fin n) : DensityMatrix n :=
  if h : 0 < ρ.readout.1 i then conditionOnProjection ρ (basisProjector i)
    ((outcome_mass ρ i).symm ▸ h) else ρ

private theorem bind_support {X Y : Type*} [Fintype X] [Fintype Y] (p : Prob X)
    {k l : X → Prob Y} (same : ∀ i, 0 < p.1 i → k i = l i) : Prob.bind p k = Prob.bind p l := by
  apply Subtype.ext
  funext y
  simp only [Prob.bind_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases positive : 0 < p.1 i
  · rw [same i positive]
  · rw [le_antisymm (le_of_not_gt positive) (p.2.1 i), zero_mul, zero_mul]

/-- Sample the Born outcome at every tick, update to its conditional
density, then apply the next channel even if an earlier tick succeeded. -/
noncomputable def run (goal : Fin n → Bool) : List (KrausChannel n n J) → Bool → DensityMatrix n → Prob Bool
  | [], seen, ρ => Prob.bind ρ.readout fun i => Prob.dirac (seen || goal i)
  | k :: ks, seen, ρ => Prob.bind ρ.readout fun i => run goal ks (seen || goal i) (k.act (posterior ρ i))

theorem measured_law (goal : Fin n → Bool) (ks : List (KrausChannel n n J)) (seen : Bool) (ρ : DensityMatrix n) :
    run goal ks seen ρ =
      Prob.bind ρ.readout (FiniteStopping.follow goal (ks.map KrausChannel.basisKernel) seen) := by
  induction ks generalizing seen ρ with
  | nil => rfl
  | cons k ks ih =>
    apply bind_support
    intro i positive
    rw [posterior, dite_eq_left positive, positive_posterior ρ i positive, ih]
    rfl

theorem first_detection (goal : Fin n → Bool) (ks : List (KrausChannel n n J)) (ρ : DensityMatrix n) :
    run goal ks false ρ = Prob.bind ρ.readout (FiniteStopping.seek goal (ks.map KrausChannel.basisKernel)) := by
  rw [measured_law, FiniteStopping.first_passage_law]

/-- Measuring at the input and discarding its result can change the
next output distribution. The rotation control uses an actual channel. -/
theorem rotation_measurement_changes_readout :
    ∃ ρ : DensityMatrix 2, (Controls.rotationChannel.act ρ).readout ≠
      Prob.bind ρ.readout Controls.rotationChannel.basisKernel := by
  by_contra! always
  exact Controls.rotation_has_no_classical_kernel ⟨_, always⟩

theorem permutation_measurement_preserves_readout (σ : Equiv.Perm (Fin n)) (ρ : DensityMatrix n) :
    ((KrausChannel.permutation σ).act ρ).readout =
      Prob.bind ρ.readout (KrausChannel.permutation σ).basisKernel :=
  (KrausChannel.permutation σ).readout_factors_of_diagonal (KrausChannel.permutation_preserves σ) ρ

/-- Start on rail zero and rotate twice. Observing the rail between
rotations changes the probability of returning to zero. -/
theorem two_rotations :
    let k := Controls.rotationChannel
    let afterFirst := k.act (basisDensity 0)
    (k.act afterFirst).readout.1 0 = 49 / 625 ∧
      (Prob.bind afterFirst.readout k.basisKernel).1 0 = 337 / 625 := by
  dsimp only
  simp only [DensityMatrix.readout_apply, KrausChannel.basisKernel, KrausChannel.act, KrausChannel.actMatrix,
    Controls.rotationChannel, DensityMatrix.ofPosSemidef, basisDensity, basisProjector,
    Fintype.sum_unique, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Prob.bind_apply]
  norm_num [Mettapedia.GSLT.Amplitude.rotation, Matrix.single, Complex.star_def, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im]

end Mettapedia.GSLT.Compilation.FiniteInference.MeasuredStopping

end
