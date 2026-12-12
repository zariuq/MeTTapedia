module

public import Mettapedia.ProbabilityTheory.QuantumProbability.Basic
public import Mettapedia.InformationTheory.FiniteProbability
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Classical observations of finite quantum channels

The Born observation in a fixed basis sends a density matrix to a probability
vector. A channel induces a classical transition on that vector precisely
when its adjoint preserves the diagonal effects of the chosen basis.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.QuantumProbability

open Matrix Finset Mettapedia.InformationTheory
open scoped BigOperators ComplexOrder Matrix

variable {n m : ℕ}

private theorem hermitianQuadratic_real {A : Matrix (Fin n) (Fin n) ℂ}
    (h : A.IsHermitian) (v : Fin n → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (star v ⬝ᵥ (A *ᵥ v)) = _
  rw [← star_dotProduct, star_mulVec, h.eq, ← dotProduct_mulVec]

theorem DensityMatrix.posSemidef (ρ : DensityMatrix n) : ρ.ρ.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨ρ.hermitian, fun v => ?_⟩
  exact Complex.nonneg_iff.mpr ⟨ρ.positive v, (hermitianQuadratic_real ρ.hermitian v).symm⟩

def DensityMatrix.ofPosSemidef (A : Matrix (Fin n) (Fin n) ℂ)
    (positive : A.PosSemidef) (normalized : A.trace = 1) : DensityMatrix n where
  ρ := A
  hermitian := positive.isHermitian
  trace_one := normalized
  positive v := (Complex.nonneg_iff.mp (positive.dotProduct_mulVec_nonneg v)).1

noncomputable def DensityMatrix.readout (ρ : DensityMatrix n) : Prob (Fin n) :=
  ⟨fun i => (ρ.ρ i i).re, by
    constructor
    · intro i
      exact (Complex.nonneg_iff.mp (ρ.posSemidef.diag_nonneg (i := i))).1
    · have trace := congrArg Complex.re ρ.trace_one
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using trace⟩

@[simp] theorem DensityMatrix.readout_apply (ρ : DensityMatrix n) (i : Fin n) :
    ρ.readout.1 i = (ρ.ρ i i).re := rfl

def basisProjector (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single i i 1

theorem basisProjector_hermitian (i : Fin n) : (basisProjector i).IsHermitian := by
  ext a b
  simp [basisProjector, Matrix.single, and_comm]

theorem trace_mul_basisProjector (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (A * basisProjector i).trace = A i i := by
  simp [basisProjector, Matrix.trace_mul_single]

noncomputable def basisDensity (i : Fin n) : DensityMatrix n :=
  DensityMatrix.ofPosSemidef (basisProjector i) (by
    have h := Matrix.posSemidef_vecMulVec_self_star (Pi.single i (1 : ℂ))
    convert h using 1
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp_all [basisProjector, Matrix.single, vecMulVec, Pi.single_apply, eq_comm])
    (by simp [basisProjector])

@[simp] theorem basisDensity_readout (i : Fin n) :
    (basisDensity i).readout = Prob.dirac i := by
  apply Subtype.ext
  funext x
  by_cases hx : x = i <;>
    simp_all [basisDensity, DensityMatrix.ofPosSemidef, basisProjector, Matrix.single, eq_comm]

/-- A finite Kraus description of a trace-preserving quantum channel. -/
structure KrausChannel (n m : ℕ) (J : Type*) [Fintype J] where
  operator : J → Matrix (Fin m) (Fin n) ℂ
  complete : ∑ j, (operator j)ᴴ * operator j = 1

namespace KrausChannel

variable {J : Type*} [Fintype J]

noncomputable def actMatrix (K : KrausChannel n m J) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ j, K.operator j * A * (K.operator j)ᴴ

theorem trace_actMatrix (K : KrausChannel n m J) (A : Matrix (Fin n) (Fin n) ℂ) :
    (K.actMatrix A).trace = A.trace := by
  unfold actMatrix
  rw [Matrix.trace_sum]
  calc
    _ = ∑ j, ((K.operator j)ᴴ * K.operator j * A).trace := by
      exact Finset.sum_congr rfl fun j _ => Matrix.trace_mul_cycle _ _ _
    _ = _ := by rw [← Matrix.trace_sum, ← Matrix.sum_mul, K.complete, one_mul]

noncomputable def act (K : KrausChannel n m J) (ρ : DensityMatrix n) : DensityMatrix m :=
  DensityMatrix.ofPosSemidef (K.actMatrix ρ.ρ)
    (Matrix.posSemidef_sum _ fun j _ => ρ.posSemidef.mul_mul_conjTranspose_same (K.operator j))
    ((K.trace_actMatrix ρ.ρ).trans ρ.trace_one)

noncomputable def adjoint (K : KrausChannel n m J) (B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ j, (K.operator j)ᴴ * B * K.operator j

theorem adjoint_posSemidef (K : KrausChannel n m J) {B : Matrix (Fin m) (Fin m) ℂ}
    (positive : B.PosSemidef) : (K.adjoint B).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ => positive.conjTranspose_mul_mul_same (K.operator j)

theorem trace_adjoint (K : KrausChannel n m J) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) :
    (K.actMatrix A * B).trace = (A * K.adjoint B).trace := by
  simp only [actMatrix, adjoint, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (K.operator j)]
  simp only [Matrix.mul_assoc]

noncomputable def basisEffect (K : KrausChannel n m J) (y : Fin m) :
    Matrix (Fin n) (Fin n) ℂ :=
  K.adjoint (basisProjector y)

theorem basisEffect_positive (K : KrausChannel n m J) (y : Fin m) :
    (K.basisEffect y).PosSemidef :=
  K.adjoint_posSemidef (basisDensity y).posSemidef

theorem basisEffect_apply (K : KrausChannel n m J) (y : Fin m) (i j : Fin n) :
    K.basisEffect y i j = ∑ a, star (K.operator a y i) * K.operator a y j := by
  simp only [basisEffect, adjoint, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp [basisProjector, Matrix.single, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_and, mul_ite]

theorem readout_act (K : KrausChannel n m J) (ρ : DensityMatrix n) (y : Fin m) :
    (K.act ρ).readout.1 y = (ρ.ρ * K.basisEffect y).trace.re := by
  change (K.actMatrix ρ.ρ y y).re = _
  unfold basisEffect
  rw [← K.trace_adjoint, trace_mul_basisProjector]

noncomputable def basisKernel (K : KrausChannel n m J) (x : Fin n) : Prob (Fin m) :=
  (K.act (basisDensity x)).readout

theorem basisKernel_apply (K : KrausChannel n m J) (x : Fin n) (y : Fin m) :
    (K.basisKernel x).1 y = (K.basisEffect y x x).re := by
  rw [basisKernel, readout_act]
  change (basisProjector x * K.basisEffect y).trace.re = _
  simp [basisProjector, Matrix.trace_single_mul]

def PreservesDiagonal (K : KrausChannel n m J) : Prop :=
  ∀ y a b, a ≠ b → K.basisEffect y a b = 0

theorem readout_factors_of_diagonal (K : KrausChannel n m J)
    (diagonal : K.PreservesDiagonal) (ρ : DensityMatrix n) :
    (K.act ρ).readout = Prob.bind ρ.readout K.basisKernel := by
  apply Subtype.ext
  funext y
  rw [readout_act, Prob.bind_apply]
  have eq : K.basisEffect y = Matrix.diagonal (fun i => K.basisEffect y i i) := by
    ext a b
    by_cases equal : a = b
    · subst b
      simp
    · simp [equal, diagonal y a b equal]
  conv_lhs => rw [eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum, basisKernel_apply,
    DensityMatrix.readout_apply]
  apply Finset.sum_congr rfl
  intro i _
  have real := (Complex.nonneg_iff.mp ((K.basisEffect_positive y).diag_nonneg (i := i))).2
  simp [Complex.mul_re, ← real]

private def phaseVector (a b : Fin n) (z : ℂ) : Fin n → ℂ :=
  Pi.single a 1 + Pi.single b z

private lemma vecMulVec_single (a b : Fin n) (z w : ℂ) :
    vecMulVec (Pi.single a z) (star (Pi.single b w)) = Matrix.single a b (z * star w) := by
  ext i j
  by_cases ia : i = a <;> by_cases jb : j = b <;>
    simp_all [Pi.single_apply, Matrix.single, vecMulVec, eq_comm]

private lemma phaseOuter (a b : Fin n) (z : ℂ) (unit : z * star z = 1) :
    vecMulVec (phaseVector a b z) (star (phaseVector a b z)) =
      basisProjector a + basisProjector b + Matrix.single a b (star z) + Matrix.single b a z := by
  simp only [phaseVector, star_add, add_vecMulVec, vecMulVec_add, vecMulVec_single,
    star_one, mul_one, one_mul, unit, basisProjector]
  abel

private noncomputable def phaseDensity (a b : Fin n) (different : a ≠ b) (z : ℂ)
    (unit : z * star z = 1) : DensityMatrix n :=
  DensityMatrix.ofPosSemidef ((1 / 2 : ℝ) •
    vecMulVec (phaseVector a b z) (star (phaseVector a b z)))
    ((Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num))
    (by
      rw [phaseOuter a b z unit, Matrix.trace_smul]
      norm_num [Matrix.trace_add, basisProjector, different, different.symm, Complex.real_smul])

private lemma phase_readout (a b : Fin n) (different : a ≠ b) (z w : ℂ)
    (uz : z * star z = 1) (uw : w * star w = 1) :
    (phaseDensity a b different z uz).readout = (phaseDensity a b different w uw).readout := by
  apply Subtype.ext
  funext i
  simp only [DensityMatrix.readout_apply, phaseDensity, DensityMatrix.ofPosSemidef]
  rw [phaseOuter a b z uz, phaseOuter a b w uw]
  by_cases ia : i = a <;> by_cases ib : i = b <;>
    simp_all [Matrix.single, eq_comm]

private lemma trace_phase (a b : Fin n) (different : a ≠ b) (z : ℂ)
    (unit : z * star z = 1) (E : Matrix (Fin n) (Fin n) ℂ) :
    ((phaseDensity a b different z unit).ρ * E).trace =
      (1 / 2 : ℝ) • (E a a + E b b + star z * E b a + z * E a b) := by
  change (((1 / 2 : ℝ) • _) * E).trace = _
  rw [phaseOuter a b z unit, Matrix.smul_mul, Matrix.trace_smul]
  simp only [add_mul, Matrix.trace_add, basisProjector, Matrix.trace_single_mul,
    smul_eq_mul, one_mul]

theorem diagonal_of_readout_factors (K : KrausChannel n m J) (kernel : Fin n → Prob (Fin m))
    (agreement : ∀ ρ : DensityMatrix n, (K.act ρ).readout = Prob.bind ρ.readout kernel) :
    K.PreservesDiagonal := by
  intro y a b different
  let E := K.basisEffect y
  have phase_agreement (z w : ℂ) (uz : z * star z = 1) (uw : w * star w = 1) :
      ((phaseDensity a b different z uz).ρ * E).trace.re =
        ((phaseDensity a b different w uw).ρ * E).trace.re := by
    rw [← K.readout_act (phaseDensity a b different z uz) y,
      ← K.readout_act (phaseDensity a b different w uw) y,
      agreement, agreement, phase_readout a b different z w uz uw]
  have re := phase_agreement 1 (-1) (by simp) (by simp)
  have im := phase_agreement Complex.I (-Complex.I)
    (by simp [Complex.I_mul_I]) (by simp [Complex.I_mul_I])
  have hermitian := (K.basisEffect_positive y).isHermitian.apply a b
  have hermitianRe : (E b a).re = (E a b).re := by
    simpa [E, Complex.star_def] using congrArg Complex.re hermitian
  have hermitianIm : -(E b a).im = (E a b).im := by
    simpa [E, Complex.star_def] using congrArg Complex.im hermitian
  change E a b = 0
  apply Complex.ext
  · simp only [trace_phase, Complex.real_smul, Complex.mul_re, Complex.add_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im, Complex.zero_re] at re ⊢
    norm_num at re
    linarith
  · simp only [trace_phase, Complex.real_smul, Complex.mul_re, Complex.add_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.zero_im] at im ⊢
    norm_num at im
    linarith

/-- A classical stochastic evolution for the Born readout exists exactly
when every measured effect stays diagonal in the input basis. -/
theorem readout_factors_iff (K : KrausChannel n m J) :
    (∃ kernel : Fin n → Prob (Fin m),
      ∀ ρ : DensityMatrix n, (K.act ρ).readout = Prob.bind ρ.readout kernel) ↔
      K.PreservesDiagonal := by
  constructor
  · rintro ⟨kernel, agreement⟩
    exact K.diagonal_of_readout_factors kernel agreement
  · intro diagonal
    exact ⟨K.basisKernel, K.readout_factors_of_diagonal diagonal⟩

theorem readout_kernel_unique (K : KrausChannel n m J) (kernel : Fin n → Prob (Fin m))
    (agreement : ∀ ρ : DensityMatrix n, (K.act ρ).readout = Prob.bind ρ.readout kernel) :
    kernel = K.basisKernel := by
  funext i
  simpa only [basisDensity_readout, Prob.bind_dirac, basisKernel] using (agreement (basisDensity i)).symm

/-- A permutation of basis vectors gives a single-operator channel. -/
def permutation (σ : Equiv.Perm (Fin n)) : KrausChannel n n Unit where
  operator _ := σ.permMatrix ℂ
  complete := by
    simp only [Fintype.sum_unique, Matrix.conjTranspose_permMatrix]
    rw [← Matrix.permMatrix_mul]
    simp

theorem permutation_preserves (σ : Equiv.Perm (Fin n)) :
    (permutation σ).PreservesDiagonal := by
  intro y a b different
  simp only [basisEffect, adjoint, permutation, Fintype.sum_unique, Matrix.conjTranspose_permMatrix]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id_eq, Equiv.Perm.inv_def, basisProjector]
  by_cases first : y = σ.symm a
  · simp [Matrix.single, first, different]
  · simp [Matrix.single, first]

end KrausChannel

/-! ## Projective measurement -/

/-- The unnormalized state resulting from a projection. -/
noncomputable def projectedState (ρ : DensityMatrix n) (P : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  P * ρ.ρ * Pᴴ

theorem projectedState_positive (ρ : DensityMatrix n) (P : Matrix (Fin n) (Fin n) ℂ) :
    (projectedState ρ P).PosSemidef :=
  ρ.posSemidef.mul_mul_conjTranspose_same P

theorem projectedState_mass (ρ : DensityMatrix n) {P : Matrix (Fin n) (Fin n) ℂ}
    (hermitian : P.IsHermitian) (idempotent : P * P = P) :
    (projectedState ρ P).trace = (ρ.ρ * P).trace := by
  rw [projectedState, Matrix.trace_mul_cycle, hermitian.eq, idempotent, Matrix.trace_mul_comm]

noncomputable def conditionOnProjection (ρ : DensityMatrix n) (P : Matrix (Fin n) (Fin n) ℂ)
    (positive : 0 < (projectedState ρ P).trace.re) : DensityMatrix n :=
  let A := projectedState ρ P
  DensityMatrix.ofPosSemidef ((A.trace.re)⁻¹ • A)
    ((projectedState_positive ρ P).smul (inv_nonneg.mpr positive.le))
    (by
      rw [Matrix.trace_smul, Complex.real_smul]
      apply Complex.ext
      · rw [Complex.mul_re]
        simpa using inv_mul_cancel₀ (show A.trace.re ≠ 0 from positive.ne')
      · have h (i : Fin n) : (A i i).im = 0 :=
          ((Complex.nonneg_iff.mp ((projectedState_positive ρ P).diag_nonneg (i := i))).2).symm
        have traceReal : A.trace.im = 0 := by simp [Matrix.trace, Matrix.diag, Complex.im_sum, h]
        simp [Complex.mul_im, traceReal])

end Mettapedia.ProbabilityTheory.QuantumProbability
