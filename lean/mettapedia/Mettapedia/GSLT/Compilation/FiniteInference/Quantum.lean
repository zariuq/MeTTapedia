module

public import Mettapedia.GSLT.Compilation.FiniteInference.Probability
public import Mettapedia.Algebra.RationalComplexAmplitude
public import Mettapedia.ProbabilityTheory.Hypercube.FiniteQuantum
public import Mettapedia.GSLT.Amplitude.TransferOperator

@[expose] public section

/-!
# Exact quantum arithmetic in finite inference programs

Each amplitude has two scalar programs. A coherent sum is accumulated
before squared modulus is taken. The same arithmetic computes the Kraus
action on density matrices, with one separate term for each Kraus operator.
-/

namespace Mettapedia.GSLT.Compilation.FiniteInference

open Mettapedia.Algebra.RationalComplexAmplitude
open scoped BigOperators Matrix

structure ComplexExpression where
  real : Scalar ℚ
  imaginary : Scalar ℚ

namespace ComplexExpression

def value (e : ComplexExpression) : Option Amplitude :=
  e.real.value.bind fun a => e.imaginary.value.map fun b => fromPair (a, b)

def literal (a : Amplitude) : ComplexExpression :=
  ⟨.literal a.re, .literal a.im⟩

def product (left right : ComplexExpression) : ComplexExpression :=
  ⟨.apply .sub (.apply .mul left.real right.real) (.apply .mul left.imaginary right.imaginary),
   .apply .add (.apply .mul left.real right.imaginary) (.apply .mul left.imaginary right.real)⟩

def conjugate (e : ComplexExpression) : ComplexExpression :=
  ⟨e.real, .apply .sub (.literal 0) e.imaginary⟩

def conjugateValue (x : Amplitude) : Amplitude := fromPair (x.re, -x.im)

theorem conjugate_agrees (x : Amplitude) :
    intoComplex (conjugateValue x) = star (intoComplex x) := by
  apply Complex.ext
  · simp [conjugateValue, fromPair, intoComplex_re]
  · simp [conjugateValue, fromPair, intoComplex_im]

theorem value_iff (e : ComplexExpression) (a : Amplitude) :
    e.value = some a ↔ e.real.value = some a.re ∧ e.imaginary.value = some a.im := by
  unfold value
  cases e.real.value <;> cases e.imaginary.value <;> simp [fromPair]
  rename_i a' b'
  constructor
  · intro equal
    exact ⟨congrArg (fun x : Amplitude => x.re) equal,
      congrArg (fun x : Amplitude => x.im) equal⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp] theorem value_literal (a : Amplitude) : (literal a).value = some a := rfl

theorem value_product {left right : ComplexExpression} {a b : Amplitude}
    (l : left.value = some a) (r : right.value = some b) :
    (product left right).value = some (a * b) := by
  rw [value_iff] at l r
  simp only [product, value, Scalar.value, l.1, l.2, r.1, r.2, Operation.execute, Option.bind, Option.map]
  exact congrArg some (pair_multiply_agrees (toPair a) (toPair b))

theorem value_conjugate {expr : ComplexExpression} {a : Amplitude} (h : expr.value = some a) :
    (conjugate expr).value = some (conjugateValue a) := by
  rw [value_iff] at h
  simp [conjugate, conjugateValue, value, Scalar.value, h.1, h.2, Operation.execute]

def sumOfFn {n : ℕ} (terms : Fin n → ComplexExpression) : ComplexExpression :=
  ⟨Scalar.sumOfFn fun i => (terms i).real, Scalar.sumOfFn fun i => (terms i).imaginary⟩

theorem value_sumOfFn {n : ℕ} (terms : Fin n → ComplexExpression) (values : Fin n → Amplitude)
    (agrees : ∀ i, (terms i).value = some (values i)) :
    (sumOfFn terms).value = some (∑ i, values i) := by
  apply (value_iff _ _).2
  have each := fun i => (value_iff _ _).1 (agrees i)
  constructor
  · have h := Scalar.value_sumOfFn (fun i => (terms i).real) (fun i => (values i).re)
        (fun i => (each i).1)
    change (sumOfFn terms).real.value = _ at h
    rw [h]
    congr 1
    symm
    exact map_sum (QuadraticAlgebra.reₗ (-1 : ℚ) 0) values Finset.univ
  · have h := Scalar.value_sumOfFn (fun i => (terms i).imaginary) (fun i => (values i).im)
        (fun i => (each i).2)
    change (sumOfFn terms).imaginary.value = _ at h
    rw [h]
    congr 1
    symm
    exact map_sum (QuadraticAlgebra.imₗ (-1 : ℚ) 0) values Finset.univ

/-- Squared modulus, after evaluating the full complex expression. -/
def measure (expr : ComplexExpression) : Scalar ℚ :=
  .apply .add (.apply .mul expr.real expr.real) (.apply .mul expr.imaginary expr.imaginary)

theorem measure_value {expr : ComplexExpression} {a : Amplitude}
    (computed : expr.value = some a) : (measure expr).value = some (born a) := by
  rw [value_iff] at computed
  simp only [measure, Scalar.value, computed.1, computed.2, Operation.execute,
    Option.bind, born_formula]

end ComplexExpression

open ComplexExpression

/-- Coherent basis amplitudes after one linear transformation. -/
def linearStep {n m : ℕ} (operator : Fin m → Fin n → Amplitude)
    (input : Fin n → Amplitude) (i : Fin m) : ComplexExpression :=
  ComplexExpression.sumOfFn fun j => product (literal (operator i j)) (literal (input j))

theorem linearStep_value {n m : ℕ} (operator : Fin m → Fin n → Amplitude)
    (input : Fin n → Amplitude) (i : Fin m) :
    (linearStep operator input i).value = some (∑ j, operator i j * input j) :=
  ComplexExpression.value_sumOfFn _ _ fun _ => value_product rfl rfl

theorem basis_measure_value {n m : ℕ} (operator : Fin m → Fin n → Amplitude)
    (input : Fin n → Amplitude) (i : Fin m) :
    (measure (linearStep operator input i)).value = some (born (∑ j, operator i j * input j)) :=
  measure_value (linearStep_value operator input i)

theorem basis_measure_complex {n m : ℕ} (operator : Fin m → Fin n → Amplitude)
    (input : Fin n → Amplitude) (i : Fin m) :
    (Scalar.castReal (measure (linearStep operator input i))).value =
      some (Complex.normSq (∑ j, intoComplex (operator i j) * intoComplex (input j))) := by
  rw [Scalar.value_castReal, basis_measure_value]
  simp [born_agrees_complex, map_sum, map_mul]

/-- One entry of the sum of Kraus congruences. -/
def densityStep {n m k : ℕ} (operators : Fin k → Fin m → Fin n → Amplitude)
    (input : Fin n → Fin n → Amplitude) (i j : Fin m) : ComplexExpression :=
  ComplexExpression.sumOfFn fun a =>
    ComplexExpression.sumOfFn fun x =>
      ComplexExpression.sumOfFn fun y =>
        product (product (literal (operators a i x)) (literal (input x y)))
          (conjugate (literal (operators a j y)))

theorem densityStep_value {n m k : ℕ} (operators : Fin k → Fin m → Fin n → Amplitude)
    (input : Fin n → Fin n → Amplitude) (i j : Fin m) :
    (densityStep operators input i j).value =
      some (∑ a, ∑ x, ∑ y, operators a i x * input x y * conjugateValue (operators a j y)) := by
  apply ComplexExpression.value_sumOfFn
  intro a
  apply ComplexExpression.value_sumOfFn
  intro x
  apply ComplexExpression.value_sumOfFn
  intro y
  exact value_product (value_product rfl rfl) (value_conjugate rfl)

theorem densityStep_complex {n m k : ℕ} (operators : Fin k → Fin m → Fin n → Amplitude)
    (input : Fin n → Fin n → Amplitude) (i j : Fin m) :
    (densityStep operators input i j).value.map intoComplex =
      some ((∑ a : Fin k,
        Matrix.of (fun x y => intoComplex (operators a x y)) *
          Matrix.of (fun x y => intoComplex (input x y)) *
          (Matrix.of (fun x y => intoComplex (operators a x y)))ᴴ) i j) := by
  rw [densityStep_value]
  simp only [Option.map_some, map_sum, map_mul, conjugate_agrees, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
  apply congrArg some
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

def projectedEntry {n : ℕ} (projection input : Fin n → Fin n → Amplitude)
    (i j : Fin n) : ComplexExpression :=
  densityStep (fun _ : Fin 1 => projection) input i j

def projectionMass {n : ℕ} (projection input : Fin n → Fin n → Amplitude) : Scalar ℚ :=
  Scalar.sumOfFn fun i => (projectedEntry projection input i i).real

def conditionalProjection {n : ℕ} (projection input : Fin n → Fin n → Amplitude)
    (i j : Fin n) : ComplexExpression :=
  let entry := projectedEntry projection input i j
  let mass := projectionMass projection input
  ComplexExpression.mk (Scalar.apply .div entry.real mass) (Scalar.apply .div entry.imaginary mass)

def projectedValue {n : ℕ} (projection input : Fin n → Fin n → Amplitude)
    (i j : Fin n) : Amplitude :=
  ∑ a, ∑ b, projection i a * input a b * conjugateValue (projection j b)

theorem projectedEntry_value {n : ℕ} (projection input : Fin n → Fin n → Amplitude)
    (i j : Fin n) :
    (projectedEntry projection input i j).value = some (projectedValue projection input i j) := by
  simpa [projectedEntry, projectedValue] using
    densityStep_value (fun _ : Fin 1 => projection) input i j

theorem projectionMass_value {n : ℕ} (projection input : Fin n → Fin n → Amplitude) :
    (projectionMass projection input).value = some (∑ i, (projectedValue projection input i i).re) :=
  Scalar.value_sumOfFn _ _ fun i => ((value_iff _ _).1 (projectedEntry_value projection input i i)).1

theorem conditionalProjection_value {n : ℕ} (projection input : Fin n → Fin n → Amplitude)
    (i j : Fin n) :
    let entry := projectedValue projection input i j
    let mass := ∑ k, (projectedValue projection input k k).re
    (conditionalProjection projection input i j).value =
      if mass = 0 then none else some (fromPair (entry.re / mass, entry.im / mass)) := by
  dsimp only
  have entry := (value_iff _ _).1 (projectedEntry_value projection input i j)
  unfold conditionalProjection
  dsimp only
  simp only [value, Scalar.value, entry.1, entry.2, projectionMass_value, Operation.execute,
    Option.bind]
  split_ifs <;> rfl

open Mettapedia.ProbabilityTheory.QuantumProbability

noncomputable def amplitudeMatrix {n m : ℕ} (entries : Fin n → Fin m → Amplitude) :
    Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j => intoComplex (entries i j)

theorem projectedValue_complex {n : ℕ} (projection input : Fin n → Fin n → Amplitude)
    (ρ : DensityMatrix n) (represented : amplitudeMatrix input = ρ.ρ) (i j : Fin n) :
    intoComplex (projectedValue projection input i j) =
      projectedState ρ (amplitudeMatrix projection) i j := by
  have calcValue := densityStep_complex (fun _ : Fin 1 => projection) input i j
  rw [Fin.sum_univ_one] at calcValue
  change (projectedEntry projection input i j).value.map intoComplex =
    some ((amplitudeMatrix projection * amplitudeMatrix input *
      (amplitudeMatrix projection)ᴴ) i j) at calcValue
  rw [projectedEntry_value, Option.map_some, represented] at calcValue
  exact Option.some.inj calcValue

theorem conditionalProjection_complex {n : ℕ}
    (projection input : Fin n → Fin n → Amplitude) (ρ : DensityMatrix n)
    (represented : amplitudeMatrix input = ρ.ρ)
    (positive : 0 < (projectedState ρ (amplitudeMatrix projection)).trace.re) (i j : Fin n) :
    (conditionalProjection projection input i j).value.map intoComplex =
      some ((conditionOnProjection ρ (amplitudeMatrix projection) positive).ρ i j) := by
  let mass := ∑ k, (projectedValue projection input k k).re
  let A := projectedState ρ (amplitudeMatrix projection)
  have mass_eq : (mass : ℝ) = A.trace.re := by
    simp only [mass, Rat.cast_sum, Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => by
      simpa only [intoComplex_re] using congrArg Complex.re
        (projectedValue_complex projection input ρ represented k k)
  have pos_real : 0 < (mass : ℝ) := by rw [mass_eq]; exact positive
  have pos : 0 < mass := by exact_mod_cast pos_real
  rw [conditionalProjection_value]
  change (if mass = 0 then none else some (fromPair
      ((projectedValue projection input i j).re / mass,
       (projectedValue projection input i j).im / mass))).map intoComplex = _
  rw [ite_eq_right pos.ne', Option.map_some, Option.some.injEq]
  have entry := projectedValue_complex projection input ρ represented i j
  apply Complex.ext
  · have re := congrArg Complex.re entry
    simp only [intoComplex_re] at re
    simp only [intoComplex_re, fromPair, Rat.cast_div, conditionOnProjection,
      DensityMatrix.ofPosSemidef, Matrix.smul_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [re, mass_eq, div_eq_mul_inv, mul_comm]
  · have im := congrArg Complex.im entry
    simp only [intoComplex_im] at im
    simp only [intoComplex_im, fromPair, Rat.cast_div, conditionOnProjection,
      DensityMatrix.ofPosSemidef, Matrix.smul_apply, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [im, mass_eq, div_eq_mul_inv, mul_comm]

namespace Controls

noncomputable def rotationChannel : KrausChannel 2 2 Unit where
  operator _ := Mettapedia.GSLT.Amplitude.rotation
  complete := by
    simp only [Fintype.sum_unique]
    exact Matrix.mem_unitaryGroup_iff'.mp
      (Mettapedia.GSLT.Amplitude.mem_unitaryGroup_of_isometry
        Mettapedia.GSLT.Amplitude.equal_support_orthogonal.2)

theorem rotation_has_no_classical_kernel :
    ¬ ∃ kernel : Fin 2 → Mettapedia.InformationTheory.Prob (Fin 2),
      ∀ ρ : DensityMatrix 2, (rotationChannel.act ρ).readout =
        Mettapedia.InformationTheory.Prob.bind ρ.readout kernel := by
  rw [rotationChannel.readout_factors_iff]
  intro diagonal
  have zero := diagonal 0 0 1 (by decide)
  rw [KrausChannel.basisEffect_apply, Fintype.sum_unique] at zero
  change star (Mettapedia.GSLT.Amplitude.rotation 0 0) *
    Mettapedia.GSLT.Amplitude.rotation 0 1 = 0 at zero
  have real := congrArg Complex.re zero
  norm_num [Mettapedia.GSLT.Amplitude.rotation, Complex.mul_re, Complex.div_re,
    Complex.div_im] at real

end Controls

end Mettapedia.GSLT.Compilation.FiniteInference

end
