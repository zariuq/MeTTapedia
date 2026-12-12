module

public import Mettapedia.Algebra.AsymptoticSpectrum.Tables
public import OAI.LinearAlgebra.SpectralBooks.TensorSemiring
public import OAI.LinearAlgebra.SpectralBooks.Spectrum
public import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal
public import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nonzero

/-!
# Spectral points of tables

Tables over the parties `J`, taken up to mutual restriction, form a commutative semiring: direct sum is the
addition, tensor product the multiplication, the unit table the one (OpenAI's `TensorClass`, from the formalization
accompanying *Euclidean geometry in the asymptotic spectrum of tensors*, 2026). Its restriction order is
compatible with both operations, so it has an asymptotic spectrum in Strassen's sense: the semiring homomorphisms to
`ℝ≥0` that restriction cannot increase. A **spectral point** of tables is a point of that spectrum
(`SpectralPoint`).

This module reads tables into that semiring:

* `tableClass` sends a table to its class. Restriction becomes the order (`tableClass_le_iff`), the tensor product
  the product, the direct sum the sum, the unit table the one, and the label of `q` values shared by all parties the
  natural number `q` (`tableClass_sharedLabel_univ`).
* `SpectralPoint.value` reads a point on a table. It obeys the five laws of a valuation: local maps cannot increase
  it (`restrict_le`), it multiplies on tensor products (`tensor_eq`), adds on direct sums (`directSum_eq`), is `1` on
  the unit table (`unit_eq`) and `0` on the zero table (`zero_eq`).
* Conversely a valuation of tables with those five laws is constant on classes, and is a point
  (`SpectralPoint.ofValuation`).

References: Strassen, *The asymptotic spectrum of tensors* (1988); Wigderson and Zuiddam, *Asymptotic spectra:
theory, applications and extensions* (2023).
-/


@[expose] public section

namespace Mettapedia.Algebra.AsymptoticSpectrum

open Finset OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped NNReal

section Classes

variable {R : Type*} [CommSemiring R] {J : Type} [Fintype J]

/-- A table as a site tensor: every party is a site with its own finite coordinates. -/
def tableRaw {V : J → Type} [∀ j, Fintype (V j)] (T : Table R V) : Raw.{0} J R :=
  ⟨V, inferInstance, T⟩

/-- The class of a table up to mutual restriction. -/
def tableClass {V : J → Type} [∀ j, Fintype (V j)] (T : Table R V) : TensorClass.{0} J R :=
  ofRaw (tableRaw T)

omit [CommSemiring R] [Fintype J] in
@[simp] theorem tableRaw_coeff {V : J → Type} [∀ j, Fintype (V j)] (T : Table R V) : (tableRaw T).coeff = T := rfl

/-- Restriction of tables is the order of their classes. -/
theorem tableClass_le_iff [DecidableEq J] {V W : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)]
    {T : Table R W} {T' : Table R V} : tableClass T ≤ tableClass T' ↔ Restricts T T' := by
  rw [tableClass, tableClass, ofRaw_le_iff]
  show Crossing.IsRestriction T T' ↔ _
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, funext fun w => (hM w).trans ?_⟩
    simp only [restrict, mul_comm (T' _)]
    congr 2
    exact Subsingleton.elim _ _
  · rintro ⟨M, rfl⟩
    refine ⟨M, fun w => ?_⟩
    simp only [restrict, mul_comm (T' _)]
    congr 2
    exact Subsingleton.elim _ _

/-- Every table is a restriction of itself. -/
theorem Restricts.refl [DecidableEq J] {V : J → Type} [∀ j, Fintype (V j)] (T : Table R V) : Restricts T T :=
  tableClass_le_iff.mp le_rfl

/-- A restriction of a restriction is a restriction: local maps compose. -/
theorem Restricts.trans [DecidableEq J] {U V W : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (V j)]
    [∀ j, Fintype (W j)] {T₁ : Table R U} {T₂ : Table R V} {T₃ : Table R W} (h₁₂ : Restricts T₁ T₂)
    (h₂₃ : Restricts T₂ T₃) : Restricts T₁ T₃ :=
  tableClass_le_iff.mp ((tableClass_le_iff.mpr h₁₂).trans (tableClass_le_iff.mpr h₂₃))

/-- Tensor product of tables is the product of classes. -/
theorem tableClass_tensor {V V' : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (V' j)] (T : Table R V)
    (T' : Table R V') : tableClass (tensor T T') = tableClass T * tableClass T' := rfl

/-- On at least one party, the direct sum of tables is OpenAI's block sum of coefficients. -/
theorem directSum_eq_sumCoeff [Nonempty J] {V V' : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (V' j)]
    (T : Table R V) (T' : Table R V') : directSum T T' = sumCoeff T T' := by
  funext y
  by_cases hl : ∀ j, (y j).isLeft
  · obtain ⟨x, rfl⟩ : ∃ x : (j : J) → V j, y = fun j => Sum.inl (x j) :=
      ⟨fun j => (y j).getLeft (hl j), funext fun j => (Sum.inl_getLeft (y j) (hl j)).symm⟩
    rw [directSum_inl, sumCoeff_inl]
  · by_cases hr : ∀ j, (y j).isRight
    · obtain ⟨x, rfl⟩ : ∃ x : (j : J) → V' j, y = fun j => Sum.inr (x j) :=
        ⟨fun j => (y j).getRight (hr j), funext fun j => (Sum.inr_getRight (y j) (hr j)).symm⟩
      rw [directSum_inr, sumCoeff_inr]
    · push Not at hl hr
      obtain ⟨k, hk⟩ := hl
      obtain ⟨i, hi⟩ := hr
      rw [directSum_mixed T T' y (i := i) (k := k) (Sum.not_isRight.mp hi) (Sum.not_isLeft.mp hk)]
      refine (sumCoeff_mixed T T' y ?_ ?_).symm
      · rintro x rfl
        simp at hk
      · rintro x rfl
        simp at hi

/-- On at least one party, direct sum of tables is the sum of classes. -/
theorem tableClass_directSum [Nonempty J] {V V' : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (V' j)]
    (T : Table R V) (T' : Table R V') : tableClass (directSum T T') = tableClass T + tableClass T' := by
  rw [tableClass, tableClass, tableClass, ← ofRaw_add]
  congr 1
  simp only [tableRaw, Raw.add, directSum_eq_sumCoeff]
  rfl

/-- The unit table is the one of the semiring. -/
theorem tableClass_unitTable : tableClass (unitTable (R := R) (J := J)) = 1 := rfl

/-- The zero table is the zero of the semiring. -/
theorem tableClass_zero [Nonempty J] {V : J → Type} [∀ j, Fintype (V j)] : tableClass (0 : Table R V) = 0 :=
  (ofRaw_eq_zero_iff _).mpr rfl

/-- The label of `q` values shared by all parties is OpenAI's diagonal with `q` labels. -/
theorem tableRaw_sharedLabel_univ [DecidableEq J] [Nonempty J] (q : ℕ) [NeZero q] :
    tableRaw (sharedLabel (R := R) (univ : Finset J) q) = Raw.diagonal J R (Fin q) := by
  simp only [tableRaw, Raw.diagonal, Raw.mk.injEq, heq_eq_eq, true_and]
  funext v
  simp only [sharedLabel, mem_univ, forall_const, not_true_eq_false, IsEmpty.forall_iff, and_true]
  obtain ⟨j₀⟩ := ‹Nonempty J›
  by_cases h : ∀ i j, v i = v j
  · rw [ite_eq_left h, Finset.sum_eq_single (v j₀)]
    · rw [ite_eq_left (funext fun i => h i j₀)]
    · intro a _ ha
      rw [ite_eq_right]
      intro hv
      exact ha (by rw [hv])
    · simp
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [ite_eq_right]
    rintro rfl
    exact h fun _ _ => rfl

/-- The label of `q` values shared by all parties is the natural number `q` of the semiring. -/
theorem tableClass_sharedLabel_univ [DecidableEq J] [Nonempty J] (q : ℕ) [NeZero q] :
    tableClass (sharedLabel (R := R) (univ : Finset J) q) = (q : TensorClass.{0} J R) := by
  rw [tableClass, tableRaw_sharedLabel_univ, ofRaw_diagonal_fin_eq_natCast]

end Classes

/-- A **spectral point** of the tables over the parties `J` (Strassen): a point of the asymptotic spectrum of the
semiring of table classes, that is a semiring homomorphism to `ℝ≥0` that restriction cannot increase. -/
abbrev SpectralPoint (R : Type*) [CommSemiring R] (J : Type) [Fintype J] [Nonempty J] : Type _ :=
  normalizedSpectrum (fun a b : TensorClass.{0} J R => a ≤ b)

namespace SpectralPoint

variable {R : Type*} [CommSemiring R] {J : Type} [Fintype J] [Nonempty J] (F : SpectralPoint R J)

/-- The value of a table at a spectral point. -/
def value {V : J → Type} [∀ j, Fintype (V j)] (T : Table R V) : ℝ≥0 := F.1 (tableClass T)

/-- A table whose class lies below another's is valued at most as much. -/
theorem value_le_of_tableClass_le {V W : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)] {T : Table R W}
    {T' : Table R V} (h : tableClass T ≤ tableClass T') : F.value T ≤ F.value T' :=
  F.2.2.2.2.2 _ _ h

/-- Independent composition multiplies values. -/
theorem tensor_eq {V V' : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (V' j)] (T : Table R V)
    (T' : Table R V') : F.value (tensor T T') = F.value T * F.value T' := by
  rw [value, tableClass_tensor]
  exact F.2.2.2.2.1 _ _

/-- Tagged alternatives add values. -/
theorem directSum_eq {V V' : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (V' j)] (T : Table R V)
    (T' : Table R V') : F.value (directSum T T') = F.value T + F.value T' := by
  rw [value, tableClass_directSum]
  exact F.2.2.2.1 _ _

/-- The unit table is valued `1`. -/
theorem unit_eq : F.value (unitTable (R := R) (J := J)) = 1 := by
  rw [value, tableClass_unitTable]
  exact F.2.2.1

/-- The zero table is valued `0`. -/
theorem zero_eq {V : J → Type} [∀ j, Fintype (V j)] : F.value (0 : Table R V) = 0 := by
  rw [value, tableClass_zero]
  exact F.2.1

variable [DecidableEq J]

/-- Local maps cannot increase the value. -/
theorem restrict_le {V W : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)] (M : ∀ j, W j → V j → R)
    (T : Table R V) : F.value (restrict M T) ≤ F.value T :=
  F.value_le_of_tableClass_le (tableClass_le_iff.mpr ⟨M, rfl⟩)

/-- A restriction is valued at most the table it restricts. -/
theorem value_le_of_restricts {V W : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)] {T : Table R W}
    {T' : Table R V} (h : Restricts T T') : F.value T ≤ F.value T' :=
  F.value_le_of_tableClass_le (tableClass_le_iff.mpr h)

/-- A restriction of a tensor product is valued at most the product of the two values. -/
theorem value_le_mul_of_restricts_tensor {V V' W : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (V' j)]
    [∀ j, Fintype (W j)] {T : Table R W} {T₁ : Table R V} {T₂ : Table R V'} (h : Restricts T (tensor T₁ T₂)) :
    F.value T ≤ F.value T₁ * F.value T₂ :=
  (F.value_le_of_restricts h).trans_eq (F.tensor_eq T₁ T₂)

/-- The label of `q` values shared by all parties is valued `q` at every spectral point. -/
theorem value_sharedLabel_univ (q : ℕ) [NeZero q] : F.value (sharedLabel (R := R) (univ : Finset J) q) = q := by
  rw [value, tableClass_sharedLabel_univ]
  exact map_natCast (normalizedSpectrum.toRingHom F) q

/-- **A valuation of tables with the five laws is a spectral point.** Local maps that cannot increase it make it
constant on classes; additivity on direct sums, multiplicativity on tensor products and the values on the zero and
unit tables make it a semiring homomorphism. -/
noncomputable def ofValuation (value : ∀ {V : J → Type} [∀ j, Fintype (V j)], Table R V → ℝ≥0)
    (restrict_le : ∀ {V W : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)] (M : ∀ j, W j → V j → R)
      (T : Table R V), value (restrict M T) ≤ value T)
    (tensor_eq : ∀ {V V' : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (V' j)] (T : Table R V)
      (T' : Table R V'), value (tensor T T') = value T * value T')
    (directSum_eq : ∀ {V V' : J → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (V' j)] (T : Table R V)
      (T' : Table R V'), value (directSum T T') = value T + value T')
    (unit_eq : value (unitTable (R := R) (J := J)) = 1)
    (zero_eq : ∀ {V : J → Type} [∀ j, Fintype (V j)], value (0 : Table R V) = 0) : SpectralPoint R J :=
  have mono : ∀ X Y : Raw.{0} J R, X.Restricts Y → value X.coeff ≤ value Y.coeff := fun X Y h => by
    obtain ⟨M, hM⟩ := tableClass_le_iff.mp (show tableClass X.coeff ≤ tableClass Y.coeff from h)
    rw [hM]
    exact restrict_le M Y.coeff
  ⟨Quotient.lift (fun X : Raw.{0} J R => value X.coeff) fun X Y h => le_antisymm (mono X Y h.1) (mono Y X h.2),
    zero_eq, unit_eq,
    fun x y => Quotient.inductionOn₂ x y fun X Y => by
      change value (sumCoeff X.coeff Y.coeff) = value X.coeff + value Y.coeff
      rw [← directSum_eq_sumCoeff]
      exact directSum_eq X.coeff Y.coeff,
    fun x y => Quotient.inductionOn₂ x y fun X Y => tensor_eq X.coeff Y.coeff,
    fun x y => Quotient.inductionOn₂ x y fun X Y h => mono X Y h⟩

/-- The point built from a valuation reads the valuation back. -/
@[simp] theorem value_ofValuation {value : ∀ {V : J → Type} [∀ j, Fintype (V j)], Table R V → ℝ≥0}
    {restrict_le tensor_eq directSum_eq unit_eq zero_eq} {V : J → Type} [∀ j, Fintype (V j)] (T : Table R V) :
    (ofValuation value restrict_le tensor_eq directSum_eq unit_eq zero_eq).value T = value T := rfl

end SpectralPoint

end Mettapedia.Algebra.AsymptoticSpectrum
