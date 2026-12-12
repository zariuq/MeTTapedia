module

public import Mettapedia.GSLT.Weighting.QuantumJump
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# The transfer operator of an amplitude-graded step

Over the complex resolution algebra, one step of a graded calculus is a matrix `T` whose
column at a configuration `c` is the superposition of the successors of `c`
(Meredith, *Finding Mind*, Section 14.7.5, Equation (14.2)); configurations index an
orthonormal basis. This module proves what the book's Chapter 39 needs about such matrices.

## Columns and their overlaps

* `overlap T c d = ∑ₒ conj (T o c) · T o d` is the inner product of two columns; it is the
  entry `(Tᴴ T) c d` (`overlap_eq`), and on the diagonal it is the squared norm of the column
  (`overlap_self`).
* `IsometryOn T D`: the images of the configurations in `D` are orthonormal. On the whole
  domain this is `Tᴴ T = 1` (`isometryOn_univ_iff`). It splits into unit columns and pairwise
  orthogonal columns (`isometryOn_iff`), the two halves Section 39.4 separates.
* An isometry on `D` preserves the squared norm of every superposition of `D`
  (`IsometryOn.sqNorm_mulVec`), and an operator that preserves those norms is an isometry on `D`
  (`isometryOn_iff_sqNorm`). Isometries compose (`IsometryOn.mul`), and a square isometry is
  unitary (`mem_unitaryGroup_of_isometry`).

## When unit columns suffice

Unit columns (the completion condition of Proposition 39.2) do not make an operator an
isometry: the columns `(1, 0)` and `(3/5, 4/5)` are unit vectors and not orthogonal
(`unit_columns_not_isometry`). They do when the operator is a contraction:

* **A contraction with unit columns on `D` is an isometry on `D`**
  (`isometryOn_of_contractive`). Contractivity of a clause's matrix is a well-formedness
  condition of the graded calculus, so on contractive terms isometry reduces to the
  completion condition.

## Collisions

* Two configurations **collide** when their images share an outcome (`Collide`). Images that
  do not collide are orthogonal whatever the weights (`overlap_eq_zero_of_not_collide`).
* **Orthogonality is automatic exactly when there is no collision**: for a pattern of
  permitted transitions, every choice of weights with unit columns at `c` and `d` makes the
  two columns orthogonal if and only if `c` and `d` share no permitted outcome
  (`orthogonal_for_all_weights_iff`).
* A configuration whose image is a single outcome (a deterministic step, or a normal form
  under the absorbing convention) is never orthogonal to a configuration that reaches that
  outcome (`overlap_ne_zero_of_single`). Containment of one image in another does not by
  itself force a transition to be forbidden: the two columns of a rotation have the same
  support and are orthogonal (`equal_support_orthogonal`).

## Independent components

`piKronecker M` is the tensor product of a family of component matrices, the operator of
independent components acting on disjoint factors. Overlaps multiply
(`overlap_piKronecker`), so a tensor product of isometries is an isometry
(`IsometryOn.piKronecker`), and with unit columns in each component the converse holds
(`isometry_components_of_piKronecker`). Without unit columns it fails: scaling one component
by `2` and another by `1/2` keeps the product an isometry
(`piKronecker_isometry_without_unit_components`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude

open Matrix
open Mettapedia.GSLT.Weighting (sqNorm)
open scoped ComplexConjugate

variable {ι κ : Type*} [Fintype κ]

/-! ## Overlaps of columns -/

/-- The inner product of the columns of `T` at `c` and at `d`. -/
noncomputable def overlap (T : Matrix κ ι ℂ) (c d : ι) : ℂ := ∑ o, conj (T o c) * T o d

theorem overlap_eq [Fintype ι] (T : Matrix κ ι ℂ) (c d : ι) : overlap T c d = (Tᴴ * T) c d := by
  simp [overlap, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem overlap_self (T : Matrix κ ι ℂ) (c : ι) : overlap T c c = (sqNorm (T.col c) : ℂ) := by
  simp only [overlap, sqNorm, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  rfl

theorem overlap_swap (T : Matrix κ ι ℂ) (c d : ι) : overlap T d c = conj (overlap T c d) := by
  simp only [overlap, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem sqNorm_nonneg' (ψ : κ → ℂ) : 0 ≤ sqNorm ψ :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem sqNorm_eq_zero_iff (ψ : κ → ℂ) : sqNorm ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    have each := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => Complex.normSq_nonneg (ψ o)).mp h
    funext o
    exact Complex.normSq_eq_zero.mp (each o (Finset.mem_univ o))
  · rintro rfl
    simp [sqNorm]

/-- The squared norm of a sum of two vectors. -/
theorem sqNorm_add (u v : κ → ℂ) :
    sqNorm (u + v) = sqNorm u + sqNorm v + 2 * (∑ o, conj (u o) * v o).re := by
  simp only [sqNorm, Pi.add_apply, Complex.normSq_add, Finset.sum_add_distrib, Complex.re_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1
  rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]

theorem sqNorm_smul (t : ℂ) (v : κ → ℂ) : sqNorm (t • v) = Complex.normSq t * sqNorm v := by
  simp [sqNorm, Complex.normSq_mul, Finset.mul_sum]

/-! ## Isometries -/

/-- **`T` is an isometry on `D`**: the images of the configurations in `D` are orthonormal. -/
def IsometryOn [DecidableEq ι] (T : Matrix κ ι ℂ) (D : Finset ι) : Prop :=
  ∀ c ∈ D, ∀ d ∈ D, overlap T c d = if c = d then 1 else 0

/-- On the whole domain, isometry is `Tᴴ T = 1`. -/
theorem isometryOn_univ_iff [Fintype ι] [DecidableEq ι] (T : Matrix κ ι ℂ) :
    IsometryOn T Finset.univ ↔ Tᴴ * T = 1 := by
  constructor
  · intro h
    ext c d
    rw [← overlap_eq, h c (Finset.mem_univ c) d (Finset.mem_univ d), Matrix.one_apply]
  · intro h c _ d _
    rw [overlap_eq, h, Matrix.one_apply]

/-- **Isometry is unit columns and orthogonal columns.** -/
theorem isometryOn_iff [DecidableEq ι] (T : Matrix κ ι ℂ) (D : Finset ι) :
    IsometryOn T D ↔
      (∀ c ∈ D, sqNorm (T.col c) = 1) ∧ ∀ c ∈ D, ∀ d ∈ D, c ≠ d → overlap T c d = 0 := by
  constructor
  · intro h
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_⟩
    · have := h c hc c hc
      rw [ite_eq_left rfl, overlap_self] at this
      exact_mod_cast this
    · rw [h c hc d hd, ite_eq_right hcd]
  · rintro ⟨unit, orth⟩ c hc d hd
    by_cases hcd : c = d
    · subst hcd
      rw [ite_eq_left rfl, overlap_self, unit c hc, Complex.ofReal_one]
    · rw [ite_eq_right hcd, orth c hc d hd hcd]

theorem IsometryOn.mono [DecidableEq ι] {T : Matrix κ ι ℂ} {D E : Finset ι} (h : IsometryOn T D)
    (sub : E ⊆ D) : IsometryOn T E := fun c hc d hd => h c (sub hc) d (sub hd)

/-- The squared norm of an image, as a quadratic form in the overlaps. -/
theorem sqNorm_mulVec [Fintype ι] (T : Matrix κ ι ℂ) (ψ : ι → ℂ) :
    (sqNorm (T *ᵥ ψ) : ℂ) = ∑ c, ∑ d, conj (ψ c) * overlap T c d * ψ d := by
  calc (sqNorm (T *ᵥ ψ) : ℂ) = ∑ o, ∑ c, ∑ d, conj (T o c * ψ c) * (T o d * ψ d) := by
        simp only [sqNorm, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Matrix.mulVec,
          dotProduct, map_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ o, conj (T o c * ψ c) * (T o d * ψ d) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, conj (ψ c) * overlap T c d * ψ d := by
        simp only [overlap, Finset.sum_mul, Finset.mul_sum, map_mul]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun o _ => by ring

/-- **An isometry on `D` preserves the squared norm of every superposition of `D`.** -/
theorem IsometryOn.sqNorm_mulVec [Fintype ι] [DecidableEq ι] {T : Matrix κ ι ℂ} {D : Finset ι}
    (h : IsometryOn T D) {ψ : ι → ℂ} (supp : ∀ c, c ∉ D → ψ c = 0) :
    sqNorm (T *ᵥ ψ) = sqNorm ψ := by
  have inner : ∀ c, ∑ d, conj (ψ c) * overlap T c d * ψ d = conj (ψ c) * ψ c := by
    intro c
    by_cases hc : c ∈ D
    · rw [Finset.sum_eq_single c]
      · rw [h c hc c hc, ite_eq_left rfl, mul_one]
      · intro d _ hdc
        by_cases hd : d ∈ D
        · rw [h c hc d hd, ite_eq_right (Ne.symm hdc), mul_zero, zero_mul]
        · rw [supp d hd, mul_zero]
      · intro absent
        exact absurd (Finset.mem_univ c) absent
    · rw [supp c hc]
      simp
  have whole := Mettapedia.GSLT.Amplitude.sqNorm_mulVec T ψ
  simp only [inner] at whole
  have target : (sqNorm ψ : ℂ) = ∑ c, conj (ψ c) * ψ c := by
    simp only [sqNorm, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  exact_mod_cast whole.trans target.symm

/-- **Isometries compose.** -/
theorem IsometryOn.mul [Fintype ι] [DecidableEq ι] {μ : Type*} [Fintype μ] [DecidableEq κ]
    {A : Matrix μ κ ℂ} {B : Matrix κ ι ℂ} (hA : IsometryOn A Finset.univ)
    (hB : IsometryOn B Finset.univ) : IsometryOn (A * B) Finset.univ := by
  rw [isometryOn_univ_iff] at hA hB ⊢
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]

/-- **A square isometry is unitary.** -/
theorem mem_unitaryGroup_of_isometry [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ}
    (h : IsometryOn T Finset.univ) : T ∈ Matrix.unitaryGroup ι ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr ((isometryOn_univ_iff T).mp h)

/-! ## Contractions -/

/-- **`T` is a contraction on `D`**: it does not increase the squared norm of any
superposition of `D`. -/
def ContractiveOn [Fintype ι] (T : Matrix κ ι ℂ) (D : Finset ι) : Prop :=
  ∀ ψ : ι → ℂ, (∀ c, c ∉ D → ψ c = 0) → sqNorm (T *ᵥ ψ) ≤ sqNorm ψ

theorem IsometryOn.contractiveOn [Fintype ι] [DecidableEq ι] {T : Matrix κ ι ℂ} {D : Finset ι}
    (h : IsometryOn T D) : ContractiveOn T D := fun _ supp => (h.sqNorm_mulVec supp).le

/-- **A contraction with unit columns is an isometry.** If `T` does not increase norms on the
superpositions of `D` and every configuration of `D` has a unit column, the columns of `D` are
orthonormal. -/
theorem isometryOn_of_contractive [Fintype ι] [DecidableEq ι] {T : Matrix κ ι ℂ} {D : Finset ι}
    (contract : ContractiveOn T D) (unit : ∀ c ∈ D, sqNorm (T.col c) = 1) :
    IsometryOn T D := by
  refine (isometryOn_iff T D).mpr ⟨unit, fun c hc d hd hcd => ?_⟩
  set g := overlap T c d with hg
  let ψ : ι → ℂ := Pi.single c 1 + conj g • Pi.single d 1
  have supp : ∀ x, x ∉ D → ψ x = 0 := by
    intro x hx
    have hxc : x ≠ c := fun e => hx (e ▸ hc)
    have hxd : x ≠ d := fun e => hx (e ▸ hd)
    simp [ψ, hxc, hxd]
  have image : T *ᵥ ψ = T.col c + conj g • T.col d := by
    simp only [ψ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  have cross : (∑ o, conj (T.col c o) * (conj g • T.col d) o) = conj g * g := by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
    rw [hg, overlap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have left : sqNorm (T *ᵥ ψ) = 1 + Complex.normSq g + 2 * Complex.normSq g := by
    rw [image, sqNorm_add, sqNorm_smul, unit c hc, unit d hd, cross, Complex.normSq_conj,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, mul_one]
  have right : sqNorm ψ = 1 + Complex.normSq g := by
    have : ψ = Pi.single c 1 + conj g • Pi.single d 1 := rfl
    rw [this, sqNorm_add, sqNorm_smul]
    have hsc : sqNorm (Pi.single c (1 : ℂ)) = 1 := by
      simpa using Mettapedia.GSLT.Weighting.sqNorm_smul_single (1 : ℂ) c
    have zero : (∑ o, conj ((Pi.single c (1 : ℂ) : ι → ℂ) o) *
        (conj g • (Pi.single d (1 : ℂ) : ι → ℂ)) o) = 0 := by
      refine Finset.sum_eq_zero fun o _ => ?_
      by_cases hoc : o = c
      · subst hoc
        simp [hcd]
      · simp [Pi.single_apply, hoc]
    have hsd : sqNorm (Pi.single d (1 : ℂ)) = 1 := by
      simpa using Mettapedia.GSLT.Weighting.sqNorm_smul_single (1 : ℂ) d
    rw [hsc, zero, Complex.zero_re, mul_zero, add_zero, Complex.normSq_conj, hsd, mul_one]
  have le := contract ψ supp
  rw [left, right] at le
  have : Complex.normSq g = 0 := by linarith [Complex.normSq_nonneg g]
  exact Complex.normSq_eq_zero.mp this

/-- **Norm preservation is isometry.** -/
theorem isometryOn_iff_sqNorm [Fintype ι] [DecidableEq ι] (T : Matrix κ ι ℂ) (D : Finset ι) :
    IsometryOn T D ↔ ∀ ψ : ι → ℂ, (∀ c, c ∉ D → ψ c = 0) → sqNorm (T *ᵥ ψ) = sqNorm ψ := by
  refine ⟨fun h _ supp => h.sqNorm_mulVec supp, fun h => ?_⟩
  refine isometryOn_of_contractive (fun ψ supp => (h ψ supp).le) fun c hc => ?_
  have single := h (Pi.single c 1) fun x hx => by
    have : x ≠ c := fun e => hx (e ▸ hc)
    simp [this]
  rw [Matrix.mulVec_single_one] at single
  rw [single]
  simpa using Mettapedia.GSLT.Weighting.sqNorm_smul_single (1 : ℂ) c

/-! ## Collisions -/

/-- **Two configurations collide** under `T` when their images share an outcome. -/
def Collide (T : Matrix κ ι ℂ) (c d : ι) : Prop := ∃ o, T o c ≠ 0 ∧ T o d ≠ 0

/-- Images that do not collide are orthogonal, whatever the weights. -/
theorem overlap_eq_zero_of_not_collide {T : Matrix κ ι ℂ} {c d : ι} (h : ¬ Collide T c d) :
    overlap T c d = 0 := by
  refine Finset.sum_eq_zero fun o _ => ?_
  by_cases hc : T o c = 0
  · simp [hc]
  · have hd : T o d = 0 := by
      by_contra hd
      exact h ⟨o, hc, hd⟩
    simp [hd]

/-- **Orthogonality is automatic exactly when there is no collision.** For a pattern `allowed`
of permitted transitions, every matrix supported on the pattern with unit columns at `c` and
`d` has orthogonal columns there if and only if `c` and `d` share no permitted outcome. -/
theorem orthogonal_for_all_weights_iff [DecidableEq ι] [DecidableEq κ] (allowed : κ → ι → Prop)
    {c d : ι} (hcd : c ≠ d) :
    (∀ T : Matrix κ ι ℂ, (∀ o x, T o x ≠ 0 → allowed o x) → sqNorm (T.col c) = 1 →
        sqNorm (T.col d) = 1 → overlap T c d = 0) ↔
      ¬ ∃ o, allowed o c ∧ allowed o d := by
  constructor
  · rintro h ⟨o, hoc, hod⟩
    let T : Matrix κ ι ℂ := fun o' x => if o' = o ∧ (x = c ∨ x = d) then 1 else 0
    have supported : ∀ o' x, T o' x ≠ 0 → allowed o' x := by
      intro o' x hne
      by_cases hx : o' = o ∧ (x = c ∨ x = d)
      · obtain ⟨rfl, rfl | rfl⟩ := hx
        · exact hoc
        · exact hod
      · exact absurd (ite_eq_right hx) hne
    have colc : T.col c = Pi.single o 1 := by
      funext o'
      show T o' c = (Pi.single o (1 : ℂ) : κ → ℂ) o'
      by_cases ho : o' = o <;> simp [T, ho]
    have cold : T.col d = Pi.single o 1 := by
      funext o'
      show T o' d = (Pi.single o (1 : ℂ) : κ → ℂ) o'
      by_cases ho : o' = o <;> simp [T, ho]
    have unit : sqNorm (Pi.single o (1 : ℂ)) = 1 := by
      simpa using Mettapedia.GSLT.Weighting.sqNorm_smul_single (1 : ℂ) o
    have := h T supported (by rw [colc, unit]) (by rw [cold, unit])
    have ov : overlap T c d = 1 := by
      rw [overlap, Finset.sum_eq_single o]
      · simp [T]
      · intro o' _ ho
        simp [T, ho]
      · intro absent
        exact absurd (Finset.mem_univ o) absent
    rw [ov] at this
    exact one_ne_zero this
  · intro none T supported _ _
    refine overlap_eq_zero_of_not_collide ?_
    rintro ⟨o, hoc, hod⟩
    exact none ⟨o, supported o c hoc, supported o d hod⟩

/-- **A column on a single outcome is never orthogonal to a column that reaches it.** -/
theorem overlap_ne_zero_of_single {T : Matrix κ ι ℂ} {c d : ι} {o : κ} [DecidableEq κ]
    (single : ∀ o', o' ≠ o → T o' d = 0) (hd : T o d ≠ 0) (hc : T o c ≠ 0) :
    overlap T d c ≠ 0 := by
  rw [overlap, Finset.sum_eq_single o]
  · exact mul_ne_zero ((map_ne_zero _).mpr hd) hc
  · intro o' _ ho
    rw [single o' ho, map_zero, zero_mul]
  · intro absent
    exact absurd (Finset.mem_univ o) absent

/-- A rotation by the angle with cosine `3/5`: both columns reach both outcomes. -/
noncomputable def rotation : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]

/-- **Containment of images does not force a transition to be forbidden.** The two columns of
`rotation` have the same support, and they are orthonormal. -/
theorem equal_support_orthogonal :
    (∀ o, rotation o 0 ≠ 0 ∧ rotation o 1 ≠ 0) ∧ IsometryOn rotation Finset.univ := by
  refine ⟨fun o => ?_, ?_⟩
  · fin_cases o <;> norm_num [rotation]
  · intro c _ d _
    fin_cases c <;> fin_cases d <;>
      norm_num [overlap, rotation, Fin.sum_univ_two, map_ofNat, map_div₀, map_neg]

/-- A matrix with unit columns `(1, 0)` and `(3/5, 4/5)`. -/
noncomputable def skewUnit : Matrix (Fin 2) (Fin 2) ℂ := !![1, 3 / 5; 0, 4 / 5]

/-- **Unit columns do not make an isometry**: `skewUnit` has unit columns whose overlap is
`3/5`, and it lengthens the superposition `(3/5, 4/5)` to squared norm `985/625`. -/
theorem unit_columns_not_isometry :
    (∀ c, sqNorm (skewUnit.col c) = 1) ∧ overlap skewUnit 0 1 = 3 / 5 ∧
      sqNorm (skewUnit *ᵥ ![3 / 5, 4 / 5]) = 985 / 625 ∧ sqNorm (![3 / 5, 4 / 5] : Fin 2 → ℂ) = 1 := by
  refine ⟨fun c => ?_, ?_, ?_, ?_⟩
  · fin_cases c <;> norm_num [sqNorm, skewUnit, Fin.sum_univ_two, Complex.normSq_apply]
  · norm_num [overlap, skewUnit, Fin.sum_univ_two]
  · norm_num [sqNorm, skewUnit, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.normSq_apply]
  · norm_num [sqNorm, Fin.sum_univ_two, Complex.normSq_apply]

/-- The same matrix is not a contraction, as it must not be by `isometryOn_of_contractive`. -/
theorem skewUnit_not_contractive : ¬ ContractiveOn skewUnit Finset.univ := by
  intro h
  have := h ![3 / 5, 4 / 5] (fun c hc => absurd (Finset.mem_univ c) hc)
  have e := unit_columns_not_isometry.2.2
  rw [e.1, e.2] at this
  norm_num at this

/-! ## Independent components: tensor products -/

section Tensor

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ιs κs : σ → Type*} [∀ i, Fintype (κs i)]

/-- **The tensor product of a family of component matrices**: the operator of independent
components acting on disjoint factors. -/
noncomputable def piKronecker (M : ∀ i, Matrix (κs i) (ιs i) ℂ) :
    Matrix (∀ i, κs i) (∀ i, ιs i) ℂ :=
  fun o c => ∏ i, M i (o i) (c i)

/-- **Overlaps multiply across independent components.** -/
theorem overlap_piKronecker (M : ∀ i, Matrix (κs i) (ιs i) ℂ) (c d : ∀ i, ιs i) :
    overlap (piKronecker M) c d = ∏ i, overlap (M i) (c i) (d i) := by
  simp only [overlap, piKronecker, map_prod, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **A tensor product of isometries is an isometry.** -/
theorem IsometryOn.piKronecker [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)] {M : ∀ i, Matrix (κs i) (ιs i) ℂ}
    (h : ∀ i, IsometryOn (M i) Finset.univ) :
    IsometryOn (Mettapedia.GSLT.Amplitude.piKronecker M) Finset.univ := by
  intro c _ d _
  rw [overlap_piKronecker]
  simp only [fun i => h i (c i) (Finset.mem_univ _) (d i) (Finset.mem_univ _)]
  by_cases hcd : c = d
  · subst hcd
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hcd
    rw [ite_eq_right hcd]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- **With unit columns in each component, the tensor product is an isometry only if every
component is.** -/
theorem isometry_components_of_piKronecker [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    [∀ i, Nonempty (ιs i)]
    {M : ∀ i, Matrix (κs i) (ιs i) ℂ}
    (h : IsometryOn (Mettapedia.GSLT.Amplitude.piKronecker M) Finset.univ)
    (unit : ∀ i x, sqNorm ((M i).col x) = 1) (i : σ) : IsometryOn (M i) Finset.univ := by
  refine (isometryOn_iff _ _).mpr ⟨fun x _ => unit i x, fun x _ y _ hxy => ?_⟩
  let base : ∀ j, ιs j := fun _ => Classical.arbitrary _
  let c := Function.update base i x
  let d := Function.update base i y
  have hcd : c ≠ d := fun e => hxy (by simpa [c, d] using congrFun e i)
  have zero := h c (Finset.mem_univ c) d (Finset.mem_univ d)
  rw [ite_eq_right hcd, overlap_piKronecker, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at zero
  have rest : ∏ j ∈ Finset.univ.erase i, overlap (M j) (c j) (d j) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [c, d, Function.update_of_ne hji, overlap_self, unit j, Complex.ofReal_one]
  rw [rest, mul_one] at zero
  simpa [c, d] using zero

end Tensor

/-- Two components scaled by `2` and by `1/2`: neither has unit columns. -/
noncomputable def scaledPair : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ :=
  ![!![2], !![1 / 2]]

/-- **The per-component condition is not necessary for a tensor product**: scaling one
component by `2` and another by `1/2` leaves the product an isometry, while neither component
has a unit column. -/
theorem piKronecker_isometry_without_unit_components :
    IsometryOn (piKronecker scaledPair) Finset.univ ∧ ∀ i, sqNorm ((scaledPair i).col 0) ≠ 1 := by
  refine ⟨fun c _ d _ => ?_, fun i => ?_⟩
  · have hc : c = d := Subsingleton.elim c d
    subst hc
    rw [ite_eq_left rfl, overlap_piKronecker, Fin.prod_univ_two]
    norm_num [overlap, scaledPair, map_ofNat]
  · fin_cases i <;> norm_num [sqNorm, scaledPair, Complex.normSq_apply]

end Mettapedia.GSLT.Amplitude

end
