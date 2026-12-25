module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases

/-!
# Affine models of laws 1486 and 2126

Law 1486 of the Equational Theories Project is `x = (y ◇ x) ◇ (x ◇ (z ◇ z))`; law 2126,
`x = ((z ◇ z) ◇ x) ◇ (x ◇ y)`, is its mirror image. This file determines their affine models and
shows that no affine model refutes any of 78 given implications from one of these laws (`goals`).

1. If elements `α` and `β` of a ring `R` satisfy `α² = 0`, `αβ + βα = 1` and `β²(α + β) = 0`, then
   `β² = 0`, and there is exactly one ring homomorphism `M₂(ℤ) → R` with `E₁₂ ↦ α` and `E₂₁ ↦ β`.
2. On an abelian group `A` the operation `x ◇ y = α x + β y + γ` satisfies law 1486 if and only if
   `α² = 0`, `αβ + βα = 1`, `β² = 0` and `(1 + α + β) γ = 0`. Then `A` is isomorphic to `V × V` with
   `α (v₁, v₂) = (v₂, 0)`, `β (v₁, v₂) = (0, v₁)` and `γ = (t, -t)`. For law 2126 exchange `α` and
   `β`.
3. The coefficients of a term in an affine model are computed by a recursion in `M₂(ℤ)`. So each
   implication can be checked by computation, and all 78 hold in every affine model
   (`goals_hold_in_every_affine_model`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Law1486AffineModels

/-! ## 1. A presentation of the ring `M₂(ℤ)` -/

/-- Construct a `2 × 2` integer matrix from its four entries. -/
def mkMat (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

/-- Standard matrix unit `E₁₂` in `M₂(ℤ)`. -/
def E12 : Matrix (Fin 2) (Fin 2) ℤ := mkMat 0 1 0 0

/-- Standard matrix unit `E₂₁` in `M₂(ℤ)`. -/
def E21 : Matrix (Fin 2) (Fin 2) ℤ := mkMat 0 0 1 0

/-- The defining ring relations of an affine model of law 1486. -/
structure Law1486RingRel {R : Type*} [Ring R] (α β : R) : Prop where
  alpha_sq : α * α = 0
  anticomm : α * β + β * α = 1
  beta_sq_sum : β * β * (α + β) = 0

/-- The defining ring relations of an affine model of dual law 2126. -/
structure Law2126RingRel {R : Type*} [Ring R] (α β : R) : Prop where
  beta_sq : β * β = 0
  anticomm : α * β + β * α = 1
  alpha_sq_sum : α * α * (α + β) = 0

theorem Law2126RingRel.toLaw1486 {R : Type*} [Ring R] {α β : R} (h : Law2126RingRel α β) :
    Law1486RingRel β α where
  alpha_sq := h.beta_sq
  anticomm := by rw [add_comm]; exact h.anticomm
  beta_sq_sum := by rw [add_comm]; exact h.alpha_sq_sum

theorem Law1486RingRel.toLaw2126 {R : Type*} [Ring R] {α β : R} (h : Law1486RingRel α β) :
    Law2126RingRel β α where
  beta_sq := h.alpha_sq
  anticomm := by rw [add_comm]; exact h.anticomm
  alpha_sq_sum := by rw [add_comm]; exact h.beta_sq_sum

/-- Converse: `E₁₂` and `E₂₁` in `M₂(ℤ)` satisfy the law-1486 ring relations. -/
theorem E12_E21_rel : Law1486RingRel E12 E21 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [E12, E21, mkMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Converse for dual law 2126: `E₂₁` and `E₁₂` satisfy `Law2126RingRel`. -/
theorem E21_E12_rel : Law2126RingRel E21 E12 := E12_E21_rel.toLaw2126

section RingCollapse

variable {R : Type*} [Ring R] {α β : R}

/-- `c = β²` commutes with `α` in any ring satisfying `αβ + βα = 1`. -/
theorem beta_sq_comm_alpha (h : α * β + β * α = 1) : β * β * α = α * (β * β) := by
  have hL : β * (α * β + β * α) = β := by rw [h, mul_one]
  have hR : (α * β + β * α) * β = β := by rw [h, one_mul]
  have h1 : β * α * β + β * β * α = β := by simpa [mul_add, mul_assoc] using hL
  have h2 : α * (β * β) + β * α * β = β := by simpa [add_mul, mul_assoc] using hR
  have h3 : β * α * β + β * β * α = β * α * β + α * (β * β) := by
    rw [h1, add_comm (β * α * β), h2]
  exact add_left_cancel h3

/-- Core algebraic collapse: `α² = 0`, `αβ + βα = 1`, and `β²(α + β) = 0` force `β² = 0`. -/
theorem Law1486RingRel.beta_sq_zero (h : Law1486RingRel α β) : β * β = 0 := by
  have hcomm : β * β * α = α * (β * β) := beta_sq_comm_alpha h.anticomm
  have h1 : β * β * α * β = 0 := by
    have hL : α * (β * β * (α + β)) = 0 := by rw [h.beta_sq_sum, mul_zero]
    have hL' : α * (β * β * α) + α * (β * β * β) = 0 := by simpa [mul_add] using hL
    have hz : α * (β * β * α) = 0 := by rw [hcomm, ← mul_assoc, h.alpha_sq, zero_mul]
    rw [hz, zero_add] at hL'
    calc β * β * α * β = α * (β * β) * β := by rw [hcomm]
      _ = α * (β * β * β) := by simp only [mul_assoc]
      _ = 0 := hL'
  have h2 : β * β * β * α = 0 := by
    have hR : β * β * (α + β) * α = 0 := by rw [h.beta_sq_sum, zero_mul]
    have hR' : β * β * α * α + β * β * β * α = 0 := by
      simpa [mul_add, add_mul, mul_assoc] using hR
    have hz : β * β * α * α = 0 := by rw [mul_assoc, h.alpha_sq, mul_zero]
    rwa [hz, zero_add] at hR'
  calc β * β = β * β * 1 := (mul_one _).symm
    _ = β * β * (α * β + β * α) := by rw [h.anticomm]
    _ = β * β * α * β + β * β * β * α := by simp only [mul_add, mul_assoc]
    _ = 0 := by rw [h1, h2, add_zero]

theorem Law2126RingRel.alpha_sq_zero (h : Law2126RingRel α β) : α * α = 0 :=
  h.toLaw1486.beta_sq_zero

/-! ### Complete `M₂(ℤ)` Matrix-Unit Multiplication Table -/

theorem Law1486RingRel.e11_mul_e11 (h : Law1486RingRel α β) : (α * β) * (α * β) = α * β := by
  have h1 : α * (β * α) = α := by
    have := congrArg (fun x => α * x) h.anticomm
    simp only [mul_add, mul_one, ← mul_assoc, h.alpha_sq, zero_mul, zero_add] at this
    simpa [mul_assoc] using this
  calc (α * β) * (α * β) = (α * (β * α)) * β := by simp only [mul_assoc]
    _ = α * β := by rw [h1]

theorem Law1486RingRel.e22_mul_e22 (h : Law1486RingRel α β) : (β * α) * (β * α) = β * α := by
  have h1 : β * (α * β) = β := by
    have := congrArg (fun x => β * x) h.anticomm
    simp only [mul_add, mul_one, ← mul_assoc, h.beta_sq_zero, zero_mul, add_zero] at this
    simpa [mul_assoc] using this
  calc (β * α) * (β * α) = (β * (α * β)) * α := by simp only [mul_assoc]
    _ = β * α := by rw [h1]

theorem Law1486RingRel.e11_mul_e22 (h : Law1486RingRel α β) : (α * β) * (β * α) = 0 := by
  calc (α * β) * (β * α) = α * (β * β) * α := by simp only [mul_assoc]
    _ = 0 := by rw [h.beta_sq_zero, mul_zero, zero_mul]

theorem Law1486RingRel.e22_mul_e11 (h : Law1486RingRel α β) : (β * α) * (α * β) = 0 := by
  calc (β * α) * (α * β) = β * (α * α) * β := by simp only [mul_assoc]
    _ = 0 := by rw [h.alpha_sq, mul_zero, zero_mul]

theorem Law1486RingRel.e11_mul_alpha (h : Law1486RingRel α β) : (α * β) * α = α := by
  have := congrArg (fun x => α * x) h.anticomm
  simp only [mul_add, mul_one, ← mul_assoc, h.alpha_sq, zero_mul, zero_add] at this
  exact this

theorem Law1486RingRel.alpha_mul_e22 (h : Law1486RingRel α β) : α * (β * α) = α := by
  rw [← mul_assoc]; exact h.e11_mul_alpha

theorem Law1486RingRel.alpha_mul_e11 (h : Law1486RingRel α β) : α * (α * β) = 0 := by
  rw [← mul_assoc, h.alpha_sq, zero_mul]

theorem Law1486RingRel.e22_mul_alpha (h : Law1486RingRel α β) : (β * α) * α = 0 := by
  rw [mul_assoc, h.alpha_sq, mul_zero]

theorem Law1486RingRel.e22_mul_beta (h : Law1486RingRel α β) : (β * α) * β = β := by
  have := congrArg (fun x => β * x) h.anticomm
  simp only [mul_add, mul_one, ← mul_assoc, h.beta_sq_zero, zero_mul, add_zero] at this
  exact this

theorem Law1486RingRel.beta_mul_e11 (h : Law1486RingRel α β) : β * (α * β) = β := by
  rw [← mul_assoc]; exact h.e22_mul_beta

theorem Law1486RingRel.beta_mul_e22 (h : Law1486RingRel α β) : β * (β * α) = 0 := by
  rw [← mul_assoc, h.beta_sq_zero, zero_mul]

theorem Law1486RingRel.e11_mul_beta (h : Law1486RingRel α β) : (α * β) * β = 0 := by
  rw [mul_assoc, h.beta_sq_zero, mul_zero]

/-- Universal property (existence): canonical ring homomorphism `M₂(ℤ) →+* R` sending
    `E₁₂ ↦ α` and `E₂₁ ↦ β`. -/
def Law1486RingRel.matrixHom (h : Law1486RingRel α β) : Matrix (Fin 2) (Fin 2) ℤ →+* R where
  toFun M :=
    (M 0 0 : R) * (α * β) + (M 0 1 : R) * α + (M 1 0 : R) * β + (M 1 1 : R) * (β * α)
  map_one' := by
    simp [h.anticomm]
  map_zero' := by simp
  map_add' M N := by
    simp only [Matrix.add_apply, Int.cast_add, add_mul]
    abel
  map_mul' M N := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    have hc : ∀ (k : ℤ) (x : R), x * (k : R) = (k : R) * x := fun k x =>
      (Int.cast_commute k x).symm.eq
    simp only [add_mul, mul_add]
    simp only [mul_assoc]
    have pull : ∀ (k₁ k₂ : ℤ) (u v : R),
        (k₁ : R) * (u * ((k₂ : R) * v)) = (k₁ : R) * (k₂ : R) * (u * v) := by
      intro k₁ k₂ u v
      rw [← mul_assoc u (k₂ : R) v, hc k₂ u, mul_assoc (k₂ : R) u v, ← mul_assoc (k₁ : R)]
    have pull2 : ∀ (k₁ k₂ : ℤ) (u₁ u₂ v : R),
        (k₁ : R) * (u₁ * (u₂ * ((k₂ : R) * v))) = (k₁ : R) * (k₂ : R) * ((u₁ * u₂) * v) := by
      intro k₁ k₂ u₁ u₂ v
      rw [← mul_assoc u₂ (k₂ : R) v, hc k₂ u₂, mul_assoc (k₂ : R) u₂ v,
          ← mul_assoc u₁ (k₂ : R) (u₂ * v), hc k₂ u₁, mul_assoc (k₂ : R) u₁ (u₂ * v),
          ← mul_assoc (k₁ : R), mul_assoc u₁ u₂ v]
    simp only [pull, pull2]
    have u11_11 : (α * β) * (α * β) = α * β := h.e11_mul_e11
    have u11_12 : (α * β) * α = α := h.e11_mul_alpha
    have u11_21 : (α * β) * β = 0 := h.e11_mul_beta
    have u11_22 : (α * β) * (β * α) = 0 := h.e11_mul_e22
    have u12_11 : α * (α * β) = 0 := h.alpha_mul_e11
    have u12_12 : α * α = 0 := h.alpha_sq
    have u12_22 : α * (β * α) = α := h.alpha_mul_e22
    have u21_11 : β * (α * β) = β := h.beta_mul_e11
    have u21_21 : β * β = 0 := h.beta_sq_zero
    have u21_22 : β * (β * α) = 0 := h.beta_mul_e22
    have u22_11 : (β * α) * (α * β) = 0 := h.e22_mul_e11
    have u22_12 : (β * α) * α = 0 := h.e22_mul_alpha
    have u22_21 : (β * α) * β = β := h.e22_mul_beta
    have u22_22 : (β * α) * (β * α) = β * α := h.e22_mul_e22
    rw [u11_11, u11_12, u11_21, u11_22, u12_11, u12_12, u12_22,
        u21_11, u21_21, u21_22, u22_11, u22_12, u22_21, u22_22]
    simp only [mul_zero, add_zero, zero_add, mul_assoc]
    abel

theorem Law1486RingRel.matrixHom_E12 (h : Law1486RingRel α β) : h.matrixHom E12 = α := by
  simp [Law1486RingRel.matrixHom, E12, mkMat]

theorem Law1486RingRel.matrixHom_E21 (h : Law1486RingRel α β) : h.matrixHom E21 = β := by
  simp [Law1486RingRel.matrixHom, E21, mkMat]

/-- Every `2 × 2` integer matrix decomposes as an integer linear combination of the four
    matrix units generated by `E₁₂` and `E₂₁`. -/
theorem matrix_decomp (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M = (M 0 0 : Matrix (Fin 2) (Fin 2) ℤ) * (E12 * E21) +
        (M 0 1 : Matrix (Fin 2) (Fin 2) ℤ) * E12 +
        (M 1 0 : Matrix (Fin 2) (Fin 2) ℤ) * E21 +
        (M 1 1 : Matrix (Fin 2) (Fin 2) ℤ) * (E21 * E12) := by
  have hint : ∀ (k : ℤ) (i j : Fin 2),
      (k : Matrix (Fin 2) (Fin 2) ℤ) i j = if i = j then k else 0 := fun k i j => by
    change Matrix.diagonal (fun _ => k) i j = _
    simp [Matrix.diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E12, E21, mkMat, Matrix.mul_apply, Fin.sum_univ_two, hint]

/-- `matrixHom h` is the only ring homomorphism `M₂(ℤ) →+* R` that maps `E₁₂` to `α` and
`E₂₁` to `β`. With `E12_E21_rel` this gives the presentation `ℤ⟨α, β⟩ / (α², αβ + βα - 1, β²(α + β))
≅ M₂(ℤ)`. -/
theorem Law1486RingRel.matrixHom_unique (h : Law1486RingRel α β)
    (ψ : Matrix (Fin 2) (Fin 2) ℤ →+* R) (h12 : ψ E12 = α) (h21 : ψ E21 = β) :
    ψ = h.matrixHom := by
  ext M
  conv_lhs => rw [matrix_decomp M]
  simp only [map_add, map_mul, map_intCast, h12, h21, Law1486RingRel.matrixHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]

/-- Canonical ring homomorphism for dual law 2126, sending `E₂₁ ↦ α` and `E₁₂ ↦ β`. -/
def Law2126RingRel.matrixHom (h : Law2126RingRel α β) : Matrix (Fin 2) (Fin 2) ℤ →+* R :=
  h.toLaw1486.matrixHom

theorem Law2126RingRel.matrixHom_E21 (h : Law2126RingRel α β) : h.matrixHom E21 = α :=
  h.toLaw1486.matrixHom_E21

theorem Law2126RingRel.matrixHom_E12 (h : Law2126RingRel α β) : h.matrixHom E12 = β :=
  h.toLaw1486.matrixHom_E12

end RingCollapse

/-! ## 2. The affine models of laws 1486 and 2126 -/

section AffineModels

variable {A : Type*} [AddCommGroup A]

/-- An affine magma operation `x ◇ y = α x + β y + γ` on an abelian group `A`. -/
def affineOp (α β : AddMonoid.End A) (γ : A) (x y : A) : A := α x + β y + γ

/-- ETP law 1486: `x = (y ◇ x) ◇ (x ◇ (z ◇ z))`. -/
def Satisfies1486 (op : A → A → A) : Prop :=
  ∀ x y z : A, x = op (op y x) (op x (op z z))

/-- Dual ETP law 2126: `x = ((z ◇ z) ◇ x) ◇ (x ◇ y)`. -/
def Satisfies2126 (op : A → A → A) : Prop :=
  ∀ x y z : A, x = op (op (op z z) x) (op x y)

private theorem end_mul_apply {A : Type*} [AddCommGroup A]
    (f g : AddMonoid.End A) (x : A) : (f * g) x = f (g x) := rfl

private theorem end_add_apply {A : Type*} [AddCommGroup A]
    (f g : AddMonoid.End A) (x : A) : (f + g) x = f x + g x := rfl

private theorem end_sub_apply {A : Type*} [AddCommGroup A]
    (f g : AddMonoid.End A) (x : A) : (f - g) x = f x - g x := rfl

private theorem end_one_apply {A : Type*} [AddCommGroup A]
    (x : A) : (1 : AddMonoid.End A) x = x := rfl

private theorem end_intCast_apply {A : Type*} [AddCommGroup A]
    (k : ℤ) (x : A) : ((k : AddMonoid.End A) x) = k • x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      simp only [Int.cast_add, Int.cast_one, end_add_apply, end_one_apply, ih, add_zsmul, one_zsmul]
  | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, end_sub_apply, end_one_apply, ih, sub_zsmul, one_zsmul]
      abel

/-- Explicit expansion of the RHS of law 1486 in an affine magma. -/
theorem affine1486_expand (α β : AddMonoid.End A) (γ x y z : A) :
    affineOp α β γ (affineOp α β γ y x) (affineOp α β γ x (affineOp α β γ z z)) =
      (α * α) y + (α * β + β * α) x + (β * β * (α + β)) z +
      (γ + α γ + β γ + (β * β) γ) := by
  simp only [affineOp, end_mul_apply, end_add_apply, map_add]
  abel

/-- Explicit expansion of the RHS of dual law 2126 in an affine magma. -/
theorem affine2126_expand (α β : AddMonoid.End A) (γ x y z : A) :
    affineOp α β γ (affineOp α β γ (affineOp α β γ z z) x) (affineOp α β γ x y) =
      (α * α * (α + β)) z + (α * β + β * α) x + (β * β) y +
      (γ + α γ + β γ + (α * α) γ) := by
  simp only [affineOp, end_mul_apply, end_add_apply, map_add]
  abel

/-- Exact characterization of affine models of law 1486:
    `x ◇ y = α x + β y + γ` satisfies 1486 iff `(α, β)` satisfy the `M₂(ℤ)` relations
    (including `β² = 0`) and `(1 + α + β) γ = 0`. -/
theorem affine_satisfies1486_iff (α β : AddMonoid.End A) (γ : A) :
    Satisfies1486 (affineOp α β γ) ↔ Law1486RingRel α β ∧ γ + α γ + β γ = 0 := by
  constructor
  · intro h
    have h0 : γ + α γ + β γ + (β * β) γ = 0 := by
      have := h 0 0 0
      rw [affine1486_expand] at this
      simpa using this.symm
    have hxy : ∀ x y z : A,
        (α * α) y + (α * β + β * α) x + (β * β * (α + β)) z = x := by
      intro x y z
      have := (h x y z).symm
      rw [affine1486_expand, h0, add_zero] at this
      exact this
    have hrel : Law1486RingRel α β := by
      refine ⟨?_, ?_, ?_⟩
      · ext y
        have := hxy 0 y 0
        simpa using this
      · ext x
        have := hxy x 0 0
        simpa using this
      · ext z
        have := hxy 0 0 z
        simpa using this
    refine ⟨hrel, ?_⟩
    have hb2 : (β * β) γ = 0 := by rw [hrel.beta_sq_zero]; rfl
    rwa [hb2, add_zero] at h0
  · rintro ⟨hrel, hγ⟩ x y z
    rw [affine1486_expand, hrel.alpha_sq, hrel.anticomm, hrel.beta_sq_sum, hrel.beta_sq_zero]
    simp [hγ]

/-- Exact characterization of affine models of dual law 2126:
    `x ◇ y = α x + β y + γ` satisfies 2126 iff `(α, β)` satisfy the dual `M₂(ℤ)` relations
    (including `α² = 0`) and `(1 + α + β) γ = 0`. -/
theorem affine_satisfies2126_iff (α β : AddMonoid.End A) (γ : A) :
    Satisfies2126 (affineOp α β γ) ↔ Law2126RingRel α β ∧ γ + α γ + β γ = 0 := by
  constructor
  · intro h
    have h0 : γ + α γ + β γ + (α * α) γ = 0 := by
      have := h 0 0 0
      rw [affine2126_expand] at this
      simpa using this.symm
    have hxy : ∀ x y z : A,
        (α * α * (α + β)) z + (α * β + β * α) x + (β * β) y = x := by
      intro x y z
      have := (h x y z).symm
      rw [affine2126_expand, h0, add_zero] at this
      exact this
    have hrel : Law2126RingRel α β := by
      refine ⟨?_, ?_, ?_⟩
      · ext y
        have := hxy 0 y 0
        simpa using this
      · ext x
        have := hxy x 0 0
        simpa using this
      · ext z
        have := hxy 0 0 z
        simpa using this
    refine ⟨hrel, ?_⟩
    have ha2 : (α * α) γ = 0 := by rw [hrel.alpha_sq_zero]; rfl
    rwa [ha2, add_zero] at h0
  · rintro ⟨hrel, hγ⟩ x y z
    rw [affine2126_expand, hrel.beta_sq, hrel.anticomm, hrel.alpha_sq_sum, hrel.alpha_sq_zero]
    simp [hγ]

/-- Canonical `M₂(ℤ)`-module structure on every affine model of law 1486. -/
@[instance_reducible]
def affine1486Module {α β : AddMonoid.End A} {γ : A}
    (h : Satisfies1486 (affineOp α β γ)) : Module (Matrix (Fin 2) (Fin 2) ℤ) A :=
  let Φ := ((affine_satisfies1486_iff α β γ).mp h).1.matrixHom
  { smul := fun M x => Φ M x
    one_smul := fun x => by change Φ 1 x = x; rw [map_one]; rfl
    mul_smul := fun M N x => by change Φ (M * N) x = Φ M (Φ N x); rw [map_mul]; rfl
    smul_zero := fun M => map_zero (Φ M)
    smul_add := fun M x y => map_add (Φ M) x y
    add_smul := fun M N x => by change Φ (M + N) x = Φ M x + Φ N x; rw [map_add]; rfl
    zero_smul := fun x => by change Φ 0 x = 0; rw [map_zero]; rfl }

/-- The first coordinate subgroup `V = im(αβ) = { v ∈ A | α(β v) = v }`. -/
def FirstSubgroup (α β : AddMonoid.End A) : AddSubgroup A where
  carrier := { v : A | α (β v) = v }
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change α (β x) = x at hx
    change α (β y) = y at hy
    change α (β (x + y)) = x + y
    rw [map_add, map_add, hx, hy]
  neg_mem' := fun {x} hx => by
    change α (β x) = x at hx
    change α (β (-x)) = -x
    rw [map_neg, map_neg, hx]

/-- Explicit module splitting `A ≃+ V × V` for every affine model of law 1486:
    every `x ∈ A` corresponds to `(α(β x), α x) ∈ V × V` with inverse `(v₁, v₂) ↦ v₁ + β v₂`. -/
def affine1486Split {α β : AddMonoid.End A} {γ : A}
    (h : Satisfies1486 (affineOp α β γ)) :
    A ≃+ FirstSubgroup α β × FirstSubgroup α β := by
  have hrel := ((affine_satisfies1486_iff α β γ).mp h).1
  have haba : ∀ x : A, α (β (α x)) = α x := fun x => by
    have := congrArg (fun f : AddMonoid.End A => f x) hrel.e11_mul_alpha
    simpa [end_mul_apply] using this
  have habab : ∀ x : A, α (β (α (β x))) = α (β x) := fun x => haba (β x)
  have hba2 : ∀ x : A, β (β x) = 0 := fun x => by
    have := congrArg (fun f : AddMonoid.End A => f x) hrel.beta_sq_zero
    simpa [end_mul_apply] using this
  have ha2 : ∀ x : A, α (α x) = 0 := fun x => by
    have := congrArg (fun f : AddMonoid.End A => f x) hrel.alpha_sq
    simpa [end_mul_apply] using this
  have hsum : ∀ x : A, α (β x) + β (α x) = x := fun x => by
    have := congrArg (fun f : AddMonoid.End A => f x) hrel.anticomm
    simpa [end_mul_apply, end_add_apply, end_one_apply] using this
  exact
    { toFun := fun x => (⟨α (β x), habab x⟩, ⟨α x, haba x⟩)
      invFun := fun p => p.1.1 + β p.2.1
      left_inv := fun x => hsum x
      right_inv := fun ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ => by
        apply Prod.ext <;> apply Subtype.ext
        · change α (β (v₁ + β v₂)) = v₁
          rw [map_add, map_add, hba2, map_zero, add_zero, hv₁]
        · change α (v₁ + β v₂) = v₂
          rw [map_add, ← hv₁, ha2, zero_add, hv₂]
      map_add' := fun x y => by
        apply Prod.ext <;> apply Subtype.ext <;> simp [map_add] }

/-- Under `affine1486Split`, `α` acts literally as `E₁₂ : (v₁, v₂) ↦ (v₂, 0)`,
    `β` acts literally as `E₂₁ : (v₁, v₂) ↦ (0, v₁)`, and `γ` has the exact form `(t, -t)`. -/
theorem affine1486Split_actions {α β : AddMonoid.End A} {γ : A}
    (h : Satisfies1486 (affineOp α β γ)) :
    let e := affine1486Split h
    (∀ x : A, e (α x) = ((e x).2, 0)) ∧
    (∀ x : A, e (β x) = (0, (e x).1)) ∧
    (e γ).2 = -(e γ).1 := by
  have ⟨hrel, hγ⟩ := (affine_satisfies1486_iff α β γ).mp h
  have haba : ∀ x : A, α (β (α x)) = α x := fun x => by
    have := congrArg (fun f : AddMonoid.End A => f x) hrel.e11_mul_alpha
    simpa [end_mul_apply] using this
  have hba2 : ∀ x : A, β (β x) = 0 := fun x => by
    have := congrArg (fun f : AddMonoid.End A => f x) hrel.beta_sq_zero
    simpa [end_mul_apply] using this
  have ha2 : ∀ x : A, α (α x) = 0 := fun x => by
    have := congrArg (fun f : AddMonoid.End A => f x) hrel.alpha_sq
    simpa [end_mul_apply] using this
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply Prod.ext <;> apply Subtype.ext
    · change α (β (α x)) = α x; exact haba x
    · change α (α x) = 0; exact ha2 x
  · intro x
    apply Prod.ext <;> apply Subtype.ext
    · change α (β (β x)) = 0; rw [hba2, map_zero]
    · rfl
  · apply Subtype.ext
    change α γ = -(α (β γ))
    have hα : α (γ + α γ + β γ) = 0 := by rw [hγ, map_zero]
    simp only [map_add, ha2, add_zero] at hα
    exact eq_neg_of_add_eq_zero_left hα

end AffineModels

/-! ## 3. The 78 implications hold in all affine models -/

section All78Goals

/-- A 2×2 integer matrix as a structure of four numbers. -/
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def M2.mul (X Y : M2) : M2 :=
  ⟨X.a*Y.a + X.b*Y.c, X.a*Y.b + X.b*Y.d, X.c*Y.a + X.d*Y.c, X.c*Y.b + X.d*Y.d⟩
def M2.add (X Y : M2) : M2 := ⟨X.a+Y.a, X.b+Y.b, X.c+Y.c, X.d+Y.d⟩
def M2.zero : M2 := ⟨0, 0, 0, 0⟩
def M2.one : M2 := ⟨1, 0, 0, 1⟩
def EA : M2 := ⟨0, 1, 0, 0⟩
def EB : M2 := ⟨0, 0, 1, 0⟩

def M2.toMatrix (X : M2) : Matrix (Fin 2) (Fin 2) ℤ := mkMat X.a X.b X.c X.d

theorem M2.toMatrix_zero : M2.zero.toMatrix = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem M2.toMatrix_one : M2.one.toMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem M2.toMatrix_EA : EA.toMatrix = E12 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem M2.toMatrix_EB : EB.toMatrix = E21 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem M2.toMatrix_add (X Y : M2) : (X.add Y).toMatrix = X.toMatrix + Y.toMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem M2.toMatrix_mul (X Y : M2) : (X.mul Y).toMatrix = X.toMatrix * Y.toMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [M2.mul, M2.toMatrix, mkMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Magma terms in four distinct constants `c 0, c 1, c 2, c 3`. -/
inductive T where
  | c : Fin 4 → T
  | m : T → T → T

/-- Evaluate a term in any magma `(A, op)` with four constant interpretations `cs : Fin 4 → A`. -/
def evalTerm {A : Type*} (op : A → A → A) (cs : Fin 4 → A) : T → A
  | .c i => cs i
  | .m s t => op (evalTerm op cs s) (evalTerm op cs t)

/-- Exact 4-constant + shift coefficient matrices of a term. -/
def coef (L R : M2) : T → (M2 × M2 × M2 × M2) × M2
  | .c ⟨0, _⟩ => ((M2.one, M2.zero, M2.zero, M2.zero), M2.zero)
  | .c ⟨1, _⟩ => ((M2.zero, M2.one, M2.zero, M2.zero), M2.zero)
  | .c ⟨2, _⟩ => ((M2.zero, M2.zero, M2.one, M2.zero), M2.zero)
  | .c ⟨3, _⟩ => ((M2.zero, M2.zero, M2.zero, M2.one), M2.zero)
  | .m s t =>
      let ((a1, b1, c1, d1), g1) := coef L R s
      let ((a2, b2, c2, d2), g2) := coef L R t
      (((L.mul a1).add (R.mul a2), (L.mul b1).add (R.mul b2),
        (L.mul c1).add (R.mul c2), (L.mul d1).add (R.mul d2)),
        ((L.mul g1).add (R.mul g2)).add M2.one)

/-- Decidable check that two terms have identical 4-constant coefficients and identical shift
    action on every `γ` satisfying `(1 + α + β) γ = 0`. -/
def sameAffine (L R : M2) (s t : T) : Bool :=
  let (cs, gs) := coef L R s
  let (ct, gt) := coef L R t
  cs == ct && (gs.a - gs.b == gt.a - gt.b) && (gs.c - gs.d == gt.c - gt.d)

/-- Evaluate an `M2` matrix on `γ` when `(1 + α + β) γ = 0` under a ring hom `Φ : M₂(ℤ) →+* End A`
    sending `E₁₂ ↦ u`, `E₂₁ ↦ v` with `γ + u γ + v γ = 0`. -/
theorem eval_shift_reduced {A : Type*} [AddCommGroup A] {u v : AddMonoid.End A}
    (hrel : Law1486RingRel u v) {γ : A} (hγ : γ + u γ + v γ = 0) (Q : M2) :
    hrel.matrixHom Q.toMatrix γ = (Q.a - Q.b) • u (v γ) + (Q.c - Q.d) • v γ := by
  have hu2 : u (u γ) = 0 := by
    have := congrArg (fun f : AddMonoid.End A => f γ) hrel.alpha_sq
    simpa [end_mul_apply] using this
  have hv2 : v (v γ) = 0 := by
    have := congrArg (fun f : AddMonoid.End A => f γ) hrel.beta_sq_zero
    simpa [end_mul_apply] using this
  have huγ : u γ = -(u (v γ)) := by
    have := congrArg u hγ
    simp only [map_add, map_zero, hu2, add_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hvγ : v (u γ) = -(v γ) := by
    have := congrArg v hγ
    simp only [map_add, map_zero, hv2, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  have hcast : ∀ (k : ℤ) (f : AddMonoid.End A) (x : A), ((k : AddMonoid.End A) * f) x = k • f x :=
    fun k f x => end_intCast_apply k (f x)
  change ((Q.a : AddMonoid.End A) * (u * v) + (Q.b : AddMonoid.End A) * u +
          (Q.c : AddMonoid.End A) * v + (Q.d : AddMonoid.End A) * (v * u)) γ = _
  simp only [end_add_apply, hcast, end_mul_apply]
  rw [hvγ, huγ]
  simp only [smul_neg, sub_smul]
  abel

/-- Core semantic evaluation theorem: for any `Φ : M₂(ℤ) →+* AddMonoid.End A` with
    `Φ(L) = α` and `Φ(R) = β`, term evaluation matches the matrix-coefficient recursion. -/
theorem evalTerm_eq_coef {A : Type*} [AddCommGroup A]
    (α β : AddMonoid.End A) (γ : A) (L R : M2)
    (Φ : Matrix (Fin 2) (Fin 2) ℤ →+* AddMonoid.End A)
    (hL : Φ L.toMatrix = α) (hR : Φ R.toMatrix = β)
    (cs : Fin 4 → A) (t : T) :
    let ((p0, p1, p2, p3), q) := coef L R t
    evalTerm (affineOp α β γ) cs t =
      Φ p0.toMatrix (cs 0) + Φ p1.toMatrix (cs 1) +
      Φ p2.toMatrix (cs 2) + Φ p3.toMatrix (cs 3) +
      Φ q.toMatrix γ := by
  induction t with
  | c i =>
      fin_cases i <;>
        simp [coef, evalTerm, M2.toMatrix_zero, M2.toMatrix_one]
  | m s₁ s₂ ih₁ ih₂ =>
      simp only [evalTerm, coef, affineOp]
      rw [ih₁, ih₂]
      simp only [M2.toMatrix_add, M2.toMatrix_mul, M2.toMatrix_one, map_add, map_mul, map_one,
        hL, hR, end_add_apply, end_mul_apply, end_one_apply]
      abel

/-- Soundness of `sameAffine EA EB` for all affine models of law 1486. -/
theorem sameAffine_sound_1486 {A : Type*} [AddCommGroup A]
    (α β : AddMonoid.End A) (γ : A) (h1486 : Satisfies1486 (affineOp α β γ))
    (cs : Fin 4 → A) (s t : T) (hchk : sameAffine EA EB s t = true) :
    evalTerm (affineOp α β γ) cs s = evalTerm (affineOp α β γ) cs t := by
  obtain ⟨hrel, hγ⟩ := (affine_satisfies1486_iff α β γ).mp h1486
  have hΦL : hrel.matrixHom EA.toMatrix = α := by rw [M2.toMatrix_EA, hrel.matrixHom_E12]
  have hΦR : hrel.matrixHom EB.toMatrix = β := by rw [M2.toMatrix_EB, hrel.matrixHom_E21]
  have hs := evalTerm_eq_coef α β γ EA EB hrel.matrixHom hΦL hΦR cs s
  have ht := evalTerm_eq_coef α β γ EA EB hrel.matrixHom hΦL hΦR cs t
  simp only [sameAffine, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hcs, hab⟩, hcd⟩ := hchk
  rcases h1 : coef EA EB s with ⟨⟨p0, p1, p2, p3⟩, qs⟩
  rcases h2 : coef EA EB t with ⟨⟨q0, q1, q2, q3⟩, qt⟩
  rw [h1] at hs hcs hab hcd
  rw [h2] at ht hcs hab hcd
  simp only [Prod.mk.injEq] at hcs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
  rw [hs, ht, eval_shift_reduced hrel hγ qs, eval_shift_reduced hrel hγ qt, hab, hcd]

/-- Soundness of `sameAffine EB EA` for all affine models of dual law 2126. -/
theorem sameAffine_sound_2126 {A : Type*} [AddCommGroup A]
    (α β : AddMonoid.End A) (γ : A) (h2126 : Satisfies2126 (affineOp α β γ))
    (cs : Fin 4 → A) (s t : T) (hchk : sameAffine EB EA s t = true) :
    evalTerm (affineOp α β γ) cs s = evalTerm (affineOp α β γ) cs t := by
  obtain ⟨hrel, hγ⟩ := (affine_satisfies2126_iff α β γ).mp h2126
  have hrel' := hrel.toLaw1486
  have hγ' : γ + β γ + α γ = 0 := by
    calc γ + β γ + α γ = γ + α γ + β γ := by abel
      _ = 0 := hγ
  have hΦL : hrel'.matrixHom EB.toMatrix = α := by rw [M2.toMatrix_EB, hrel'.matrixHom_E21]
  have hΦR : hrel'.matrixHom EA.toMatrix = β := by rw [M2.toMatrix_EA, hrel'.matrixHom_E12]
  have hs := evalTerm_eq_coef α β γ EB EA hrel'.matrixHom hΦL hΦR cs s
  have ht := evalTerm_eq_coef α β γ EB EA hrel'.matrixHom hΦL hΦR cs t
  simp only [sameAffine, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hcs, hab⟩, hcd⟩ := hchk
  rcases h1 : coef EB EA s with ⟨⟨p0, p1, p2, p3⟩, qs⟩
  rcases h2 : coef EB EA t with ⟨⟨q0, q1, q2, q3⟩, qt⟩
  rw [h1] at hs hcs hab hcd
  rw [h2] at ht hcs hab hcd
  simp only [Prod.mk.injEq] at hcs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
  rw [hs, ht, eval_shift_reduced hrel' hγ' qs, eval_shift_reduced hrel' hγ' qt, hab, hcd]

/-- The 78 implications from laws 1486 and 2126. -/
def goals : List (Nat × Nat × T × T) := [
  (1486, 151, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.c 0)))),
  (1486, 152, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.c 1)))),
  (1486, 166, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.c 0)))),
  (1486, 167, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.c 1)))),
  (1486, 168, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.c 2)))),
  (1486, 1427, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.m (.c 0) (.c 1))))),
  (1486, 1428, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 0))))),
  (1486, 1430, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 2))))),
  (1486, 1479, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 0) (.c 1))))),
  (1486, 1480, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 0) (.c 2))))),
  (1486, 1481, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 0))))),
  (1486, 1483, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 2))))),
  (1486, 1484, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 2) (.c 0))))),
  (1486, 1485, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 2) (.c 1))))),
  (1486, 1487, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 2) (.c 3))))),
  (1486, 2035, (.c 0),
    (.m (.m (.m (.c 0) (.c 0)) (.c 0)) (.m (.c 0) (.c 0)))),
  (1486, 2036, (.c 0),
    (.m (.m (.m (.c 0) (.c 0)) (.c 0)) (.m (.c 0) (.c 1)))),
  (1486, 2050, (.c 0),
    (.m (.m (.m (.c 0) (.c 1)) (.c 0)) (.m (.c 0) (.c 0)))),
  (1486, 2051, (.c 0),
    (.m (.m (.m (.c 0) (.c 1)) (.c 0)) (.m (.c 0) (.c 1)))),
  (1486, 2052, (.c 0),
    (.m (.m (.m (.c 0) (.c 1)) (.c 0)) (.m (.c 0) (.c 2)))),
  (1486, 2087, (.c 0),
    (.m (.m (.m (.c 1) (.c 0)) (.c 0)) (.m (.c 0) (.c 0)))),
  (1486, 2088, (.c 0),
    (.m (.m (.m (.c 1) (.c 0)) (.c 0)) (.m (.c 0) (.c 1)))),
  (1486, 2089, (.c 0),
    (.m (.m (.m (.c 1) (.c 0)) (.c 0)) (.m (.c 0) (.c 2)))),
  (1486, 2124, (.c 0),
    (.m (.m (.m (.c 1) (.c 1)) (.c 0)) (.m (.c 0) (.c 0)))),
  (1486, 2125, (.c 0),
    (.m (.m (.m (.c 1) (.c 1)) (.c 0)) (.m (.c 0) (.c 1)))),
  (1486, 2126, (.c 0),
    (.m (.m (.m (.c 1) (.c 1)) (.c 0)) (.m (.c 0) (.c 2)))),
  (1486, 2161, (.c 0),
    (.m (.m (.m (.c 1) (.c 2)) (.c 0)) (.m (.c 0) (.c 0)))),
  (1486, 2162, (.c 0),
    (.m (.m (.m (.c 1) (.c 2)) (.c 0)) (.m (.c 0) (.c 1)))),
  (1486, 2163, (.c 0),
    (.m (.m (.m (.c 1) (.c 2)) (.c 0)) (.m (.c 0) (.c 2)))),
  (1486, 2164, (.c 0),
    (.m (.m (.m (.c 1) (.c 2)) (.c 0)) (.m (.c 0) (.c 3)))),
  (1486, 3457, (.m (.c 0) (.c 0)),
    (.m (.c 0) (.m (.m (.c 0) (.c 0)) (.c 1)))),
  (1486, 3511, (.m (.c 0) (.c 1)),
    (.m (.c 0) (.m (.m (.c 0) (.c 1)) (.c 0)))),
  (1486, 3512, (.m (.c 0) (.c 1)),
    (.m (.c 0) (.m (.m (.c 0) (.c 1)) (.c 1)))),
  (1486, 3513, (.m (.c 0) (.c 1)),
    (.m (.c 0) (.m (.m (.c 0) (.c 1)) (.c 2)))),
  (1486, 3862, (.m (.c 0) (.c 0)),
    (.m (.m (.c 0) (.m (.c 0) (.c 0))) (.c 0))),
  (1486, 3877, (.m (.c 0) (.c 0)),
    (.m (.m (.c 1) (.m (.c 0) (.c 0))) (.c 0))),
  (1486, 3918, (.m (.c 0) (.c 1)),
    (.m (.m (.c 0) (.m (.c 0) (.c 1))) (.c 1))),
  (1486, 3955, (.m (.c 0) (.c 1)),
    (.m (.m (.c 1) (.m (.c 0) (.c 1))) (.c 1))),
  (1486, 3993, (.m (.c 0) (.c 1)),
    (.m (.m (.c 2) (.m (.c 0) (.c 1))) (.c 1))),
  (2126, 151, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.c 0)))),
  (2126, 152, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.c 1)))),
  (2126, 166, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.c 0)))),
  (2126, 167, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.c 1)))),
  (2126, 168, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.c 2)))),
  (2126, 1426, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.m (.c 0) (.c 0))))),
  (2126, 1427, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.m (.c 0) (.c 1))))),
  (2126, 1428, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 0))))),
  (2126, 1429, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 1))))),
  (2126, 1430, (.c 0),
    (.m (.m (.c 0) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 2))))),
  (2126, 1478, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 0) (.c 0))))),
  (2126, 1479, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 0) (.c 1))))),
  (2126, 1480, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 0) (.c 2))))),
  (2126, 1481, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 0))))),
  (2126, 1482, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 1))))),
  (2126, 1483, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 1) (.c 2))))),
  (2126, 1484, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 2) (.c 0))))),
  (2126, 1485, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 2) (.c 1))))),
  (2126, 1486, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 2) (.c 2))))),
  (2126, 1487, (.c 0),
    (.m (.m (.c 1) (.c 0)) (.m (.c 0) (.m (.c 2) (.c 3))))),
  (2126, 2050, (.c 0),
    (.m (.m (.m (.c 0) (.c 1)) (.c 0)) (.m (.c 0) (.c 0)))),
  (2126, 2051, (.c 0),
    (.m (.m (.m (.c 0) (.c 1)) (.c 0)) (.m (.c 0) (.c 1)))),
  (2126, 2052, (.c 0),
    (.m (.m (.m (.c 0) (.c 1)) (.c 0)) (.m (.c 0) (.c 2)))),
  (2126, 2087, (.c 0),
    (.m (.m (.m (.c 1) (.c 0)) (.c 0)) (.m (.c 0) (.c 0)))),
  (2126, 2088, (.c 0),
    (.m (.m (.m (.c 1) (.c 0)) (.c 0)) (.m (.c 0) (.c 1)))),
  (2126, 2089, (.c 0),
    (.m (.m (.m (.c 1) (.c 0)) (.c 0)) (.m (.c 0) (.c 2)))),
  (2126, 2161, (.c 0),
    (.m (.m (.m (.c 1) (.c 2)) (.c 0)) (.m (.c 0) (.c 0)))),
  (2126, 2162, (.c 0),
    (.m (.m (.m (.c 1) (.c 2)) (.c 0)) (.m (.c 0) (.c 1)))),
  (2126, 2163, (.c 0),
    (.m (.m (.m (.c 1) (.c 2)) (.c 0)) (.m (.c 0) (.c 2)))),
  (2126, 2164, (.c 0),
    (.m (.m (.m (.c 1) (.c 2)) (.c 0)) (.m (.c 0) (.c 3)))),
  (2126, 3456, (.m (.c 0) (.c 0)),
    (.m (.c 0) (.m (.m (.c 0) (.c 0)) (.c 0)))),
  (2126, 3457, (.m (.c 0) (.c 0)),
    (.m (.c 0) (.m (.m (.c 0) (.c 0)) (.c 1)))),
  (2126, 3511, (.m (.c 0) (.c 1)),
    (.m (.c 0) (.m (.m (.c 0) (.c 1)) (.c 0)))),
  (2126, 3512, (.m (.c 0) (.c 1)),
    (.m (.c 0) (.m (.m (.c 0) (.c 1)) (.c 1)))),
  (2126, 3513, (.m (.c 0) (.c 1)),
    (.m (.c 0) (.m (.m (.c 0) (.c 1)) (.c 2)))),
  (2126, 3877, (.m (.c 0) (.c 0)),
    (.m (.m (.c 1) (.m (.c 0) (.c 0))) (.c 0))),
  (2126, 3918, (.m (.c 0) (.c 1)),
    (.m (.m (.c 0) (.m (.c 0) (.c 1))) (.c 1))),
  (2126, 3955, (.m (.c 0) (.c 1)),
    (.m (.m (.c 1) (.m (.c 0) (.c 1))) (.c 1))),
  (2126, 3993, (.m (.c 0) (.c 1)),
    (.m (.m (.c 2) (.m (.c 0) (.c 1))) (.c 1)))
]

def checkGoal (e : Nat × Nat × T × T) : Bool :=
  (e.1 == 1486 && sameAffine EA EB e.2.2.1 e.2.2.2) ||
  (e.1 == 2126 && sameAffine EB EA e.2.2.1 e.2.2.2)

theorem goals_length : goals.length = 78 := by decide

theorem all_goals_check : goals.all checkGoal = true := by decide +kernel

/-- For each of the 78 implications in `goals`, every abelian group `A`, every affine magma
`x ◇ y = α x + β y + γ` on `A` that satisfies the law (1486 or 2126), and every interpretation `cs :
Fin 4 → A` of the constants, the two terms have the same value. So no affine model refutes one of
them. -/
theorem goals_hold_in_every_affine_model
    (law gid : Nat) (s t : T) (hmem : (law, gid, s, t) ∈ goals)
    {A : Type*} [AddCommGroup A] (α β : AddMonoid.End A) (γ : A) (cs : Fin 4 → A) :
    (law = 1486 → Satisfies1486 (affineOp α β γ) →
      evalTerm (affineOp α β γ) cs s = evalTerm (affineOp α β γ) cs t) ∧
    (law = 2126 → Satisfies2126 (affineOp α β γ) →
      evalTerm (affineOp α β γ) cs s = evalTerm (affineOp α β γ) cs t) := by
  have hchk : checkGoal (law, gid, s, t) = true := List.all_eq_true.mp all_goals_check _ hmem
  constructor
  · rintro rfl hsat
    have hs : sameAffine EA EB s t = true := by simpa [checkGoal] using hchk
    exact sameAffine_sound_1486 α β γ hsat cs s t hs
  · rintro rfl hsat
    have hs : sameAffine EB EA s t = true := by simpa [checkGoal] using hchk
    exact sameAffine_sound_2126 α β γ hsat cs s t hs

end All78Goals

end Mettapedia.UniversalAlgebra.FiniteSeparation.Law1486AffineModels
