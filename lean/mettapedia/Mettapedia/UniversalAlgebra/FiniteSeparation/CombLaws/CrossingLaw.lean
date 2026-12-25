module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.FreeGroups
public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.ResidualFiniteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Tactic.Group

/-!
# A crossing quadratic law: `x = (((x ⋆ y) ⋆ z) ⋆ y) ⋆ z` and finite separation

`w = x y x y` is the simplest quadratic word with crossing chords. Its group
`G = G_w(N) = ⟨y₀, …, y_{N-1} | (y_a y_b)² for all a, b⟩` embeds into `(F × F) ⋊ ℤ/4`
(`F` free on `N` letters; the generator of `ℤ/4` acts by `(u, v) ↦ (ι v, u)`, `ι` inverting the
free generators), via `y_j ↦ ((y_j, 1), t)`; the left inverse sends `(u, v)` to `ψ₀(u) ψ₁(v)` with
`ψ₀(y_j) = y_j y₀⁻¹`, `ψ₁(y_j) = y₀ y_j y₀⁻²` (these commute in `G`, by the relators) and `t` to
`y₀`. `F × F` is residually finite and has index `4`, so `G` is residually finite, and the
result of `CombLaws.ResidualFiniteness` gives: **the finite theory of the law is its equational theory**, on all
identities (`crossing_finSep_iff`). The kernel `F × F` is not virtually free: this is the
crossing case of the theorem on quadratic words.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.CrossingLaw

open Magma CombLaws.FreeGroups Group

/-- The word `x y x y`. -/
def wxy : List (Fin 2) := [0, 1, 0, 1]

/-- A homomorphism from `ℤ/n` sending the generator to `e`, where `eⁿ = 1`. -/
def cycHom {X : Type} [Group X] (n : ℕ) (e : X) (he : e ^ n = 1) :
    Multiplicative (ZMod n) →* X :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift n ⟨zmultiplesHom (Additive X) (Additive.ofMul e), by
      rw [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, he, ofMul_one]⟩)

theorem cycHom_gen {X : Type} [Group X] (n : ℕ) (e : X) (he : e ^ n = 1) :
    cycHom n e he (Multiplicative.ofAdd 1) = e := by
  simp only [cycHom, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd]
  rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) from Int.cast_one.symm, ZMod.lift_coe]
  simp

/-- Every element of `ℤ/n` (`n > 0`) is a power of the generator. -/
theorem eq_gen_pow {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) :
    g = Multiplicative.ofAdd (1 : ZMod n) ^ (Multiplicative.toAdd g).val := by
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

section Group

variable {N : ℕ}

/-- The relators of `G` in usable form. -/
theorem rel (p q : Fin N) :
    (PresentedGroup.of p : G wxy N) * PresentedGroup.of q * PresentedGroup.of p *
      PresentedGroup.of q = 1 := by
  have := word_rel (n := N) wxy ![p, q]
  change (([0, 1, 0, 1] : List (Fin 2)).map fun i =>
    (PresentedGroup.of (![p, q] i) : G wxy N)).prod = 1 at this
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at this
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using this

/-- From the relators: `y_a y₀⁻¹` and `y₀ y_b y₀⁻²` commute. -/
theorem commute_core {X : Type} [Group X] {e ya yb : X} (h1 : ya * yb * ya * yb = 1)
    (h2 : ya * e * ya * e = 1) (h3 : e * yb * e * yb = 1) (h4 : e * e * e * e = 1) :
    Commute (ya * e⁻¹) (e * yb * e⁻¹ * e⁻¹) := by
  have hA : e * ya * e = ya⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa only [mul_assoc] using h2)
  have hB : e * yb * e = yb⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using h3)
  have hAB : ya * yb = yb⁻¹ * ya⁻¹ := by
    rw [← mul_inv_rev]
    exact eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using h1)
  have hE : e * e = e⁻¹ * e⁻¹ := by
    rw [← mul_inv_rev]
    exact eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using h4)
  show ya * e⁻¹ * (e * yb * e⁻¹ * e⁻¹) = e * yb * e⁻¹ * e⁻¹ * (ya * e⁻¹)
  calc ya * e⁻¹ * (e * yb * e⁻¹ * e⁻¹) = ya * yb * (e⁻¹ * e⁻¹) := by group
    _ = yb⁻¹ * ya⁻¹ * (e⁻¹ * e⁻¹) := by rw [hAB]
    _ = (e * yb * e) * (e * ya * e) * (e⁻¹ * e⁻¹) := by rw [hA, hB]
    _ = e * yb * (e * e) * ya * e⁻¹ := by group
    _ = e * yb * (e⁻¹ * e⁻¹) * ya * e⁻¹ := by rw [hE]
    _ = e * yb * e⁻¹ * e⁻¹ * (ya * e⁻¹) := by group

/-- `(y y₀⁻¹)⁻¹ = y₀ (y₀ y y₀⁻²) y₀⁻¹`, from the relators. -/
theorem shift_core {X : Type} [Group X] {e y : X} (h3 : e * y * e * y = 1)
    (h4 : e * e * e * e = 1) :
    (y * e⁻¹)⁻¹ = e * (e * y * e⁻¹ * e⁻¹) * e⁻¹ := by
  have hB : e * y * e = y⁻¹ := eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using h3)
  have h3e : e⁻¹ * e⁻¹ * e⁻¹ = e := by
    have := eq_inv_of_mul_eq_one_left (show e * (e * e * e) = 1 by simpa only [mul_assoc] using h4)
    calc e⁻¹ * e⁻¹ * e⁻¹ = (e * e * e)⁻¹ := by group
      _ = e := this.symm
  calc (y * e⁻¹)⁻¹ = e * y⁻¹ := by group
    _ = e * (e * y * e) := by rw [hB]
    _ = e * e * y * (e⁻¹ * e⁻¹ * e⁻¹) := by rw [h3e]; group
    _ = e * (e * y * e⁻¹ * e⁻¹) * e⁻¹ := by group

/-- `G w 0` is trivial. -/
theorem trivial_zero (g : G wxy 0) : g = 1 := by
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ g
  induction z using FreeGroup.induction_on with
  | one => exact map_one _
  | of x => exact x.elim0
  | inv_of x _ => exact x.elim0
  | mul x y hx hy => rw [map_mul, hx, hy, one_mul]

end Group

/-! ## The embedding into `(F × F) ⋊ ℤ/4` -/

section Embed

variable (N : ℕ)

/-- Inversion of the free generators. -/
def iota : FreeGroup (Fin N) →* FreeGroup (Fin N) := FreeGroup.lift fun j => (FreeGroup.of j)⁻¹

theorem iota_of (j : Fin N) : iota N (FreeGroup.of j) = (FreeGroup.of j)⁻¹ := by
  simp [iota]

theorem iota_iota (u : FreeGroup (Fin N)) : iota N (iota N u) = u := by
  have : (iota N).comp (iota N) = MonoidHom.id _ := by
    ext j
    simp [iota]
  exact DFunLike.congr_fun this u

/-- The shift `(u, v) ↦ (ι v, u)` of `F × F`. -/
def shift : (FreeGroup (Fin N) × FreeGroup (Fin N)) ≃* (FreeGroup (Fin N) × FreeGroup (Fin N)) :=
  MonoidHom.toMulEquiv
    (((iota N).comp (MonoidHom.snd _ _)).prod (MonoidHom.fst _ _))
    ((MonoidHom.snd _ _).prod ((iota N).comp (MonoidHom.fst _ _)))
    (MonoidHom.ext fun x => by simp [iota_iota])
    (MonoidHom.ext fun x => by simp [iota_iota])

theorem shift_apply (u v : FreeGroup (Fin N)) : shift N (u, v) = (iota N v, u) := rfl

theorem shift_pow_four : shift N ^ 4 = 1 := by
  apply MulEquiv.ext
  rintro ⟨u, v⟩
  simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, shift_apply, iota_iota,
    MulAut.one_apply]

/-- `ℤ/4` acting on `F × F` by the shift. -/
def phi : Multiplicative (ZMod 4) →* MulAut (FreeGroup (Fin N) × FreeGroup (Fin N)) :=
  cycHom 4 (shift N) (shift_pow_four N)

/-- The generator of `ℤ/4`. -/
def tgen : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1

theorem phi_gen : phi N tgen = shift N := cycHom_gen 4 (shift N) (shift_pow_four N)

/-- The semidirect product `(F × F) ⋊ ℤ/4`. -/
abbrev Hgrp := (FreeGroup (Fin N) × FreeGroup (Fin N)) ⋊[phi N] Multiplicative (ZMod 4)

/-- Images of the generators. -/
def gen (j : Fin N) : Hgrp N := ⟨(FreeGroup.of j, 1), tgen⟩

theorem gen_mul_gen (a b : Fin N) :
    gen N a * gen N b = ⟨(FreeGroup.of a, FreeGroup.of b), tgen * tgen⟩ := by
  apply SemidirectProduct.ext
  · show (FreeGroup.of a, 1) * (phi N tgen) (FreeGroup.of b, 1) = (FreeGroup.of a, FreeGroup.of b)
    rw [phi_gen, shift_apply, map_one]
    simp
  · rfl

/-- The relators hold for the images. -/
theorem gen_rel (a b : Fin N) : gen N a * (gen N b * (gen N a * gen N b)) = 1 := by
  rw [← mul_assoc, gen_mul_gen]
  apply SemidirectProduct.ext
  · show (FreeGroup.of a, FreeGroup.of b) *
        (phi N (tgen * tgen)) (FreeGroup.of a, FreeGroup.of b) = 1
    rw [map_mul, phi_gen, MulAut.mul_apply, shift_apply, shift_apply, iota_of, iota_of]
    simp
  · show tgen * tgen * (tgen * tgen) = 1
    decide

/-- The embedding `G → (F × F) ⋊ ℤ/4`, `y_j ↦ ((y_j, 1), t)`. -/
def embed : G wxy N →* Hgrp N :=
  PresentedGroup.toGroup (f := gen N) (by
    rintro _ ⟨a, rfl⟩
    rw [map_list_prod, List.map_map, wxy, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    simpa only [Function.comp_apply, FreeGroup.lift_apply_of] using gen_rel N (a 0) (a 1))

theorem embed_of (j : Fin N) : embed N (PresentedGroup.of j) = gen N j :=
  PresentedGroup.toGroup.of _

/-! ### The left inverse -/

variable {N} (hN : 0 < N)

/-- `y₀`. -/
def e0 : G wxy N := PresentedGroup.of ⟨0, hN⟩

theorem e0_four : e0 hN ^ 4 = 1 := by
  have := rel (N := N) ⟨0, hN⟩ ⟨0, hN⟩
  rw [show e0 hN ^ 4 = e0 hN * e0 hN * e0 hN * e0 hN by simp only [pow_succ, pow_zero, one_mul]]
  exact this

def psi0 : FreeGroup (Fin N) →* G wxy N :=
  FreeGroup.lift fun j => PresentedGroup.of j * (e0 hN)⁻¹

def psi1 : FreeGroup (Fin N) →* G wxy N :=
  FreeGroup.lift fun j => e0 hN * PresentedGroup.of j * (e0 hN)⁻¹ * (e0 hN)⁻¹

theorem commute_of_gens {α P : Type} [Group P] (f g : FreeGroup α →* P)
    (h : ∀ a b, Commute (f (FreeGroup.of a)) (g (FreeGroup.of b))) :
    ∀ u v, Commute (f u) (g v) := by
  intro u v
  induction u using FreeGroup.induction_on with
  | one => simp
  | of a =>
      induction v using FreeGroup.induction_on with
      | one => simp
      | of b => exact h a b
      | inv_of b hb => rw [map_inv]; exact hb.inv_right
      | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
  | inv_of a ha => rw [map_inv]; exact ha.inv_left
  | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy

theorem psi_commute : ∀ u v, Commute (psi0 hN u) (psi1 hN v) :=
  commute_of_gens _ _ fun a b => by
    simp only [psi0, psi1, FreeGroup.lift_apply_of]
    exact commute_core (rel a b) (rel a ⟨0, hN⟩) (rel ⟨0, hN⟩ b) (rel ⟨0, hN⟩ ⟨0, hN⟩)

def f1 : FreeGroup (Fin N) × FreeGroup (Fin N) →* G wxy N :=
  MonoidHom.noncommCoprod (psi0 hN) (psi1 hN) (psi_commute hN)

theorem f1_apply (u v : FreeGroup (Fin N)) : f1 hN (u, v) = psi0 hN u * psi1 hN v := rfl

def f2 : Multiplicative (ZMod 4) →* G wxy N := cycHom 4 (e0 hN) (e0_four hN)

theorem f2_gen : f2 hN tgen = e0 hN := cycHom_gen 4 (e0 hN) (e0_four hN)

/-- `f1 ∘ shift = conj(y₀) ∘ f1`. -/
theorem f1_shift (x : FreeGroup (Fin N) × FreeGroup (Fin N)) :
    f1 hN (shift N x) = e0 hN * f1 hN x * (e0 hN)⁻¹ := by
  obtain ⟨u, v⟩ := x
  have h0 : ∀ u, psi1 hN u = e0 hN * psi0 hN u * (e0 hN)⁻¹ := by
    have : psi1 hN = (MulAut.conj (e0 hN)).toMonoidHom.comp (psi0 hN) := by
      ext j
      simp [psi0, psi1, MulAut.conj_apply, mul_assoc]
    intro u
    rw [this]
    simp [MulAut.conj_apply]
  have h1 : ∀ v, psi0 hN (iota N v) = e0 hN * psi1 hN v * (e0 hN)⁻¹ := by
    have : (psi0 hN).comp (iota N) = (MulAut.conj (e0 hN)).toMonoidHom.comp (psi1 hN) := by
      ext j
      simp only [MonoidHom.comp_apply, iota_of, map_inv, psi0, psi1, FreeGroup.lift_apply_of,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact shift_core (rel ⟨0, hN⟩ j) (rel ⟨0, hN⟩ ⟨0, hN⟩)
    intro v
    exact DFunLike.congr_fun this v
  rw [shift_apply, f1_apply, f1_apply, h1 v, h0 u, (psi_commute hN u v).eq]
  group

theorem f1_shift_pow : ∀ (k : ℕ) (x : FreeGroup (Fin N) × FreeGroup (Fin N)),
    f1 hN ((shift N ^ k) x) = e0 hN ^ k * f1 hN x * (e0 hN ^ k)⁻¹
  | 0, x => by simp
  | k + 1, x => by
      rw [pow_succ, MulAut.mul_apply, f1_shift_pow k, f1_shift, pow_succ]
      group

/-- The compatibility condition of `SemidirectProduct.lift`. -/
theorem compat (g : Multiplicative (ZMod 4)) :
    (f1 hN).comp (phi N g).toMonoidHom = (MulAut.conj (f2 hN g)).toMonoidHom.comp (f1 hN) := by
  rw [eq_gen_pow g]
  generalize (Multiplicative.toAdd g).val = k
  apply MonoidHom.ext
  intro x
  have ht : Multiplicative.ofAdd (1 : ZMod 4) = tgen := rfl
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [map_pow (phi N), map_pow (f2 hN), ht, phi_gen, f2_gen, MulAut.conj_apply]
  exact f1_shift_pow hN k x

/-- The left inverse `(F × F) ⋊ ℤ/4 → G`. -/
def Psi : Hgrp N →* G wxy N := SemidirectProduct.lift (f1 hN) (f2 hN) (compat hN)

theorem left_inv : (Psi hN).comp (embed N) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro j
  rw [MonoidHom.comp_apply, embed_of, MonoidHom.id_apply]
  show f1 hN (FreeGroup.of j, 1) * f2 hN tgen = PresentedGroup.of j
  rw [f1_apply, f2_gen, map_one, mul_one]
  simp [psi0]

include hN in
theorem embed_injective : Function.Injective (embed N) :=
  Function.LeftInverse.injective (g := Psi hN) fun x => DFunLike.congr_fun (left_inv hN) x

end Embed

/-! ## Residual finiteness and the finite theory -/

theorem hgrp_rf (N : ℕ) : ResiduallyFinite (Hgrp N) := by
  let K := (SemidirectProduct.inl : _ →* Hgrp N).range
  have hKrf : ResiduallyFinite K := residuallyFinite_of_injective
    (MonoidHom.ofInjective SemidirectProduct.inl_injective).symm.toMonoidHom
    (MonoidHom.ofInjective SemidirectProduct.inl_injective).symm.injective
  have : Finite (Multiplicative (ZMod 4)) := Finite.of_equiv (ZMod 4) Multiplicative.ofAdd
  have hKfi : K.FiniteIndex := by
    constructor
    rw [show K = SemidirectProduct.rightHom.ker from SemidirectProduct.range_inl_eq_ker_rightHom,
      Subgroup.index_ker]
    exact Nat.card_pos.ne'
  exact residuallyFinite_of_finiteIndex K

theorem g_rf {N : ℕ} (hN : 0 < N) : ResiduallyFinite (G wxy N) := by
  have := hgrp_rf N
  exact residuallyFinite_of_injective (embed N) (embed_injective hN)

/-- Every `G_{xyxy}(N)` is residually finite. -/
theorem crossing_resFin (N : ℕ) : ResFin (G wxy N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro g hg
    exact absurd (trivial_zero g) hg
  · have := g_rf hN
    exact resFin_of_residuallyFinite _

/-- The law is `x = (((x ⋆ y) ⋆ z) ⋆ y) ⋆ z`. -/
theorem lawW_wxy :
    lawW wxy = (.var 0, .ap (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 1)) (.var 2)) := rfl

/-- The crossing law has the finite separation property. -/
theorem crossing_finSep_iff (s t : MagmaTerm) :
    FinSepM [lawW wxy] s t ↔ ¬ Derives [lawW wxy] s t := by
  have hC := (finite_theory_iff_all_resFin wxy (by simp [wxy])).2 crossing_resFin
  constructor
  · rintro ⟨M, _, op, hM, γ, hne⟩ hd
    exact hne (sound hd op hM γ)
  · intro hnd
    by_contra hns
    exact hnd (hC s t hns)

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.CrossingLaw
