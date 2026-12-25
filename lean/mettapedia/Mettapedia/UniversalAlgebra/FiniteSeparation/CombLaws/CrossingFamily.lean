module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.CrossingLaw
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The complete-crossing family `x = x · (y₁ ⋯ y_M)²`: finite separation for every `M`

For `w = x₁ ⋯ x_M x₁ ⋯ x_M` every two chords cross and each residue class mod `M` holds exactly one
chord (`g = M`). The group `G = G_w(N)` embeds into `F^M ⋊ ℤ/2M` (`F` free on `N` letters), where
the generator of `ℤ/2M` shifts coordinate `c` to `c + 1` and sends the last coordinate to the
first through `ι` (inversion of the free generators); `y_h ↦ (e₀(y_h), t)`. The left inverse sends
`e_c(y_h)` to `Z_{h,c} = y₀^c y_h y₀^{-(c+1)}` (these commute across different `c`, by the
relators) and `t` to `y₀`. `F^M` is residually finite with index `2M`, hence so is `G`, and the
result of `CombLaws.ResidualFiniteness` gives the finite separation property for every law of the family (`family_finSep_iff`). `M = 2` is
`CrossingLaw`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.CrossingFamily

open Magma CombLaws.FreeGroups Group
open CombLaws.CrossingLaw (cycHom cycHom_gen eq_gen_pow iota iota_of iota_iota commute_of_gens)

/-- The word `x₁ ⋯ x_M x₁ ⋯ x_M` (`M = m + 1`). -/
def wsq (m : ℕ) : List (Fin (m + 1)) := List.finRange (m + 1) ++ List.finRange (m + 1)

/-! ## Products over ranges -/

theorem prod_range_split {G : Type} [Group G] (f : ℕ → G) (n p : ℕ) (hp : p < n) :
    ((List.range n).map f).prod =
      ((List.range p).map f).prod * f p * ((List.range (n - p - 1)).map fun j => f (p + 1 + j)).prod := by
  obtain ⟨r, rfl⟩ : ∃ r, n = p + 1 + r := ⟨n - p - 1, by omega⟩
  rw [List.range_add, List.range_succ, List.map_append, List.map_append, List.prod_append,
    List.prod_append, List.map_map, show p + 1 + r - p - 1 = r by omega]
  simp [Function.comp_def]

theorem prod_range_const {G : Type} [Group G] (f : ℕ → G) (x : G) (n : ℕ)
    (h : ∀ j < n, f j = x) : ((List.range n).map f).prod = x ^ n := by
  rw [List.map_congr_left (fun j hj => h j (List.mem_range.1 hj)), List.map_const',
    List.length_range, List.prod_replicate]

theorem map_finRange {α : Type} (n : ℕ) (g : Fin n → α) (g' : ℕ → α) (h : ∀ i : Fin n, g i = g' i) :
    (List.finRange n).map g = (List.range n).map g' := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [h]

/-- A product with a single nontrivial factor. -/
theorem prod_ofFn_single {G : Type} [Group G] : ∀ {n : ℕ} (d : Fin n) (x : G),
    (List.ofFn fun c : Fin n => if c = d then x else 1).prod = x
  | 0, d, _ => d.elim0
  | n + 1, d, x => by
      rw [List.ofFn_succ, List.prod_cons]
      by_cases hd : d = 0
      · subst hd
        rw [List.prod_eq_one (by simp [Fin.succ_ne_zero])]
        simp
      · obtain ⟨d', rfl⟩ := Fin.exists_succ_eq.2 hd
        have h0 : ¬ ((0 : Fin (n + 1)) = d'.succ) := (Fin.succ_ne_zero d').symm
        simp only [h0, ↓reduceIte, one_mul, Fin.succ_inj]
        exact prod_ofFn_single d' x

/-- Every element of a finite product is the ordered product of its `mulSingle`s. -/
theorem decompose {H : Type} [Group H] {n : ℕ} (v : Fin n → H) :
    (List.ofFn fun c => Pi.mulSingle c (v c)).prod = v := by
  funext d
  rw [Pi.list_prod_apply, List.map_ofFn]
  have : ((fun f : Fin n → H => f d) ∘ fun c => Pi.mulSingle c (v c)) =
      fun c => if c = d then v d else 1 := by
    funext c
    simp only [Function.comp_apply, Pi.mulSingle_apply]
    by_cases h : c = d
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [this, prod_ofFn_single]

/-- Homomorphisms out of a finite product agree if they agree on every `mulSingle`. -/
theorem pi_hom_ext {H K : Type} [Group H] [Group K] {n : ℕ} {f g : (Fin n → H) →* K}
    (h : ∀ c x, f (Pi.mulSingle c x) = g (Pi.mulSingle c x)) : f = g := by
  ext v
  rw [← decompose v, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  congr 1
  exact List.ofFn_inj.2 (funext fun c => h c (v c))

section Group

variable (m : ℕ) {N : ℕ}

/-- Write a relator through its two halves. -/
theorem rel_halves (a : Fin (m + 1) → Fin N) :
    (((List.finRange (m + 1)).map fun i => (PresentedGroup.of (a i) : G (wsq m) N)).prod) *
      (((List.finRange (m + 1)).map fun i => (PresentedGroup.of (a i) : G (wsq m) N)).prod) = 1 := by
  have := word_rel (n := N) (wsq m) a
  rw [wsq, List.map_append, List.prod_append] at this
  exact this

/-- The same, for a tuple given on `ℕ`. -/
theorem rel_range (a : ℕ → Fin N) :
    (((List.range (m + 1)).map fun j => (PresentedGroup.of (a j) : G (wsq m) N)).prod) *
      (((List.range (m + 1)).map fun j => (PresentedGroup.of (a j) : G (wsq m) N)).prod) = 1 := by
  have := rel_halves m (fun i => a i.val)
  rwa [map_finRange (m + 1) _ (fun j => (PresentedGroup.of (a j) : G (wsq m) N)) (fun i => rfl)]
    at this

variable (hN : 0 < N)

/-- `y₀`. -/
def y0 : G (wsq m) N := PresentedGroup.of ⟨0, hN⟩

/-- `Z_{h,c} = y₀^c y_h y₀^{-(c+1)}`. -/
def Z (h : Fin N) (c : ℕ) : G (wsq m) N :=
  y0 m hN ^ (c : ℤ) * PresentedGroup.of h * y0 m hN ^ (-(c : ℤ) - 1)

theorem Z_succ (h : Fin N) (c : ℕ) : Z m hN h (c + 1) = y0 m hN * Z m hN h c * (y0 m hN)⁻¹ := by
  simp only [Z, Nat.cast_succ]
  group

theorem Z_add (h : Fin N) (c d : ℕ) :
    Z m hN h (c + d) = y0 m hN ^ (c : ℤ) * Z m hN h d * y0 m hN ^ (-(c : ℤ)) := by
  simp only [Z, Nat.cast_add]
  group

theorem Z_conj (h : Fin N) (c : ℕ) :
    Z m hN h c = y0 m hN ^ (c : ℤ) * Z m hN h 0 * y0 m hN ^ (-(c : ℤ)) := by
  simp only [Z, Nat.cast_zero]
  group

theorem Z_zero (h : Fin N) : Z m hN h 0 = PresentedGroup.of h * (y0 m hN)⁻¹ := by
  simp only [Z, Nat.cast_zero]
  group

/-- `y₀^{2M} = 1`. -/
theorem y0_pow : y0 m hN ^ (2 * (m + 1)) = 1 := by
  have := rel_halves m (fun _ => (⟨0, hN⟩ : Fin N))
  rw [List.map_const', List.length_finRange, List.prod_replicate, ← pow_add] at this
  rw [show 2 * (m + 1) = m + 1 + (m + 1) by ring]
  exact this

theorem y0_zpow : y0 m hN ^ (2 * ((m : ℤ) + 1)) = 1 := by
  rw [show (2 * ((m : ℤ) + 1)) = ((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  exact y0_pow m hN

/-- The letter `h` at position `0` only. -/
theorem half_one (h : Fin N) :
    ((List.range (m + 1)).map fun j =>
      (PresentedGroup.of (if j = 0 then h else ⟨0, hN⟩) : G (wsq m) N)).prod =
      PresentedGroup.of h * y0 m hN ^ m := by
  rw [prod_range_split _ (m + 1) 0 (by omega), prod_range_const _ (y0 m hN) (m + 1 - 0 - 1)
    (fun j _ => by simp [y0])]
  simp only [List.range_zero, List.map_nil, List.prod_nil, one_mul, ↓reduceIte,
    show m + 1 - 0 - 1 = m by omega]

/-- `Z_{h,M} = Z_{h,0}⁻¹`. -/
theorem Z_wrap (h : Fin N) : Z m hN h (m + 1) = (Z m hN h 0)⁻¹ := by
  have key := rel_range m (fun j => if j = 0 then h else (⟨0, hN⟩ : Fin N))
  rw [half_one m hN h, ← zpow_natCast] at key
  have h2 := y0_zpow m hN
  have e2 : PresentedGroup.of h =
      (y0 m hN ^ (m : ℤ) * PresentedGroup.of h * y0 m hN ^ (m : ℤ))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← key]
    group
  rw [Z_zero, Z]
  calc y0 m hN ^ ((m + 1 : ℕ) : ℤ) * PresentedGroup.of h * y0 m hN ^ (-((m + 1 : ℕ) : ℤ) - 1)
      = y0 m hN ^ ((m : ℤ) + 1) *
          (y0 m hN ^ (m : ℤ) * PresentedGroup.of h * y0 m hN ^ (m : ℤ))⁻¹ *
          y0 m hN ^ (-((m : ℤ) + 1) - 1) := by rw [← e2]; push_cast; ring_nf
    _ = y0 m hN * (PresentedGroup.of h)⁻¹ * (y0 m hN ^ (2 * ((m : ℤ) + 1)))⁻¹ := by group
    _ = (PresentedGroup.of h * (y0 m hN)⁻¹)⁻¹ := by rw [h2, inv_one, mul_one]; group

/-- Conjugation by `y₀^M` inverts every `Z`. -/
theorem Z_conj_wrap (h : Fin N) (c : ℕ) :
    y0 m hN ^ ((m : ℤ) + 1) * Z m hN h c * y0 m hN ^ (-((m : ℤ) + 1)) = (Z m hN h c)⁻¹ := by
  have e1 := Z_add m hN h (m + 1) c
  have e2 := Z_add m hN h c (m + 1)
  rw [Z_wrap] at e2
  push_cast at e1
  rw [← e1, show m + 1 + c = c + (m + 1) by omega, e2, Z_conj m hN h c]
  group

/-- The letters `h` at `0` and `h'` at `d`. -/
theorem half_two (h h' : Fin N) (d : ℕ) (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    ((List.range (m + 1)).map fun j => (PresentedGroup.of
      (if j = 0 then h else if j = d then h' else ⟨0, hN⟩) : G (wsq m) N)).prod =
      PresentedGroup.of h * (y0 m hN ^ (d - 1) * PresentedGroup.of h' * y0 m hN ^ (m - d)) := by
  rw [prod_range_split _ (m + 1) 0 (by omega)]
  rw [prod_range_split (fun j => (PresentedGroup.of (if 0 + 1 + j = 0 then h else
      if 0 + 1 + j = d then h' else ⟨0, hN⟩) : G (wsq m) N)) (m + 1 - 0 - 1) (d - 1) (by omega)]
  rw [prod_range_const _ (y0 m hN) (d - 1) (fun j hj => by
      have h1 : ¬ (0 + 1 + j = 0) := by omega
      have h2 : ¬ (0 + 1 + j = d) := by omega
      simp only [h1, h2, ↓reduceIte, y0]),
    prod_range_const _ (y0 m hN) (m + 1 - 0 - 1 - (d - 1) - 1) (fun j hj => by
      simp only [y0]
      split_ifs with h1 h2
      · exfalso; omega
      · exfalso; omega
      · rfl)]
  have h3 : 0 + 1 + (d - 1) = d := by omega
  have h4 : ¬ (d = 0) := by omega
  simp only [List.range_zero, List.map_nil, List.prod_nil, one_mul, ↓reduceIte, h3, h4,
    show m + 1 - 0 - 1 - (d - 1) - 1 = m - d by omega]

/-- Commutation of `Z_{h,0}` and `Z_{h',d}` (`1 ≤ d ≤ m`). -/
theorem Z_commute0 (h h' : Fin N) (d : ℕ) (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    Commute (Z m hN h 0) (Z m hN h' d) := by
  have key := rel_range m (fun j => if j = 0 then h else if j = d then h' else (⟨0, hN⟩ : Fin N))
  rw [half_two m hN h h' d hd1 hdm] at key
  have hP : PresentedGroup.of h * (y0 m hN ^ (d - 1) * PresentedGroup.of h' * y0 m hN ^ (m - d)) =
      Z m hN h 0 * Z m hN h' d * y0 m hN ^ ((m : ℤ) + 1) := by
    rw [Z_zero, Z, ← zpow_natCast, ← zpow_natCast, Nat.cast_sub hd1, Nat.cast_sub hdm]
    group
  rw [hP] at key
  have h3 : Z m hN h 0 * Z m hN h' d *
      (y0 m hN ^ ((m : ℤ) + 1) * Z m hN h 0 * y0 m hN ^ (-((m : ℤ) + 1))) *
      (y0 m hN ^ ((m : ℤ) + 1) * Z m hN h' d * y0 m hN ^ (-((m : ℤ) + 1))) *
      y0 m hN ^ (2 * ((m : ℤ) + 1)) = 1 := by
    rw [← key]
    group
  rw [Z_conj_wrap, Z_conj_wrap, y0_zpow, mul_one] at h3
  show Z m hN h 0 * Z m hN h' d = Z m hN h' d * Z m hN h 0
  have := mul_inv_eq_one.1 (show Z m hN h 0 * Z m hN h' d * (Z m hN h' d * Z m hN h 0)⁻¹ = 1 by
    rw [← h3]; group)
  exact this

/-- Commutation of `Z_{h,c}` and `Z_{h',c'}` for `c ≠ c'` in `{0, …, m}`. -/
theorem Z_commute (h h' : Fin N) (c c' : ℕ) (hc : c ≤ m) (hc' : c' ≤ m) (hne : c ≠ c') :
    Commute (Z m hN h c) (Z m hN h' c') := by
  have conj : ∀ (x : ℕ) {a b : G (wsq m) N}, Commute a b →
      Commute (y0 m hN ^ (x : ℤ) * a * y0 m hN ^ (-(x : ℤ)))
        (y0 m hN ^ (x : ℤ) * b * y0 m hN ^ (-(x : ℤ))) := by
    intro x a b hab
    show _ = _
    rw [show y0 m hN ^ (x : ℤ) * a * y0 m hN ^ (-(x : ℤ)) * (y0 m hN ^ (x : ℤ) * b *
        y0 m hN ^ (-(x : ℤ))) = y0 m hN ^ (x : ℤ) * (a * b) * y0 m hN ^ (-(x : ℤ)) by group,
      hab.eq]
    group
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := conj c (Z_commute0 m hN h h' (c' - c) (by omega) (by omega))
    rw [← Z_conj m hN h c, ← Z_add, show c + (c' - c) = c' by omega] at this
    exact this
  · have := conj c' (Z_commute0 m hN h' h (c - c') (by omega) (by omega))
    rw [← Z_conj m hN h' c', ← Z_add, show c' + (c - c') = c by omega] at this
    exact this.symm

end Group

/-! ## The embedding into `F^M ⋊ ℤ/2M` -/

section Embed

variable (m N : ℕ)

/-- `F^M`, `F` free on `N` letters. -/
abbrev V := Fin (m + 1) → FreeGroup (Fin N)

/-- Coordinate `c` moves to `c + 1`; the last coordinate goes to `0` through `ι`. -/
def shFun (v : V m N) : V m N := fun c => if c = 0 then iota N (v (Fin.last m)) else v (c - 1)

def shInv (v : V m N) : V m N := fun c => if c = Fin.last m then iota N (v 0) else v (c + 1)

variable {m} in
theorem add_one_ne_zero' {c : Fin (m + 1)} (hc : c ≠ Fin.last m) : c + 1 ≠ 0 := by
  intro h
  have := Fin.val_add_one c
  rw [ite_eq_right hc, h, Fin.val_zero] at this
  omega

variable {m} in
theorem sub_one_ne_last {c : Fin (m + 1)} (hc : c ≠ 0) : c - 1 ≠ Fin.last m := by
  intro h
  apply hc
  have : c = Fin.last m + 1 := by rw [← h, sub_add_cancel]
  rw [this, Fin.last_add_one]

/-- The shift as an automorphism of `F^M`. -/
def sh : MulAut (V m N) where
  toFun := shFun m N
  invFun := shInv m N
  left_inv v := by
    funext c
    simp only [shFun, shInv]
    by_cases hc : c = Fin.last m
    · subst hc
      simp [iota_iota]
    · simp [hc, add_one_ne_zero' hc]
  right_inv v := by
    funext c
    simp only [shFun, shInv]
    by_cases hc : c = 0
    · subst hc
      simp [iota_iota]
    · simp [hc, sub_one_ne_last hc]
  map_mul' v w := by
    funext c
    simp only [shFun, Pi.mul_apply]
    split_ifs <;> simp [map_mul]

theorem sh_apply (v : V m N) : sh m N v = shFun m N v := rfl

theorem sh_single (c : Fin (m + 1)) (hc : c ≠ Fin.last m) (x : FreeGroup (Fin N)) :
    sh m N (Pi.mulSingle c x) = Pi.mulSingle (c + 1) x := by
  funext d
  rw [sh_apply]
  simp only [shFun, Pi.mulSingle_apply]
  by_cases hd : d = 0
  · subst hd
    have h1 : ¬ ((0 : Fin (m + 1)) = c + 1) := fun h => add_one_ne_zero' hc h.symm
    simp [Ne.symm hc, h1]
  · have h2 : (d - 1 = c) ↔ (d = c + 1) := sub_eq_iff_eq_add
    simp [hd, h2]

theorem sh_single_last (x : FreeGroup (Fin N)) :
    sh m N (Pi.mulSingle (Fin.last m) x) = Pi.mulSingle 0 (iota N x) := by
  funext d
  rw [sh_apply]
  simp only [shFun, Pi.mulSingle_apply]
  by_cases hd : d = 0
  · subst hd
    simp
  · simp [hd, sub_one_ne_last hd]

/-- `idx j = j` as a coordinate (`j ≤ m`). -/
def idx (j : ℕ) : Fin (m + 1) := ⟨j % (m + 1), Nat.mod_lt _ (by omega)⟩

theorem idx_val (c : Fin (m + 1)) : idx m c.val = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)

theorem sh_pow_single0 (x : FreeGroup (Fin N)) :
    ∀ j ≤ m, (sh m N ^ j) (Pi.mulSingle 0 x) = Pi.mulSingle (idx m j) x
  | 0, _ => by simp [idx]
  | j + 1, hj => by
      rw [pow_succ', MulAut.mul_apply, sh_pow_single0 x j (by omega)]
      have hne : idx m j ≠ Fin.last m := by
        intro h
        have := congrArg Fin.val h
        simp [idx, Nat.mod_eq_of_lt (show j < m + 1 by omega)] at this
        omega
      rw [sh_single m N _ hne]
      congr 1
      apply Fin.ext
      rw [Fin.val_add_one, ite_eq_right hne]
      simp [idx, Nat.mod_eq_of_lt (show j < m + 1 by omega), Nat.mod_eq_of_lt (show j + 1 < m + 1 by omega)]

theorem sh_pow_M_single (c : Fin (m + 1)) (x : FreeGroup (Fin N)) :
    (sh m N ^ (m + 1)) (Pi.mulSingle c x) = Pi.mulSingle c (iota N x) := by
  have e1 : Pi.mulSingle c x = (sh m N ^ c.val) (Pi.mulSingle 0 x) := by
    rw [sh_pow_single0 m N x c.val (by omega), idx_val]
  have e2 : (sh m N ^ (m + 1)) (Pi.mulSingle 0 x) = Pi.mulSingle 0 (iota N x) := by
    rw [pow_succ', MulAut.mul_apply, sh_pow_single0 m N x m le_rfl,
      show idx m m = Fin.last m from Fin.ext (by simp [idx]), sh_single_last]
  rw [e1, ← MulAut.mul_apply, pow_mul_comm, MulAut.mul_apply, e2,
    sh_pow_single0 m N _ c.val (by omega), idx_val]

theorem sh_pow_M (v : V m N) : (sh m N ^ (m + 1)) v = fun c => iota N (v c) := by
  conv_lhs => rw [← decompose v]
  rw [map_list_prod, List.map_ofFn]
  have : ((sh m N ^ (m + 1)) ∘ fun c => Pi.mulSingle c (v c)) =
      fun c => Pi.mulSingle c (iota N (v c)) := funext fun c => sh_pow_M_single m N c (v c)
  rw [this, decompose (fun c => iota N (v c))]

theorem sh_order : sh m N ^ (2 * (m + 1)) = 1 := by
  apply MulEquiv.ext
  intro v
  rw [show 2 * (m + 1) = (m + 1) + (m + 1) by ring, pow_add, MulAut.mul_apply, sh_pow_M,
    sh_pow_M]
  funext c
  simp [iota_iota]

/-- `ℤ/2M` acting on `F^M` through the shift. -/
def phi : Multiplicative (ZMod (2 * (m + 1))) →* MulAut (V m N) :=
  cycHom (2 * (m + 1)) (sh m N) (sh_order m N)

/-- The generator of `ℤ/2M`. -/
def tgen : Multiplicative (ZMod (2 * (m + 1))) := Multiplicative.ofAdd 1

theorem phi_gen : phi m N (tgen m) = sh m N := cycHom_gen _ _ _

theorem tgen_order : tgen m ^ (2 * (m + 1)) = 1 := by
  rw [tgen, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]

/-- The group `F^M ⋊ ℤ/2M`. -/
abbrev Hgrp := V m N ⋊[phi m N] Multiplicative (ZMod (2 * (m + 1)))

/-- Images of the generators: `y_h ↦ (e₀(y_h), t)`. -/
def gen (h : Fin N) : Hgrp m N := ⟨Pi.mulSingle 0 (FreeGroup.of h), tgen m⟩

/-- Partial products of generators. -/
theorem gen_prod (a : ℕ → Fin N) : ∀ ℓ ≤ m + 1,
    ((List.range ℓ).map fun j => gen m N (a j)).prod =
      ⟨fun c => if c.val < ℓ then FreeGroup.of (a c.val) else 1, tgen m ^ ℓ⟩
  | 0, _ => by
      apply SemidirectProduct.ext
      · funext c; simp
      · simp
  | ℓ + 1, hℓ => by
      rw [List.range_succ, List.map_append, List.prod_append, gen_prod a ℓ (by omega),
        List.map_singleton, List.prod_singleton]
      apply SemidirectProduct.ext
      · rw [SemidirectProduct.mul_left]
        show (fun c => if c.val < ℓ then FreeGroup.of (a c.val) else 1) *
            (phi m N (tgen m ^ ℓ)) (Pi.mulSingle 0 (FreeGroup.of (a ℓ))) = _
        rw [map_pow, phi_gen, sh_pow_single0 m N _ ℓ (by omega)]
        funext c
        simp only [Pi.mul_apply, Pi.mulSingle_apply]
        have hc : c = idx m ℓ ↔ c.val = ℓ := by
          constructor
          · rintro rfl; simp [idx, Nat.mod_eq_of_lt (show ℓ < m + 1 by omega)]
          · intro h; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt (show ℓ < m + 1 by omega), h]
        by_cases h1 : c.val < ℓ
        · have : ¬ (c = idx m ℓ) := fun h => by rw [hc] at h; omega
          rw [ite_eq_left h1, ite_eq_right this, ite_eq_left (show c.val < ℓ + 1 by omega),
            mul_one]
        · by_cases h2 : c.val = ℓ
          · rw [ite_eq_right h1, ite_eq_left ((hc).2 h2),
              ite_eq_left (show c.val < ℓ + 1 by omega), h2, one_mul]
          · have : ¬ (c = idx m ℓ) := fun h => h2 ((hc).1 h)
            rw [ite_eq_right h1, ite_eq_right this, ite_eq_right (show ¬ (c.val < ℓ + 1) by omega),
              one_mul]
      · rw [SemidirectProduct.mul_right, pow_succ]
        rfl

/-- The embedding `G → F^M ⋊ ℤ/2M`. -/
def embed : G (wsq m) N →* Hgrp m N :=
  PresentedGroup.toGroup (f := gen m N) (by
    rintro _ ⟨a, rfl⟩
    rw [map_list_prod, List.map_map, wsq, List.map_append, List.prod_append]
    have hh : (List.finRange (m + 1)).map (⇑(FreeGroup.lift (gen m N)) ∘ fun i => FreeGroup.of (a i)) =
        (List.range (m + 1)).map fun j => gen m N (a (idx m j)) := by
      apply map_finRange
      intro i
      simp [idx_val]
    rw [hh, gen_prod m N _ (m + 1) le_rfl]
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left]
      show (fun c => if c.val < m + 1 then FreeGroup.of (a (idx m c.val)) else 1) *
          (phi m N (tgen m ^ (m + 1))) (fun c => if c.val < m + 1 then
            FreeGroup.of (a (idx m c.val)) else 1) = 1
      rw [map_pow, phi_gen, sh_pow_M]
      funext c
      have hc : c.val < m + 1 := c.isLt
      simp only [Pi.mul_apply, hc, ↓reduceIte, iota_of, mul_inv_cancel, Pi.one_apply]
    · rw [SemidirectProduct.mul_right, ← pow_add, ← two_mul, tgen_order]
      rfl)

theorem embed_of (h : Fin N) : embed m N (PresentedGroup.of h) = gen m N h :=
  PresentedGroup.toGroup.of _

/-! ### The left inverse -/

variable {N} (hN : 0 < N)

def psi (c : Fin (m + 1)) : FreeGroup (Fin N) →* G (wsq m) N :=
  FreeGroup.lift fun h => Z m hN h c.val

theorem psi_comm : Pairwise fun c c' : Fin (m + 1) => ∀ x y, Commute (psi m hN c x) (psi m hN c' y) :=
  fun c c' hne => commute_of_gens _ _ fun h h' => by
    simp only [psi, FreeGroup.lift_apply_of]
    exact Z_commute m hN h h' c.val c'.val (by omega) (by omega) (fun e => hne (Fin.ext e))

def f1 : V m N →* G (wsq m) N := MonoidHom.noncommPiCoprod (psi m hN) (psi_comm m hN)

def f2 : Multiplicative (ZMod (2 * (m + 1))) →* G (wsq m) N :=
  cycHom (2 * (m + 1)) (y0 m hN) (y0_pow m hN)

theorem f2_gen : f2 m hN (tgen m) = y0 m hN := cycHom_gen _ _ _

theorem f1_single (c : Fin (m + 1)) (x : FreeGroup (Fin N)) :
    f1 m hN (Pi.mulSingle c x) = psi m hN c x :=
  MonoidHom.noncommPiCoprod_mulSingle (psi m hN) c x

theorem f1_sh (v : V m N) : f1 m hN (sh m N v) = y0 m hN * f1 m hN v * (y0 m hN)⁻¹ := by
  have : (f1 m hN).comp (sh m N).toMonoidHom = (MulAut.conj (y0 m hN)).toMonoidHom.comp (f1 m hN) := by
    apply pi_hom_ext
    intro c x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    by_cases hc : c = Fin.last m
    · subst hc
      rw [sh_single_last, f1_single, f1_single]
      have : (psi m hN 0).comp (iota N) =
          (MulAut.conj (y0 m hN)).toMonoidHom.comp (psi m hN (Fin.last m)) := by
        ext h
        simp only [MonoidHom.comp_apply, iota_of, map_inv, psi, FreeGroup.lift_apply_of,
          MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Fin.val_zero, Fin.val_last]
        rw [← Z_succ, Z_wrap]
      exact DFunLike.congr_fun this x
    · rw [sh_single m N c hc, f1_single, f1_single]
      have : psi m hN (c + 1) = (MulAut.conj (y0 m hN)).toMonoidHom.comp (psi m hN c) := by
        ext h
        simp only [MonoidHom.comp_apply, psi, FreeGroup.lift_apply_of, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply]
        rw [Fin.val_add_one, ite_eq_right hc, Z_succ]
      exact DFunLike.congr_fun this x
  exact DFunLike.congr_fun this v

theorem f1_sh_pow : ∀ (k : ℕ) (v : V m N),
    f1 m hN ((sh m N ^ k) v) = y0 m hN ^ k * f1 m hN v * (y0 m hN ^ k)⁻¹
  | 0, v => by simp
  | k + 1, v => by
      rw [pow_succ, MulAut.mul_apply, f1_sh_pow k, f1_sh, pow_succ]
      group

theorem compat (g : Multiplicative (ZMod (2 * (m + 1)))) :
    (f1 m hN).comp (phi m N g).toMonoidHom =
      (MulAut.conj (f2 m hN g)).toMonoidHom.comp (f1 m hN) := by
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  rw [eq_gen_pow g]
  generalize (Multiplicative.toAdd g).val = k
  apply MonoidHom.ext
  intro v
  have ht : Multiplicative.ofAdd (1 : ZMod (2 * (m + 1))) = tgen m := rfl
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [map_pow (phi m N), map_pow (f2 m hN), ht, phi_gen, f2_gen, MulAut.conj_apply]
  exact f1_sh_pow m hN k v

def Psi : Hgrp m N →* G (wsq m) N := SemidirectProduct.lift (f1 m hN) (f2 m hN) (compat m hN)

theorem left_inv : (Psi m hN).comp (embed m N) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro h
  rw [MonoidHom.comp_apply, embed_of, MonoidHom.id_apply]
  show f1 m hN (Pi.mulSingle 0 (FreeGroup.of h)) * f2 m hN (tgen m) = PresentedGroup.of h
  rw [f1_single, f2_gen]
  simp only [psi, FreeGroup.lift_apply_of, Fin.val_zero, Z_zero]
  group

include hN in
theorem embed_injective : Function.Injective (embed m N) :=
  Function.LeftInverse.injective (g := Psi m hN) fun x => DFunLike.congr_fun (left_inv m hN) x

end Embed

/-! ## Residual finiteness and the finite theory -/

theorem pi_rf {ι H : Type} [Finite ι] [Group H] [ResiduallyFinite H] :
    ResiduallyFinite (ι → H) := by
  apply residuallyFinite_of_forall_exists_finite_monoidHom
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv (funext h)
  obtain ⟨K, hK⟩ := exists_finiteIndexNormalSubgroup_notMem (v i) hi
  refine ⟨H ⧸ K.toSubgroup, inferInstance, inferInstance,
    (QuotientGroup.mk' K.toSubgroup).comp (Pi.evalMonoidHom (fun _ => H) i), ?_⟩
  rwa [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, ne_eq, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]

theorem hgrp_rf (m N : ℕ) : ResiduallyFinite (Hgrp m N) := by
  have : ResiduallyFinite (V m N) := pi_rf
  let K := (SemidirectProduct.inl : _ →* Hgrp m N).range
  have hKrf : ResiduallyFinite K := residuallyFinite_of_injective
    (MonoidHom.ofInjective SemidirectProduct.inl_injective).symm.toMonoidHom
    (MonoidHom.ofInjective SemidirectProduct.inl_injective).symm.injective
  have : Finite (Multiplicative (ZMod (2 * (m + 1)))) :=
    Finite.of_equiv (ZMod (2 * (m + 1))) Multiplicative.ofAdd
  have hKfi : K.FiniteIndex := by
    constructor
    rw [show K = SemidirectProduct.rightHom.ker from SemidirectProduct.range_inl_eq_ker_rightHom,
      Subgroup.index_ker]
    exact Nat.card_pos.ne'
  exact residuallyFinite_of_finiteIndex K

theorem trivial_zero {m : ℕ} (g : G (wsq m) 0) : g = 1 := by
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ g
  induction z using FreeGroup.induction_on with
  | one => exact map_one _
  | of x => exact x.elim0
  | inv_of x _ => exact x.elim0
  | mul x y hx hy => rw [map_mul, hx, hy, one_mul]

/-- Every `G_{(x₁⋯x_M)²}(N)` is residually finite. -/
theorem family_resFin (m N : ℕ) : ResFin (G (wsq m) N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro g hg
    exact absurd (trivial_zero g) hg
  · have := hgrp_rf m N
    have : ResiduallyFinite (G (wsq m) N) :=
      residuallyFinite_of_injective (embed m N) (embed_injective m hN)
    exact resFin_of_residuallyFinite _

/-- Every law `x = x · (y₁ ⋯ y_M)²` has the finite separation property. -/
theorem family_finSep_iff (m : ℕ) (s t : MagmaTerm) :
    FinSepM [lawW (wsq m)] s t ↔ ¬ Derives [lawW (wsq m)] s t := by
  have hC := (finite_theory_iff_all_resFin (wsq m) (by simp [wsq])).2 (family_resFin m)
  constructor
  · rintro ⟨M, _, op, hM, γ, hne⟩ hd
    exact hne (sound hd op hM γ)
  · intro hnd
    by_contra hns
    exact hnd (hC s t hns)

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.CrossingFamily
