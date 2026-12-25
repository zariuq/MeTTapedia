module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Classification
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Power words with several blocks

For positive exponents `a₀, …, a_{m-1}` let `w = x₀^{a₀} x₁^{a₁} ⋯ x_{m-1}^{a_{m-1}}`, with length
`S` and `d = gcd(a₀, …, a_{m-1})`. The right-comb law of `w` has the finite separation property: a
finite model separates two terms exactly if the law does not make them equal.

* `multiBlock_injective`: the group `G w N` embeds into `ℤ/S × G (replicate d 0) N`, for every `N`.
* `multiBlock_resFin`: `G w N` is residually finite, because the second factor is a free product of
  copies of `ℤ/d`.
* `multiBlock_finSep_iff`, `multiBlock_mirror_finSep_iff`: the finite separation property for the
  law and its mirror image.
* `cyclic_shift_resFin`: the groups of a word and of its cyclic shifts are isomorphic, so the
  property passes to all shifts.
* `x3y3_not_combCovered`, `x2y2x2_not_combCovered`: the words `x³y³` and `x²y²x²` are not among
  those of `CombLaws.Classification`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.MultiBlockPowers

open Magma CombLaws.Quadratic Magma.MirrorAndRotation Group

/-! ## 1. Multi-block power words and their GCD -/

/-- Multi-block power word `x₀^{a₀} x₁^{a₁} ⋯ x_{m-1}^{a_{m-1}}`. -/
def multiBlockWord (exps : List ℕ) : List (Fin exps.length) :=
  (List.finRange exps.length).flatMap fun i => List.replicate (exps.get i) i

/-- Greatest common divisor of a list of natural numbers. -/
def listGcd : List ℕ → ℕ
  | [] => 0
  | a :: rest => Nat.gcd a (listGcd rest)

theorem listGcd_dvd : ∀ (exps : List ℕ) (i : Fin exps.length), listGcd exps ∣ exps.get i
  | [], i => Fin.elim0 i
  | a :: rest, ⟨0, _⟩ => Nat.gcd_dvd_left a (listGcd rest)
  | a :: rest, ⟨k + 1, hk⟩ =>
      dvd_trans (Nat.gcd_dvd_right a (listGcd rest))
        (listGcd_dvd rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

theorem listGcd_pos : ∀ (exps : List ℕ), exps ≠ [] → (∀ a ∈ exps, 0 < a) → 0 < listGcd exps
  | [], hne, _ => absurd rfl hne
  | [a], _, hall => by
      have ha : 0 < a := hall a List.mem_cons_self
      simpa [listGcd] using ha
  | a :: b :: rest, _, hall => by
      have ha : 0 < a := hall a List.mem_cons_self
      have hpos : 0 < listGcd (b :: rest) :=
        listGcd_pos (b :: rest) (List.cons_ne_nil _ _) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      exact Nat.gcd_pos_of_pos_left _ ha

theorem multiBlockWord_length (exps : List ℕ) : (multiBlockWord exps).length = exps.sum := by
  simp only [multiBlockWord, List.length_flatMap, List.length_replicate]
  have : ((List.finRange exps.length).map fun i => exps.get i) = exps := by
    apply List.ext_getElem
    · simp
    · intro n h1 h2; simp
  rw [this]

theorem multiBlockWord_ne_nil (exps : List ℕ) (hne : exps ≠ []) (hpos : ∀ a ∈ exps, 0 < a) :
    multiBlockWord exps ≠ [] := by
  intro h
  have hlen : (multiBlockWord exps).length = 0 := by rw [h]; rfl
  rw [multiBlockWord_length] at hlen
  cases exps with
  | nil => exact hne rfl
  | cons a rest =>
      have ha : 0 < a := hpos a List.mem_cons_self
      simp only [List.sum_cons] at hlen
      omega

theorem sum_pos_of_pos (exps : List ℕ) (hne : exps ≠ []) (hpos : ∀ a ∈ exps, 0 < a) :
    0 < exps.sum := by
  cases exps with
  | nil => exact absurd rfl hne
  | cons a rest =>
      have ha : 0 < a := hpos a List.mem_cons_self
      simp only [List.sum_cons]; omega

/-! ## 2. Block-relator identities in `G (multiBlockWord exps) N` -/

theorem map_prod_flatMap {α β M : Type} [Monoid M] (f : β → M) (l : List α) (g : α → List β) :
    ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

/-- Evaluating a tuple `a : Fin exps.length → Fin N` on `multiBlockWord exps` yields the product
`∏ i, (of (a i)) ^ (exps.get i) = 1` in `G (multiBlockWord exps) N`. -/
theorem multiBlock_rel {exps : List ℕ} {N : ℕ} (a : Fin exps.length → Fin N) :
    ((List.finRange exps.length).map fun i =>
      (PresentedGroup.of (a i) : G (multiBlockWord exps) N) ^ (exps.get i)).prod = 1 := by
  have h : ((multiBlockWord exps).map fun j =>
      (PresentedGroup.of (a j) : G (multiBlockWord exps) N)).prod = 1 :=
    word_rel (n := N) (multiBlockWord exps) a
  have heq : ((multiBlockWord exps).map fun j =>
      (PresentedGroup.of (a j) : G (multiBlockWord exps) N)).prod =
      ((List.finRange exps.length).map fun i =>
        (PresentedGroup.of (a i) : G (multiBlockWord exps) N) ^ (exps.get i)).prod := by
    change (((List.finRange exps.length).flatMap fun i => List.replicate (exps.get i) i).map fun j =>
      (PresentedGroup.of (a j) : G (multiBlockWord exps) N)).prod = _
    rw [map_prod_flatMap]
    simp [List.map_replicate, List.prod_replicate]
  exact heq.symm.trans h

/-- Setting every block variable to the same generator `j` gives `(of j) ^ exps.sum = 1`. -/
theorem multiBlock_gen_pow_sum {exps : List ℕ} {N : ℕ} (j : Fin N) :
    (PresentedGroup.of j : G (multiBlockWord exps) N) ^ exps.sum = 1 := by
  have h := multiBlock_rel (exps := exps) (N := N) (fun _ => j)
  have hprod : ∀ (l : List (Fin exps.length)) (x : G (multiBlockWord exps) N),
      (l.map fun i => x ^ (exps.get i)).prod = x ^ (l.map fun i => exps.get i).sum := by
    intro l x
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
  rw [hprod] at h
  have hmap : ((List.finRange exps.length).map fun i => exps.get i) = exps := by
    apply List.ext_getElem
    · simp
    · intro n h1 h2; simp
  rwa [hmap] at h

/-- Changing just one block `r` from `j0` to `j` proves `(of j) ^ (exps.get r) = (of j0) ^ (exps.get r)`. -/
theorem multiBlock_pow_eq {exps : List ℕ} {N : ℕ} (r : Fin exps.length) (j j0 : Fin N) :
    (PresentedGroup.of j : G (multiBlockWord exps) N) ^ (exps.get r) =
      (PresentedGroup.of j0 : G (multiBlockWord exps) N) ^ (exps.get r) := by
  let g := (PresentedGroup.of j : G (multiBlockWord exps) N)
  let g0 := (PresentedGroup.of j0 : G (multiBlockWord exps) N)
  have h1 := multiBlock_rel (exps := exps) (N := N) (fun i => if i = r then j else j0)
  have h0 := multiBlock_rel (exps := exps) (N := N) (fun _ => j0)
  -- Split `List.finRange exps.length` around `r`:
  have hsplit : ∃ pre suf : List (Fin exps.length),
      List.finRange exps.length = pre ++ r :: suf ∧ r ∉ pre ∧ r ∉ suf := by
    have hmem : r ∈ List.finRange exps.length := List.mem_finRange r
    have hnodup : (List.finRange exps.length).Nodup := List.nodup_finRange exps.length
    obtain ⟨pre, suf, heq⟩ := List.append_of_mem hmem
    rw [heq] at hnodup
    have h1 := (List.nodup_append.mp hnodup)
    have hr_pre : r ∉ pre := fun hr => h1.2.2 r hr r List.mem_cons_self rfl
    have hr_suf : r ∉ suf := (List.nodup_cons.mp h1.2.1).1
    exact ⟨pre, suf, heq, hr_pre, hr_suf⟩
  obtain ⟨pre, suf, heq, hr_pre, hr_suf⟩ := hsplit
  rw [heq] at h1 h0
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ↓reduceIte] at h1 h0
  have hpre : (pre.map fun i => (PresentedGroup.of (if i = r then j else j0) : G (multiBlockWord exps) N) ^ exps.get i) =
      (pre.map fun i => g0 ^ exps.get i) := by
    apply List.map_congr_left
    intro i hi
    have hne : i ≠ r := fun h => hr_pre (h ▸ hi)
    simp [hne, g0]
  have hsuf : (suf.map fun i => (PresentedGroup.of (if i = r then j else j0) : G (multiBlockWord exps) N) ^ exps.get i) =
      (suf.map fun i => g0 ^ exps.get i) := by
    apply List.map_congr_left
    intro i hi
    have hne : i ≠ r := fun h => hr_suf (h ▸ hi)
    simp [hne, g0]
  rw [hpre, hsuf] at h1
  have hcomb : (pre.map fun i => g0 ^ exps.get i).prod * (g ^ exps.get r * (suf.map fun i => g0 ^ exps.get i).prod) =
      (pre.map fun i => g0 ^ exps.get i).prod * (g0 ^ exps.get r * (suf.map fun i => g0 ^ exps.get i).prod) :=
    h1.trans h0.symm
  exact mul_right_cancel (mul_left_cancel hcomb)

/-- Bézout induction: if `x ^ a = y ^ a` for every `a` in `exps`, then `x ^ listGcd exps = y ^ listGcd exps`. -/
theorem pow_listGcd_eq {X : Type} [Group X] (x y : X) :
    ∀ (exps : List ℕ), (∀ i : Fin exps.length, x ^ exps.get i = y ^ exps.get i) →
      x ^ listGcd exps = y ^ listGcd exps
  | [], _ => by simp [listGcd]
  | a :: rest, hall => by
      have ha : x ^ a = y ^ a := hall ⟨0, Nat.succ_pos _⟩
      have hrest : x ^ listGcd rest = y ^ listGcd rest :=
        pow_listGcd_eq x y rest (fun i => hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      have hbez := Nat.gcd_eq_gcd_ab a (listGcd rest)
      have hpow : ∀ z : X, z ^ (Nat.gcd a (listGcd rest) : ℤ) =
          (z ^ a) ^ (Nat.gcdA a (listGcd rest)) * (z ^ listGcd rest) ^ (Nat.gcdB a (listGcd rest)) := by
        intro z
        rw [← zpow_natCast z a, ← zpow_natCast z (listGcd rest), ← zpow_mul, ← zpow_mul, ← zpow_add]
        exact congrArg (z ^ ·) hbez
      have h1 : x ^ (Nat.gcd a (listGcd rest) : ℤ) = y ^ (Nat.gcd a (listGcd rest) : ℤ) := by
        rw [hpow x, hpow y, ha, hrest]
      simpa [listGcd] using h1

/-- Every generator's `d`-th power equals `(of j0) ^ d` in `G (multiBlockWord exps) N`. -/
theorem multiBlock_pow_gcd_eq {exps : List ℕ} {N : ℕ} (j j0 : Fin N) :
    (PresentedGroup.of j : G (multiBlockWord exps) N) ^ listGcd exps =
      (PresentedGroup.of j0 : G (multiBlockWord exps) N) ^ listGcd exps :=
  pow_listGcd_eq _ _ exps (fun r => multiBlock_pow_eq r j j0)

/-! ## 3. Injective homomorphism into `Multiplicative (ZMod S) × G (replicate d 0) N` -/

/-- The embedding `G (multiBlockWord exps) N →* Multiplicative (ZMod S) × G (replicate d 0) N`. -/
def multiBlockEmbed (exps : List ℕ) (N : ℕ) :
    G (multiBlockWord exps) N →*
      Multiplicative (ZMod exps.sum) × G (List.replicate (listGcd exps) (0 : Fin 1)) N :=
  PresentedGroup.toGroup
    (f := fun i : Fin N =>
      (Multiplicative.ofAdd (1 : ZMod exps.sum),
       (PresentedGroup.of i : G (List.replicate (listGcd exps) (0 : Fin 1)) N)))
    (by
      intro r hr
      obtain ⟨a, rfl⟩ := hr
      apply Prod.ext
      · -- First coordinate: sum of `1`'s in `ZMod exps.sum` is `exps.sum = 0`
        have hlen : ∀ (w : List (Fin exps.length)),
            (FreeGroup.lift (fun i : Fin N => (Multiplicative.ofAdd (1 : ZMod exps.sum),
              (PresentedGroup.of i : G (List.replicate (listGcd exps) (0 : Fin 1)) N)))
              ((w.map fun j => FreeGroup.of (a j)).prod)).1 =
              Multiplicative.ofAdd ((w.length : ℕ) : ZMod exps.sum) := by
          intro w
          induction w with
          | nil => simp
          | cons j w ih =>
              simp only [List.map_cons, List.prod_cons, map_mul, Prod.fst_mul, ih,
                FreeGroup.lift_apply_of, List.length_cons, Nat.cast_add, Nat.cast_one, ← ofAdd_add]
              rw [add_comm]
        rw [hlen, multiBlockWord_length, ZMod.natCast_self]
        rfl
      · -- Second coordinate: each block `(of (a i)) ^ exps[i] = ((of (a i)) ^ d) ^ (exps[i]/d) = 1`
        have hlift : ∀ (w : List (Fin exps.length)),
            (FreeGroup.lift (fun i : Fin N => (Multiplicative.ofAdd (1 : ZMod exps.sum),
              (PresentedGroup.of i : G (List.replicate (listGcd exps) (0 : Fin 1)) N)))
              ((w.map fun j => FreeGroup.of (a j)).prod)).2 =
              (w.map fun j => (PresentedGroup.of (a j) : G (List.replicate (listGcd exps) (0 : Fin 1)) N)).prod := by
          intro w
          induction w with
          | nil => simp
          | cons j w ih => simp [ih]
        rw [hlift]
        unfold multiBlockWord
        rw [map_prod_flatMap]
        apply List.prod_eq_one
        intro x hx
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        simp only [List.map_replicate, List.prod_replicate]
        obtain ⟨k, hk⟩ := listGcd_dvd exps i
        rw [hk, pow_mul]
        have hd : (PresentedGroup.of (a i) : G (List.replicate (listGcd exps) (0 : Fin 1)) N) ^ listGcd exps = 1 := by
          have hr := word_rel (n := N) (List.replicate (listGcd exps) (0 : Fin 1)) (fun _ => a i)
          simpa [List.map_replicate, List.prod_replicate] using hr
        rw [hd, one_pow])

/-- `multiBlockEmbed exps N` is injective, for every `exps` and every `N`. -/
theorem multiBlock_injective (exps : List ℕ) (hne : exps ≠ []) (hpos : ∀ a ∈ exps, 0 < a) (N : ℕ) :
    Function.Injective (multiBlockEmbed exps N) := by
  have hS : 0 < exps.sum := sum_pos_of_pos exps hne hpos
  have : NeZero exps.sum := ⟨by omega⟩
  rw [injective_iff_map_eq_one]
  intro x hx
  by_cases hN : N = 0
  · subst hN
    -- Rank 0: `G w 0` is trivial (generated by empty type `Fin 0`)
    have htriv : ∀ y : G (multiBlockWord exps) 0, y = 1 := by
      intro y
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ y
      induction w using FreeGroup.induction_on with
      | one => rfl
      | of i => exact Fin.elim0 i
      | inv_of i _ => exact Fin.elim0 i
      | mul _ _ ih1 ih2 => rw [map_mul, ih1, ih2, mul_one]
    exact htriv x
  · let j0 : Fin N := ⟨0, by omega⟩
    let c : G (multiBlockWord exps) N := (PresentedGroup.of j0) ^ listGcd exps
    -- `c` is central in `G w N` because `c = (of j)^d` commutes with every generator `of j`.
    have hc_center : c ∈ Subgroup.center (G (multiBlockWord exps) N) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ y
      induction w using FreeGroup.induction_on with
      | one => simp
      | of j =>
          show (PresentedGroup.of j : G (multiBlockWord exps) N) * c = c * PresentedGroup.of j
          rw [show c = (PresentedGroup.of j) ^ listGcd exps from (multiBlock_pow_gcd_eq j j0).symm]
          rw [← pow_succ', ← pow_succ]
      | inv_of j _ =>
          have hcomm : (PresentedGroup.of j : G (multiBlockWord exps) N) * c = c * PresentedGroup.of j := by
            rw [show c = (PresentedGroup.of j) ^ listGcd exps from (multiBlock_pow_gcd_eq j j0).symm]
            rw [← pow_succ', ← pow_succ]
          show (PresentedGroup.of j : G (multiBlockWord exps) N)⁻¹ * c = c * (PresentedGroup.of j)⁻¹
          calc (PresentedGroup.of j)⁻¹ * c
              = (PresentedGroup.of j)⁻¹ * (c * PresentedGroup.of j) * (PresentedGroup.of j)⁻¹ := by group
            _ = (PresentedGroup.of j)⁻¹ * (PresentedGroup.of j * c) * (PresentedGroup.of j)⁻¹ := by rw [hcomm]
            _ = c * (PresentedGroup.of j)⁻¹ := by group
      | mul u v ih1 ih2 =>
          rw [map_mul, mul_assoc, ih2, ← mul_assoc, ih1, mul_assoc]
    -- Hence `Z := Subgroup.zpowers c` is normal.
    let Z : Subgroup (G (multiBlockWord exps) N) := Subgroup.zpowers c
    have : Z.Normal := by
      constructor
      intro n hn g
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
      have hcomm : g * c ^ k = c ^ k * g := by
        have hgc := Subgroup.mem_center_iff.mp hc_center g
        exact (Commute.zpow_right hgc k)
      rw [hcomm, mul_inv_cancel_right]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    -- Build `ψ : G (replicate d 0) N →* G w N ⧸ Z` sending `of j ↦ QuotientGroup.mk (of j)`
    let ψ : G (List.replicate (listGcd exps) (0 : Fin 1)) N →* G (multiBlockWord exps) N ⧸ Z :=
      PresentedGroup.toGroup (f := fun j : Fin N => QuotientGroup.mk (PresentedGroup.of j)) (by
        intro r hr
        obtain ⟨a, rfl⟩ := hr
        have hlift : FreeGroup.lift (fun j : Fin N => QuotientGroup.mk (s := Z) (PresentedGroup.of j))
            (((List.replicate (listGcd exps) (0 : Fin 1)).map fun j => FreeGroup.of (a j)).prod) =
            QuotientGroup.mk ((PresentedGroup.of (a 0)) ^ listGcd exps) := by
          simp only [List.map_replicate, List.prod_replicate, map_pow, FreeGroup.lift_apply_of]
          rfl
        rw [hlift, QuotientGroup.eq_one_iff]
        rw [multiBlock_pow_gcd_eq (a 0) j0]
        exact Subgroup.mem_zpowers c)
    -- `ψ ((multiBlockEmbed exps N y).2) = QuotientGroup.mk y` for every `y : G w N`.
    have hψ_comp : ∀ y : G (multiBlockWord exps) N,
        ψ (multiBlockEmbed exps N y).2 = QuotientGroup.mk y := by
      intro y
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ y
      induction w using FreeGroup.induction_on with
      | one => simp
      | of j =>
          change ψ (multiBlockEmbed exps N (PresentedGroup.of j)).2 = QuotientGroup.mk (PresentedGroup.of j)
          simp [multiBlockEmbed, ψ]
      | inv_of j _ =>
          change ψ (multiBlockEmbed exps N (PresentedGroup.of j)⁻¹).2 = QuotientGroup.mk (PresentedGroup.of j)⁻¹
          simp [multiBlockEmbed, ψ]
      | mul u v ih1 ih2 =>
          rw [map_mul, map_mul, Prod.snd_mul, map_mul, ih1, ih2, QuotientGroup.mk_mul]
    -- Since `multiBlockEmbed exps N x = 1`, we get `x ∈ Z = Subgroup.zpowers c`.
    have hxZ : x ∈ Z := by
      rw [← QuotientGroup.eq_one_iff, ← hψ_comp x, hx, Prod.snd_one, map_one]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxZ
    -- Compute first coordinate of `multiBlockEmbed exps N (c ^ k)` in `ZMod exps.sum`.
    have hfst : ∀ m : ℤ, (multiBlockEmbed exps N ((PresentedGroup.of j0) ^ m)).1 =
        Multiplicative.ofAdd (m : ZMod exps.sum) := by
      intro m
      change ((MonoidHom.fst _ _).comp (multiBlockEmbed exps N)) ((PresentedGroup.of j0) ^ m) = _
      rw [map_zpow]
      simp [multiBlockEmbed, ← ofAdd_zsmul]
    have hx_eq : x = (PresentedGroup.of j0) ^ ((listGcd exps : ℤ) * k) := by
      rw [← hk, show c = (PresentedGroup.of j0) ^ (listGcd exps : ℤ) from (zpow_natCast _ _).symm,
          ← zpow_mul]
    have h1 : (multiBlockEmbed exps N x).1 = 1 := by rw [hx]; rfl
    rw [hx_eq, hfst] at h1
    have hzero : (((listGcd exps : ℤ) * k : ℤ) : ZMod exps.sum) = 0 := by
      simpa using congrArg Multiplicative.toAdd h1
    have hdvd : (exps.sum : ℤ) ∣ (listGcd exps : ℤ) * k :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
    obtain ⟨q, hq⟩ := hdvd
    rw [hx_eq, hq, zpow_mul, zpow_natCast, multiBlock_gen_pow_sum j0, one_zpow]

/-! ## 4. Residual finiteness and finite separation for these words and their cyclic shifts -/

/-- Residual finiteness passes to subgroups / injective homomorphisms. -/
theorem resFin_of_injective {X Y : Type} [Group X] [Group Y]
    (f : X →* Y) (hf : Function.Injective f) (hY : ResFin Y) : ResFin X := fun x hx =>
  let ⟨Q, hQ, hfin, φ, hφ⟩ := hY (f x) (fun h => hx (hf (h.trans (map_one f).symm)))
  ⟨Q, hQ, hfin, φ.comp f, hφ⟩

/-- Residual finiteness passes to binary direct products. -/
theorem resFin_prod {X Y : Type} [Group X] [Group Y] (hX : ResFin X) (hY : ResFin Y) :
    ResFin (X × Y) := by
  rintro ⟨x, y⟩ hne
  by_cases hx : x ≠ 1
  · obtain ⟨Q, hQ, hfin, φ, hφ⟩ := hX x hx
    exact ⟨Q, hQ, hfin, φ.comp (MonoidHom.fst X Y), hφ⟩
  · push Not at hx
    have hy : y ≠ 1 := fun hy' => hne (Prod.ext hx hy')
    obtain ⟨Q, hQ, hfin, φ, hφ⟩ := hY y hy
    exact ⟨Q, hQ, hfin, φ.comp (MonoidHom.snd X Y), hφ⟩

/-- Every finite group is residually finite. -/
theorem resFin_of_finite {X : Type} [Group X] [Finite X] : ResFin X :=
  fun _ hx => ⟨X, inferInstance, inferInstance, MonoidHom.id X, hx⟩

/-- `G (multiBlockWord exps) N` is residually finite, for every `N`. -/
theorem multiBlock_resFin (exps : List ℕ) (hne : exps ≠ []) (hpos : ∀ a ∈ exps, 0 < a) (N : ℕ) :
    ResFin (G (multiBlockWord exps) N) := by
  have hS : 0 < exps.sum := sum_pos_of_pos exps hne hpos
  have : NeZero exps.sum := ⟨by omega⟩
  have hd : 0 < listGcd exps := listGcd_pos exps hne hpos
  have hprod : ResFin (Multiplicative (ZMod exps.sum) ×
      G (List.replicate (listGcd exps) (0 : Fin 1)) N) :=
    resFin_prod resFin_of_finite (resFin_powerLaw hd N)
  exact resFin_of_injective (multiBlockEmbed exps N) (multiBlock_injective exps hne hpos N) hprod

/-- The right-comb law `x ≈ x · x₀^{a₀} ⋯ x_{m-1}^{a_{m-1}}` has the finite separation property. -/
theorem multiBlock_finSep_iff (exps : List ℕ) (hne : exps ≠ []) (hpos : ∀ a ∈ exps, 0 < a)
    (s t : MagmaTerm) :
    FinSepM [lawW (multiBlockWord exps)] s t ↔ ¬ Derives [lawW (multiBlockWord exps)] s t :=
  finSepM_iff_not_derives_of_resFin (multiBlockWord exps) (multiBlockWord_ne_nil exps hne hpos)
    (multiBlock_resFin exps hne hpos) s t

/-- So does its mirror image, the left-comb law. -/
theorem multiBlock_mirror_finSep_iff (exps : List ℕ) (hne : exps ≠ []) (hpos : ∀ a ∈ exps, 0 < a)
    (s t : MagmaTerm) :
    FinSepM (mirrorLaws [lawW (multiBlockWord exps)]) s t ↔
      ¬ Derives (mirrorLaws [lawW (multiBlockWord exps)]) s t := by
  rw [finSepM_mirror, derives_mirror, mirrorLaws_mirrorLaws]
  exact multiBlock_finSep_iff exps hne hpos s.mirror t.mirror

/-- `G (w₂ ++ w₁) N ≃* G (w₁ ++ w₂) N`, so residual finiteness and finite separation pass to every
cyclic shift of a word. -/
theorem cyclic_shift_resFin {m : ℕ} (w₁ w₂ : List (Fin m)) (N : ℕ)
    (h : ResFin (G (w₁ ++ w₂) N)) : ResFin (G (w₂ ++ w₁) N) := by
  let fwd : G (w₂ ++ w₁) N →* G (w₁ ++ w₂) N :=
    PresentedGroup.toGroup (f := fun i : Fin N => (PresentedGroup.of i : G (w₁ ++ w₂) N)) (by
      intro r hr
      obtain ⟨a, rfl⟩ := hr
      have hrel := word_rel (n := N) (w₁ ++ w₂) a
      simp only [List.map_append, List.prod_append] at hrel ⊢
      have hlift : ∀ w : List (Fin m),
          FreeGroup.lift (fun i : Fin N => (PresentedGroup.of i : G (w₁ ++ w₂) N))
            ((w.map fun j => FreeGroup.of (a j)).prod) =
          (w.map fun j => (PresentedGroup.of (a j) : G (w₁ ++ w₂) N)).prod := by
        intro w; induction w with | nil => simp | cons j w ih => simp [ih]
      rw [map_mul, hlift, hlift]
      rw [eq_inv_of_mul_eq_one_right hrel, inv_mul_cancel])
  let bwd : G (w₁ ++ w₂) N →* G (w₂ ++ w₁) N :=
    PresentedGroup.toGroup (f := fun i : Fin N => (PresentedGroup.of i : G (w₂ ++ w₁) N)) (by
      intro r hr
      obtain ⟨a, rfl⟩ := hr
      have hrel := word_rel (n := N) (w₂ ++ w₁) a
      simp only [List.map_append, List.prod_append] at hrel ⊢
      have hlift : ∀ w : List (Fin m),
          FreeGroup.lift (fun i : Fin N => (PresentedGroup.of i : G (w₂ ++ w₁) N))
            ((w.map fun j => FreeGroup.of (a j)).prod) =
          (w.map fun j => (PresentedGroup.of (a j) : G (w₂ ++ w₁) N)).prod := by
        intro w; induction w with | nil => simp | cons j w ih => simp [ih]
      rw [map_mul, hlift, hlift]
      rw [eq_inv_of_mul_eq_one_right hrel, inv_mul_cancel])
  have hinv : Function.Injective fwd := by
    apply Function.LeftInverse.injective (g := bwd)
    intro x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i =>
        change bwd (fwd (PresentedGroup.of i)) = PresentedGroup.of i
        simp [fwd, bwd]
    | inv_of i _ =>
        change bwd (fwd (PresentedGroup.of i)⁻¹) = (PresentedGroup.of i)⁻¹
        simp [fwd, bwd]
    | mul u v ih1 ih2 => rw [map_mul, map_mul, map_mul, ih1, ih2]
  exact resFin_of_injective fwd hinv h

/-! ## 5. Two words that are not `CombCovered`: `x³ y³`, and `x² y² x²`, a cyclic shift of `x⁴ y²` -/

/-- `w = x³ y³` (`exps = [3, 3]`). -/
def w_x3y3 : List (Fin 2) := multiBlockWord [3, 3]

theorem x3y3_not_combCovered : ¬ CombCovered w_x3y3 := by decide

theorem x3y3_finSep_iff (s t : MagmaTerm) :
    FinSepM [lawW w_x3y3] s t ↔ ¬ Derives [lawW w_x3y3] s t :=
  multiBlock_finSep_iff [3, 3] (by decide) (by decide) s t

/-- `w = x² y² x²` (cyclic shift of `x⁴ y²`), also strictly outside `CombCovered`. -/
def w_x2y2x2 : List (Fin 2) := [0, 0, 1, 1, 0, 0]

theorem x2y2x2_not_combCovered : ¬ CombCovered w_x2y2x2 := by decide

theorem x2y2x2_finSep_iff (s t : MagmaTerm) :
    FinSepM [lawW w_x2y2x2] s t ↔ ¬ Derives [lawW w_x2y2x2] s t := by
  apply finSepM_iff_not_derives_of_resFin w_x2y2x2 (by decide)
  intro N
  have h42 : ResFin (G (multiBlockWord [4, 2]) N) :=
    multiBlock_resFin [4, 2] (by decide) (by decide) N
  have heq1 : multiBlockWord [4, 2] = ([0, 0] : List (Fin 2)) ++ [0, 0, 1, 1] := by decide
  have heq2 : w_x2y2x2 = ([0, 0, 1, 1] : List (Fin 2)) ++ [0, 0] := rfl
  rw [heq1] at h42
  rw [heq2]
  exact cyclic_shift_resFin [0, 0] [0, 0, 1, 1] N h42

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.MultiBlockPowers
