module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.CrossingLaw
public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Enumeration
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Group

/-!
# Markers for comb laws

For a nonempty word `w` the map `(u, v) ↦ (u ++ h, v)`, where `h` is a word in fresh letters that is
trivial in every finite quotient but not in the group `G w r`, keeps finite separation and makes
every pair of words distinct in the group.

* `mapGen`: maps between alphabets induce homomorphisms of the groups `G w n`.
* `marker_finQuot_iff`, `marker_always_distinct`: the two properties of the marked pair in
  `G w (n + r)`.
* `comb_marker_upgrade`, `comb_marker_upgrade_of_not_computable`: the same for magma terms and the
  right-comb law of `w`. One generated magma and one assignment separate all marked pairs.
* The groups for `n = 0`, for `n = 1`, and for words of length 1 are residually finite, so a marker
  needs at least two letters.
* `same_alphabet_fails`, `central_one_letter_conjugate_fails`: the fresh letters are needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Markers

open Magma CombLaws.Enumeration
open CombLaws.CrossingLaw (cycHom cycHom_gen)

/-! ## 1. Functoriality on generators -/

section Functor

variable {m : ℕ} (w : List (Fin m))

/-- Every map on generators `f : Fin n₁ → Fin n₂` induces a homomorphism `G w n₁ →* G w n₂`. -/
def mapGen {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂) : G w n₁ →* G w n₂ :=
  PresentedGroup.toGroup (f := fun i => (PresentedGroup.of (f i) : G w n₂)) (by
    rintro _ ⟨a, rfl⟩
    rw [map_list_prod, List.map_map]
    have h : (w.map ((FreeGroup.lift fun i : Fin n₁ => (PresentedGroup.of (f i) : G w n₂)) ∘
        fun i => FreeGroup.of (a i))) =
        (w.map fun i => (PresentedGroup.of (f (a i)) : G w n₂)) := by
      refine List.map_congr_left fun i _ => ?_
      simp [FreeGroup.lift_apply_of]
    rw [h]
    exact word_rel w (f ∘ a))

theorem mapGen_of {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂) (i : Fin n₁) :
    mapGen w f (PresentedGroup.of i) = PresentedGroup.of (f i) := by
  simp [mapGen]

theorem mapGen_word {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂) (u : List (Fin n₁)) :
    mapGen w f (word w u) = word w (u.map f) := by
  simp only [word, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => mapGen_of w f i)

private theorem presentedGroup_hom_ext {α : Type} {rels : Set (FreeGroup α)}
    {H : Type} [Group H] {φ ψ : PresentedGroup rels →* H}
    (h : ∀ i : α, φ (PresentedGroup.of i) = ψ (PresentedGroup.of i)) : φ = ψ := by
  apply MonoidHom.ext
  intro g
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ g
  induction z using FreeGroup.induction_on with
  | one => rw [map_one, map_one, map_one]
  | of i => exact h i
  | inv_of i _ =>
      have hi : φ (PresentedGroup.of i) = ψ (PresentedGroup.of i) := h i
      simpa [PresentedGroup.of] using congrArg Inv.inv hi
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

theorem mapGen_comp {n₁ n₂ n₃ : ℕ} (g : Fin n₂ → Fin n₃) (f : Fin n₁ → Fin n₂) :
    (mapGen w g).comp (mapGen w f) = mapGen w (g ∘ f) := by
  apply presentedGroup_hom_ext
  intro i
  simp [mapGen_of]

theorem mapGen_id (n : ℕ) : mapGen w (id : Fin n → Fin n) = MonoidHom.id (G w n) := by
  apply presentedGroup_hom_ext
  intro i
  simp [mapGen_of]

theorem word_append {n : ℕ} (u v : List (Fin n)) :
    word w (u ++ v) = word w u * word w v := by
  simp [word, List.map_append, List.prod_append]

/-! ## 2. Cyclic length homomorphism `lenMod : G w n →* Multiplicative (ZMod w.length)` -/

/-- The cyclic length homomorphism sending every generator to `1 ∈ ℤ/|w|`. -/
def lenMod (n : ℕ) : G w n →* Multiplicative (ZMod w.length) :=
  PresentedGroup.toGroup
    (f := fun _ : Fin n => Multiplicative.ofAdd (1 : ZMod w.length)) (by
      rintro _ ⟨a, rfl⟩
      rw [map_list_prod, List.map_map]
      have h : (w.map ((FreeGroup.lift fun _ : Fin n =>
          Multiplicative.ofAdd (1 : ZMod w.length)) ∘ fun i => FreeGroup.of (a i))) =
          List.replicate w.length (Multiplicative.ofAdd (1 : ZMod w.length)) := by
        rw [← List.map_const']
        refine List.map_congr_left fun i _ => ?_
        simp [FreeGroup.lift_apply_of]
      rw [h, List.prod_replicate, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]
      rfl)

theorem lenMod_of (n : ℕ) (i : Fin n) :
    lenMod w n (PresentedGroup.of i) = Multiplicative.ofAdd (1 : ZMod w.length) := by
  simp [lenMod]

theorem lenMod_word (n : ℕ) (u : List (Fin n)) :
    lenMod w n (word w u) = Multiplicative.ofAdd (u.length : ZMod w.length) := by
  induction u with
  | nil => simp [word]
  | cons i us ih =>
      have : word w (i :: us) = PresentedGroup.of i * word w us := by simp [word]
      rw [this, map_mul, lenMod_of, ih, ← ofAdd_add]
      simp [add_comm]

theorem lenMod_eq_one_of_finResidual (hw : w ≠ []) {n : ℕ} {g : G w n}
    (hg : g ∈ FinResidual (G w n)) : lenMod w n g = 1 := by
  obtain ⟨k, hk⟩ := length_succ hw
  have : NeZero w.length := ⟨by omega⟩
  have _ : Finite (Multiplicative (ZMod w.length)) :=
    Finite.of_equiv (ZMod w.length) Multiplicative.ofAdd
  exact hg (Multiplicative (ZMod w.length)) (lenMod w n)

/-! ## 3. Degenerate cases: `n = 0`, `n = 1`, and `k = 1` -/

theorem trivial_rank_zero (g : G w 0) : g = 1 := by
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ g
  induction z using FreeGroup.induction_on with
  | one => exact map_one _
  | of x => exact x.elim0
  | inv_of x _ => exact x.elim0
  | mul x y hx hy => rw [map_mul, hx, hy, one_mul]

theorem resFin_rank_zero : ResFin (G w 0) :=
  fun g hg => absurd (trivial_rank_zero w g) hg

theorem resFin_rank_one (hw : w ≠ []) : ResFin (G w 1) := by
  obtain ⟨k, hk⟩ := length_succ hw
  have : NeZero w.length := ⟨by omega⟩
  have hpow : (PresentedGroup.of (0 : Fin 1) : G w 1) ^ w.length = 1 :=
    generator_pow_length_eq_one w 0
  let ψ : Multiplicative (ZMod w.length) →* G w 1 :=
    cycHom w.length (PresentedGroup.of (0 : Fin 1)) hpow
  have hsurj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of (rels w 1),
      Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact ⟨Multiplicative.ofAdd 1, cycHom_gen _ _ _⟩
  have _ : Finite (Multiplicative (ZMod w.length)) :=
    Finite.of_equiv (ZMod w.length) Multiplicative.ofAdd
  have _ : Finite (G w 1) := Finite.of_surjective ψ hsurj
  intro g hg
  exact ⟨G w 1, inferInstance, inferInstance, MonoidHom.id _, hg⟩

theorem trivial_length_one (hlen : w.length = 1) (n : ℕ) (g : G w n) : g = 1 := by
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ g
  have hgen : ∀ i : Fin n, (PresentedGroup.of i : G w n) = 1 := fun i => by
    have h := generator_pow_length_eq_one w i
    rwa [hlen, pow_one] at h
  induction z using FreeGroup.induction_on with
  | one => exact map_one _
  | of x => exact hgen x
  | inv_of x _ => simp [PresentedGroup.of] at hgen ⊢; rw [hgen x]
  | mul x y hx hy => rw [map_mul, hx, hy, one_mul]

theorem resFin_length_one (hlen : w.length = 1) (n : ℕ) : ResFin (G w n) :=
  fun g hg => absurd (trivial_length_one w hlen n g) hg

/-- Any nontrivial finite-residual element forces `2 ≤ n` and `2 ≤ w.length`. -/
theorem rank_and_length_ge_two_of_invisible (hw : w ≠ []) {n : ℕ} {h : G w n}
    (hne : h ≠ 1) (hres : h ∈ FinResidual (G w n)) : 2 ≤ n ∧ 2 ≤ w.length := by
  constructor
  · by_contra hlt
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl | rfl
    · exact hne (trivial_rank_zero w h)
    · exact hne ((resFin_iff_finResidual_trivial (G w 1)).1 (resFin_rank_one w hw) h hres)
  · by_contra hlt
    have hk : w.length = 1 := by
      obtain ⟨k, hk⟩ := length_succ hw
      omega
    exact hne (trivial_length_one w hk n h)

end Functor

/-! ## 4. Disjoint-alphabet marker construction in `G w (n + r)` -/

section DisjointMarker

variable {m n r : ℕ} (w : List (Fin m))

def leftIdx (i : Fin n) : Fin (n + r) := Fin.castAdd r i
def rightIdx (j : Fin r) : Fin (n + r) := Fin.natAdd n j

def extendIdx (i₀ : Fin n) (x : Fin (n + r)) : Fin n :=
  if h : x.val < n then ⟨x.val, h⟩ else i₀

def collapseIdx (j₀ : Fin r) (x : Fin (n + r)) : Fin r :=
  if h : x.val < n then j₀ else ⟨x.val - n, by omega⟩

def inlG : G w n →* G w (n + r) := mapGen w (leftIdx (n := n) (r := r))
def inrG : G w r →* G w (n + r) := mapGen w (rightIdx (n := n) (r := r))
def extendG (i₀ : Fin n) : G w (n + r) →* G w n := mapGen w (extendIdx i₀)
def collapseG (j₀ : Fin r) : G w (n + r) →* G w r := mapGen w (collapseIdx j₀)

theorem extendG_inlG (i₀ : Fin n) :
    (extendG (r := r) w i₀).comp (inlG (r := r) w) = MonoidHom.id (G w n) := by
  rw [extendG, inlG, mapGen_comp]
  have hf : extendIdx (r := r) i₀ ∘ leftIdx = id := by
    funext i
    simp [extendIdx, leftIdx, i.isLt]
  rw [hf, mapGen_id]

theorem extendG_inrG (i₀ : Fin n) :
    (extendG (r := r) w i₀).comp (inrG (n := n) w) = mapGen w (fun _ : Fin r => i₀) := by
  rw [extendG, inrG, mapGen_comp]
  have hf : extendIdx (r := r) i₀ ∘ rightIdx = fun _ => i₀ := by
    funext j
    simp [extendIdx, rightIdx]
  rw [hf]

theorem collapseG_inrG (j₀ : Fin r) :
    (collapseG (n := n) w j₀).comp (inrG (n := n) w) = MonoidHom.id (G w r) := by
  rw [collapseG, inrG, mapGen_comp]
  have hf : collapseIdx (n := n) j₀ ∘ rightIdx = id := by
    funext j
    simp [collapseIdx, rightIdx]
  rw [hf, mapGen_id]

theorem collapseG_inlG (j₀ : Fin r) :
    (collapseG (n := n) w j₀).comp (inlG (r := r) w) = mapGen w (fun _ : Fin n => j₀) := by
  rw [collapseG, inlG, mapGen_comp]
  have hf : collapseIdx (n := n) j₀ ∘ leftIdx = fun _ => j₀ := by
    funext i
    simp [collapseIdx, leftIdx, i.isLt]
  rw [hf]

/-- The image of a word under a constant generator map `i ↦ j₀` is `(of j₀)^|u|`. -/
theorem mapGen_const_word {n₁ n₂ : ℕ} (j₀ : Fin n₂) (u : List (Fin n₁)) :
    mapGen w (fun _ : Fin n₁ => j₀) (word w u) = (PresentedGroup.of j₀ : G w n₂) ^ u.length := by
  rw [mapGen_word, word, List.map_map]
  have h : (u.map ((fun i => (PresentedGroup.of i : G w n₂)) ∘ fun _ => j₀)) =
      List.replicate u.length (PresentedGroup.of j₀ : G w n₂) := by
    rw [← List.map_const']
    rfl
  rw [h, List.prod_replicate]

/-- Word transformation `(u, v) ↦ (inl u ++ inr hw, inl v)` in `Fin (n + r)`. -/
def padL (hword : List (Fin r)) (u : List (Fin n)) : List (Fin (n + r)) :=
  u.map leftIdx ++ hword.map rightIdx

/-- Reversed-order variant `(u, v) ↦ (inr hw ++ inl u, inl v)`. -/
def padLRev (hword : List (Fin r)) (u : List (Fin n)) : List (Fin (n + r)) :=
  hword.map rightIdx ++ u.map leftIdx

def padR (v : List (Fin n)) : List (Fin (n + r)) :=
  v.map leftIdx

theorem word_padL (hword : List (Fin r)) (u : List (Fin n)) :
    word w (padL hword u) = inlG w (word w u) * inrG w (word w hword) := by
  rw [padL, word_append, inlG, inrG, mapGen_word, mapGen_word]

theorem word_padLRev (hword : List (Fin r)) (u : List (Fin n)) :
    word w (padLRev hword u) = inrG w (word w hword) * inlG w (word w u) := by
  rw [padLRev, word_append, inlG, inrG, mapGen_word, mapGen_word]

theorem word_padR (v : List (Fin n)) :
    word w (padR (r := r) v) = inlG w (word w v) := by
  rw [padR, inlG, mapGen_word]

/-- Finite-quotient preservation (both directions, right-product orientation). -/
theorem marker_finQuot_iff (hn : 0 < n) {hword : List (Fin r)}
    (hres : word w hword ∈ FinResidual (G w r)) (u v : List (Fin n)) :
    (∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G w (n + r) →* Q),
        φ (word w (padL hword u)) ≠ φ (word w (padR v))) ↔
      (∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G w n →* Q),
        φ (word w u) ≠ φ (word w v)) := by
  constructor
  · rintro ⟨Q, _, _, φ, hne⟩
    refine ⟨Q, inferInstance, inferInstance, φ.comp (inlG w), fun heq => hne ?_⟩
    rw [word_padL, word_padR, map_mul]
    have hh : φ (inrG w (word w hword)) = 1 := hres Q (φ.comp (inrG w))
    rw [hh, mul_one]
    exact heq
  · rintro ⟨Q, _, _, φ, hne⟩
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨Q, inferInstance, inferInstance, φ.comp (extendG w i₀), fun heq => hne ?_⟩
    rw [word_padL, word_padR] at heq
    simp only [MonoidHom.comp_apply, map_mul] at heq
    have h1 : extendG (r := r) w i₀ (inlG (r := r) w (word w u)) = word w u :=
      congrArg (fun f : G w n →* G w n => f (word w u)) (extendG_inlG (r := r) w i₀)
    have h2 : extendG (r := r) w i₀ (inlG (r := r) w (word w v)) = word w v :=
      congrArg (fun f : G w n →* G w n => f (word w v)) (extendG_inlG (r := r) w i₀)
    have hh : φ (extendG (r := r) w i₀ (inrG (n := n) w (word w hword))) = 1 :=
      hres Q ((φ.comp (extendG (r := r) w i₀)).comp (inrG (n := n) w))
    rw [h1, h2, hh, mul_one] at heq
    exact heq

/-- Finite-quotient preservation (reversed product orientation `h · u`). -/
theorem marker_finQuot_iff_rev (hn : 0 < n) {hword : List (Fin r)}
    (hres : word w hword ∈ FinResidual (G w r)) (u v : List (Fin n)) :
    (∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G w (n + r) →* Q),
        φ (word w (padLRev hword u)) ≠ φ (word w (padR v))) ↔
      (∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G w n →* Q),
        φ (word w u) ≠ φ (word w v)) := by
  constructor
  · rintro ⟨Q, _, _, φ, hne⟩
    refine ⟨Q, inferInstance, inferInstance, φ.comp (inlG w), fun heq => hne ?_⟩
    rw [word_padLRev, word_padR, map_mul]
    have hh : φ (inrG w (word w hword)) = 1 := hres Q (φ.comp (inrG w))
    rw [hh, one_mul]
    exact heq
  · rintro ⟨Q, _, _, φ, hne⟩
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨Q, inferInstance, inferInstance, φ.comp (extendG w i₀), fun heq => hne ?_⟩
    rw [word_padLRev, word_padR] at heq
    simp only [MonoidHom.comp_apply, map_mul] at heq
    have h1 : extendG (r := r) w i₀ (inlG (r := r) w (word w u)) = word w u :=
      congrArg (fun f : G w n →* G w n => f (word w u)) (extendG_inlG (r := r) w i₀)
    have h2 : extendG (r := r) w i₀ (inlG (r := r) w (word w v)) = word w v :=
      congrArg (fun f : G w n →* G w n => f (word w v)) (extendG_inlG (r := r) w i₀)
    have hh : φ (extendG (r := r) w i₀ (inrG (n := n) w (word w hword))) = 1 :=
      hres Q ((φ.comp (extendG (r := r) w i₀)).comp (inrG (n := n) w))
    rw [h1, h2, hh, one_mul] at heq
    exact heq

/-- Helper: if `g ^ k = 1`, then `g ^ a = g ^ (a % k)`. -/
private theorem pow_eq_pow_mod {H : Type} [Group H] {g : H} {k : ℕ} (hk : g ^ k = 1) (a : ℕ) :
    g ^ a = g ^ (a % k) := by
  conv_lhs => rw [← Nat.div_add_mod a k]
  rw [pow_add, pow_mul, hk, one_pow, one_mul]

/-- The marked words are different in `G w (n + r)`, for all `(u, v)`. -/
theorem marker_always_distinct (hw : w ≠ []) {hword : List (Fin r)}
    (hne : word w hword ≠ 1) (hres : word w hword ∈ FinResidual (G w r))
    (u v : List (Fin n)) :
    word w (padL hword u) ≠ word w (padR v) := by
  obtain ⟨hr2, _⟩ := rank_and_length_ge_two_of_invisible w hw hne hres
  have hr : 0 < r := by omega
  intro heq
  by_cases hmod : u.length % w.length = v.length % w.length
  · -- Case 1: lengths agree mod |w|. Apply `collapseG` sending all old letters to `j₀ = 0`.
    let j₀ : Fin r := ⟨0, hr⟩
    have hmap := congrArg (collapseG w j₀) heq
    rw [word_padL, word_padR, map_mul] at hmap
    have h1 : collapseG w j₀ (inlG w (word w u)) = (PresentedGroup.of j₀ : G w r) ^ u.length := by
      have := congrArg (fun f : G w n →* G w r => f (word w u)) (collapseG_inlG w j₀)
      simpa [mapGen_const_word] using this
    have h2 : collapseG w j₀ (inlG w (word w v)) = (PresentedGroup.of j₀ : G w r) ^ v.length := by
      have := congrArg (fun f : G w n →* G w r => f (word w v)) (collapseG_inlG w j₀)
      simpa [mapGen_const_word] using this
    have hh : collapseG (n := n) w j₀ (inrG (n := n) w (word w hword)) = word w hword :=
      congrArg (fun f : G w r →* G w r => f (word w hword)) (collapseG_inrG (n := n) w j₀)
    rw [h1, h2, hh] at hmap
    have hpow := generator_pow_length_eq_one w j₀
    rw [pow_eq_pow_mod hpow u.length, pow_eq_pow_mod hpow v.length, hmod] at hmap
    exact hne (mul_eq_left.1 hmap)
  · -- Case 2: lengths differ mod |w|. Apply the cyclic length homomorphism `lenMod`.
    have hmap := congrArg (lenMod w (n + r)) heq
    rw [word_padL, word_padR, map_mul] at hmap
    have hlen_inl : ∀ t : List (Fin n),
        lenMod w (n + r) (inlG w (word w t)) = Multiplicative.ofAdd (t.length : ZMod w.length) := by
      intro t
      rw [inlG, mapGen_word, lenMod_word, List.length_map]
    have hlen_h : lenMod w (n + r) (inrG w (word w hword)) = 1 :=
      lenMod_eq_one_of_finResidual w hw (map_mem_finResidual (inrG w) hres)
    rw [hlen_inl u, hlen_inl v, hlen_h, mul_one] at hmap
    have hz : (u.length : ZMod w.length) = (v.length : ZMod w.length) :=
      Multiplicative.ofAdd.injective hmap
    have hmod' : u.length % w.length = v.length % w.length := by
      have := congrArg ZMod.val hz
      simpa [ZMod.val_natCast] using this
    exact hmod hmod'

/-- Reversed-order variant `h · u ≠ v` in `G w (n + r)`. -/
theorem marker_always_distinct_rev (hw : w ≠ []) {hword : List (Fin r)}
    (hne : word w hword ≠ 1) (hres : word w hword ∈ FinResidual (G w r))
    (u v : List (Fin n)) :
    word w (padLRev hword u) ≠ word w (padR v) := by
  obtain ⟨hr2, _⟩ := rank_and_length_ge_two_of_invisible w hw hne hres
  have hr : 0 < r := by omega
  intro heq
  by_cases hmod : u.length % w.length = v.length % w.length
  · let j₀ : Fin r := ⟨0, hr⟩
    have hmap := congrArg (collapseG w j₀) heq
    rw [word_padLRev, word_padR, map_mul] at hmap
    have h1 : collapseG w j₀ (inlG w (word w u)) = (PresentedGroup.of j₀ : G w r) ^ u.length := by
      have := congrArg (fun f : G w n →* G w r => f (word w u)) (collapseG_inlG w j₀)
      simpa [mapGen_const_word] using this
    have h2 : collapseG w j₀ (inlG w (word w v)) = (PresentedGroup.of j₀ : G w r) ^ v.length := by
      have := congrArg (fun f : G w n →* G w r => f (word w v)) (collapseG_inlG w j₀)
      simpa [mapGen_const_word] using this
    have hh : collapseG (n := n) w j₀ (inrG (n := n) w (word w hword)) = word w hword :=
      congrArg (fun f : G w r →* G w r => f (word w hword)) (collapseG_inrG (n := n) w j₀)
    rw [h1, h2, hh] at hmap
    have hpow := generator_pow_length_eq_one w j₀
    rw [pow_eq_pow_mod hpow u.length, pow_eq_pow_mod hpow v.length, hmod] at hmap
    exact hne (mul_eq_right.1 hmap)
  · have hmap := congrArg (lenMod w (n + r)) heq
    rw [word_padLRev, word_padR, map_mul] at hmap
    have hlen_inl : ∀ t : List (Fin n),
        lenMod w (n + r) (inlG w (word w t)) = Multiplicative.ofAdd (t.length : ZMod w.length) := by
      intro t
      rw [inlG, mapGen_word, lenMod_word, List.length_map]
    have hlen_h : lenMod w (n + r) (inrG w (word w hword)) = 1 :=
      lenMod_eq_one_of_finResidual w hw (map_mem_finResidual (inrG w) hres)
    rw [hlen_inl u, hlen_inl v, hlen_h, one_mul] at hmap
    have hz : (u.length : ZMod w.length) = (v.length : ZMod w.length) :=
      Multiplicative.ofAdd.injective hmap
    have hmod' : u.length % w.length = v.length % w.length := by
      have := congrArg ZMod.val hz
      simpa [ZMod.val_natCast] using this
    exact hmod hmod'

/-! ## 5. The same for magma terms and right-comb laws -/

/-- The primitive-recursive pair transformation on positive words. -/
def padPair (hword : List (Fin r)) (p : List (Fin n) × List (Fin n)) :
    List (Fin (n + r)) × List (Fin (n + r)) :=
  (padL hword p.1, padR p.2)

theorem padPair_primrec (hword : List (Fin r)) :
    Primrec (padPair (n := n) hword) := by
  have hleft : Primrec (leftIdx (n := n) (r := r)) :=
    Primrec.encode_iff.1 (by
      change Primrec (fun i : Fin n => (leftIdx (r := r) i).val)
      exact Primrec.fin_val)
  have hL : Primrec (fun u : List (Fin n) => padL hword u) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.id (hleft.comp Primrec.snd))
      (Primrec.const (hword.map rightIdx))
  have hR : Primrec (fun v : List (Fin n) => padR (r := r) v) :=
    Primrec.list_map Primrec.id (hleft.comp Primrec.snd)
  exact Primrec.pair (hL.comp Primrec.fst) (hR.comp Primrec.snd)

/-- Markers for the right-comb law of `w`. Let `hword : List (Fin
r)` be a word that is not trivial in `G w r` but trivial in all its finite quotients, and `0 <
n`. The primitive recursive map `padPair hword` sends a pair `(u,
v)` of words to a pair of magma terms in at most `n + r + 1` variables, where `var 0` is the head of
the comb:
1. finite separation is kept in both directions;
2. no pair in the image is derivable from `lawW w`;
3. the model `G w (n + r) × Fin (n + r)` with one assignment separates all pairs in the image. -/
theorem comb_marker_upgrade (hw : w ≠ []) (hn : 0 < n) {hword : List (Fin r)}
    (hne : word w hword ≠ 1) (hres : word w hword ∈ FinResidual (G w r)) :
    Primrec (padPair (n := n) hword) ∧
    (∀ p : List (Fin n) × List (Fin n), ∀ i,
      ((query (padPair hword p).1).occurs i = true → i < n + r + 1) ∧
      ((query (padPair hword p).2).occurs i = true → i < n + r + 1)) ∧
    (∀ p : List (Fin n) × List (Fin n),
      FinSepM [lawW w] (query (padPair hword p).1) (query (padPair hword p).2) ↔
        FinSepM [lawW w] (query p.1) (query p.2)) ∧
    (∀ p : List (Fin n) × List (Fin n),
      ¬ Derives [lawW w] (query (padPair hword p).1) (query (padPair hword p).2)) ∧
    (∃ (M : Type) (op : M → M → M) (γ : ℕ → M),
      MModels op [lawW w] ∧
      ∀ p : List (Fin n) × List (Fin n),
        (query (padPair hword p).1).eval op γ ≠ (query (padPair hword p).2).eval op γ) := by
  have hnr : 0 < n + r := by omega
  let i0 : Fin (n + r) := ⟨0, hnr⟩
  refine ⟨padPair_primrec hword,
    fun p i => ⟨query_occurs_lt _ i, query_occurs_lt _ i⟩,
    fun p => ?_,
    fun p => ?_,
    ⟨G w (n + r) × Fin (n + r),
      opQ (fun j : Fin (n + r) => (MonoidHom.id (G w (n + r))) (PresentedGroup.of j)),
      fun k => ((1 : G w (n + r)), asg i0 k),
      opQ_models w (MonoidHom.id (G w (n + r))),
      fun p => ?_⟩⟩
  · rw [finSep_iff w hw, finSep_iff w hw]
    exact marker_finQuot_iff w hn hres p.1 p.2
  · rw [derives_iff w hw]
    exact marker_always_distinct w hw hne hres p.1 p.2
  · intro heq
    rw [opQ_query w (MonoidHom.id _) i0, opQ_query w (MonoidHom.id _) i0] at heq
    exact marker_always_distinct w hw hne hres p.1 p.2 (Prod.ext_iff.1 heq).1

/-- If finite separation of right-comb queries over
`n` letters is not computable for the law of `w`, there is a word `hword : List (Fin n)` such that
for the marked pairs, in `2n + 1` variables, finite separation is not computable, no pair is
derivable from the law, and one model with one assignment separates all of them. -/
theorem comb_marker_upgrade_of_not_computable (hw : w ≠ [])
    (hnc : ¬ ComputablePred (fun p : List (Fin n) × List (Fin n) =>
      FinSepM [lawW w] (query p.1) (query p.2))) :
    ∃ hword : List (Fin n),
      Primrec (padPair (n := n) hword) ∧
      ¬ ComputablePred (fun p : List (Fin n) × List (Fin n) =>
        FinSepM [lawW w] (query (padPair hword p).1) (query (padPair hword p).2)) ∧
      (∀ p : List (Fin n) × List (Fin n),
        ¬ Derives [lawW w] (query (padPair hword p).1) (query (padPair hword p).2)) ∧
      (∃ (M : Type) (op : M → M → M) (γ : ℕ → M),
        MModels op [lawW w] ∧
        ∀ p : List (Fin n) × List (Fin n),
          (query (padPair hword p).1).eval op γ ≠ (query (padPair hword p).2).eval op γ) := by
  obtain ⟨hword, hne, hres⟩ := exists_invisible_word_of_not_computable w hw hnc
  obtain ⟨hn2, _⟩ := rank_and_length_ge_two_of_invisible w hw hne hres
  have hn : 0 < n := by omega
  obtain ⟨hpr, _, hiff, hnd, hmod⟩ := comb_marker_upgrade w hw hn hne hres
  refine ⟨hword, hpr, ?_, hnd, hmod⟩
  intro hcomp
  apply hnc
  have heq : (fun p : List (Fin n) × List (Fin n) => FinSepM [lawW w] (query p.1) (query p.2)) =
      (fun p => FinSepM [lawW w] (query (padPair hword p).1) (query (padPair hword p).2)) :=
    funext fun p => propext (hiff p).symm
  rwa [heq]

end DisjointMarker

/-! ## 6. The fresh letters are needed -/

section RankControls

variable {m n : ℕ} (w : List (Fin m))

/-- Failure on the same alphabet (`r = 0`): appending `hword` without disjoint marker letters
fails ordinary separation on `(u, [])` where `word w u = (word w hword)⁻¹`. -/
theorem same_alphabet_fails (hw : w ≠ []) (hword : List (Fin n)) :
    ∃ u : List (Fin n), Derives [lawW w] (query (u ++ hword)) (query ([] : List (Fin n))) := by
  obtain ⟨u, hu⟩ := word_surjective w hw (word w hword)⁻¹
  refine ⟨u, (derives_iff w hw _ _).2 ?_⟩
  rw [word_append, hu]
  simp [word]

/-- One fresh letter `z` with the marker `z · h · z^(k-1)` is not enough if `z` commutes with
`inl h` in `G w (n + 1)`: some word `u` gives a pair that is derivable from the law. -/
theorem central_one_letter_conjugate_fails (hw : w ≠ []) (hword : List (Fin n))
    (hcomm : Commute (PresentedGroup.of (Fin.last n) : G w (n + 1))
      (inlG (r := 1) w (word w hword))) :
    ∃ u : List (Fin n),
      let z : Fin (n + 1) := Fin.last n
      let conj : List (Fin (n + 1)) :=
        u.map (leftIdx (r := 1)) ++ [z] ++ hword.map (leftIdx (r := 1)) ++
          List.replicate (w.length - 1) z
      Derives [lawW w] (query conj) (query ([] : List (Fin (n + 1)))) := by
  obtain ⟨k, hk⟩ := length_succ hw
  obtain ⟨u, hu⟩ := word_surjective w hw (word w hword)⁻¹
  refine ⟨u, (derives_iff w hw _ _).2 ?_⟩
  let z : Fin (n + 1) := Fin.last n
  have hzpow : (PresentedGroup.of z : G w (n + 1)) ^ (k + 1) = 1 := by
    have := generator_pow_length_eq_one w z
    rwa [hk] at this
  have hzk : (PresentedGroup.of z : G w (n + 1)) * (PresentedGroup.of z : G w (n + 1)) ^ k = 1 := by
    simpa [pow_succ'] using hzpow
  have h1 : word w (u.map (leftIdx (r := 1)) ++ [z] ++ hword.map (leftIdx (r := 1)) ++
      List.replicate (w.length - 1) z) =
      inlG (r := 1) w (word w u) *
        (PresentedGroup.of z * inlG (r := 1) w (word w hword) * (PresentedGroup.of z) ^ k) := by
    rw [word_append, word_append, word_append, inlG, ← mapGen_word, ← mapGen_word, hk,
      Nat.add_sub_cancel]
    have hz1 : word w [z] = PresentedGroup.of z := by simp [word]
    have hzk' : word w (List.replicate k z) = (PresentedGroup.of z : G w (n + 1)) ^ k := by
      simp [word, List.map_replicate, List.prod_replicate]
    rw [hz1, hzk']
    group
  rw [h1, hcomm.eq, mul_assoc, hzk, mul_one, ← map_mul, hu, inv_mul_cancel, map_one]
  rfl

end RankControls

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Markers
