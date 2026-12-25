module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic.Words

/-!
# Quadratic right-comb laws, VI: letters occurring once, and the class "at most twice"

If some letter occurs exactly once in `w`, its relator makes every generator equal to `y₀`, so
`G_w(N+1)` is a quotient of `ℤ/|w|`, finite, hence residually finite (`once_resFin`). With
`CombLaws.Quadratic.Words` this covers every word in which each letter occurs at most twice
(`atMostTwice_finSep_iff`): for the single law `x = x · w(ȳ)`, finite separation coincides with
non-derivability on every identity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic

open Magma CombLaws.FreeGroups
open CombLaws.CrossingLaw (cycHom cycHom_gen)

variable {m : ℕ}

/-- A letter occurring once makes every generator equal to `y₀`. -/
theorem gen_eq_y0 (w : List (Fin m)) (ℓ : Fin m) (hℓ : w.count ℓ = 1) {N : ℕ}
    (h : Fin (N + 1)) : (PresentedGroup.of h : G w (N + 1)) = y0 w N := by
  obtain ⟨p0, hp0⟩ := Finset.card_eq_one.1 ((count_eq_card w ℓ ℓ).symm.trans hℓ)
  have hmem : ∀ q, q < w.length ∧ w.getD q ℓ = ℓ ↔ q = p0 := fun q => by
    have := Finset.ext_iff.1 hp0 q
    simpa using this
  have hp0k : p0 < w.length := ((hmem p0).2 rfl).1
  have h1 := relZ w ℓ (Function.update (fun _ => (0 : Fin (N + 1))) ℓ h)
  rw [prod_range_sparse _ w.length 1 ![p0] (fun i j hij => absurd hij (by fin_cases i; fin_cases j; simp))
    (fun i => by fin_cases i; simpa using hp0k)
    (fun q hq hne => by
      have hq' : w.getD q ℓ ≠ ℓ := fun he => hne 0 (by simpa using ((hmem q).1 ⟨hq, he⟩).symm)
      simp only [Function.update_of_ne hq', Z_generator])] at h1
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, ((hmem p0).2 rfl).2, Function.update_self] at h1
  have h2 := Z_conj w h p0 (-(p0 : ℤ))
  rw [h1, show (p0 : ℤ) + -p0 = 0 by ring, Z_zero] at h2
  have h3 : PresentedGroup.of h * (y0 w N)⁻¹ = 1 := by rw [← h2]; group
  exact mul_inv_eq_one.1 h3

/-- A letter occurring once: `G_w(N)` is finite, hence residually finite. -/
theorem once_resFin (w : List (Fin m)) (ℓ : Fin m) (hℓ : w.count ℓ = 1) (N : ℕ) :
    ResFin (G w N) := by
  cases N with
  | zero =>
      intro g hg
      exact absurd (trivial_zero g) hg
  | succ N =>
      have hk : 0 < w.length := by
        rcases Nat.eq_zero_or_pos w.length with h | h
        · rw [List.length_eq_zero_iff] at h
          rw [h] at hℓ
          simp at hℓ
        · exact h
      have : NeZero w.length := ⟨hk.ne'⟩
      have hsurj : Function.Surjective (cycHom w.length (y0 w N) (y0_pow w)) := by
        rw [← MonoidHom.range_eq_top, eq_top_iff,
          ← PresentedGroup.closure_range_of (rels w (N + 1)), Subgroup.closure_le]
        rintro _ ⟨h, rfl⟩
        exact ⟨Multiplicative.ofAdd 1, by rw [cycHom_gen, gen_eq_y0 w ℓ hℓ h]⟩
      have : Finite (Multiplicative (ZMod w.length)) :=
        Finite.of_equiv (ZMod w.length) Multiplicative.ofAdd
      have : Finite (G w (N + 1)) := Finite.of_surjective _ hsurj
      exact resFin_of_residuallyFinite _

/-- Every right-comb law in which each letter occurs at most twice has the finite separation
property. -/
theorem atMostTwice_finSep_iff (w : List (Fin m)) (hne : w ≠ [])
    (h2 : ∀ i ∈ w, w.count i ≤ 2) (s t : MagmaTerm) :
    FinSepM [lawW w] s t ↔ ¬ Derives [lawW w] s t := by
  by_cases hall : ∀ i ∈ w, w.count i = 2
  · exact quadratic_law_finSep_iff w hne hall s t
  · simp only [not_forall] at hall
    obtain ⟨ℓ, hℓw, hℓ⟩ := hall
    have h1 : w.count ℓ = 1 := by
      have := h2 ℓ hℓw
      have := List.count_pos_iff.2 hℓw
      omega
    have hC := (finite_theory_iff_all_resFin w hne).2 (once_resFin w ℓ h1)
    constructor
    · rintro ⟨M, _, op, hM, γ, hne'⟩ hd
      exact hne' (sound hd op hM γ)
    · intro hnd
      by_contra hns
      exact hnd (hC s t hns)

/-- Example: `x y y` (the letter `x` occurs once). -/
theorem example_once (s t : MagmaTerm) :
    FinSepM [lawW ([0, 1, 1] : List (Fin 2))] s t ↔ ¬ Derives [lawW ([0, 1, 1] : List (Fin 2))] s t :=
  atMostTwice_finSep_iff _ (by simp) (by decide) s t

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic
