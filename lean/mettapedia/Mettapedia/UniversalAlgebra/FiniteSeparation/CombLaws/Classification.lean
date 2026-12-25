module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic.LettersAtMostTwice
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.MirrorAndRotation

/-!
# Comb laws with the finite separation property

For a nonempty word `w`, the single law `x = x · w(ȳ)` (a right comb) has the finite separation property — a finite model separates `s` and `t` iff the law does not derive `s = t` — when

* some letter of `w` occurs exactly once (`G_w` is cyclic), or
* each letter occurs at most twice (`CombLaws.Quadratic.LettersAtMostTwice`), or
* `w` is a power of one letter (`G_w` is a free product of cyclic groups, `CombLaws.PowerLaws`)

(`comb_finSep_iff`). Mirroring products (`x ⋆ y ↦ y ⋆ x`) preserves both finite separation and
derivability (`derives_mirror`), so the same holds for the left combs `x = w(ȳ) · x`
(`mirrorComb_finSep_iff`). Every law of the Equational Theories Project of either form is of one of
these kinds (`CombLaws.EquationalTheoriesProject`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic

open Magma Encodings.BinaryConstantFree Magma.MirrorAndRotation

theorem mirrorLaws_mirrorLaws (E : List (MagmaTerm × MagmaTerm)) : mirrorLaws (mirrorLaws E) = E := by
  simp [mirrorLaws, List.map_map, Function.comp_def, mirror_mirror]

theorem derives_mirror_of (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) (h : Derives E s t) :
    Derives (mirrorLaws E) s.mirror t.mirror := by
  rw [derives_iff_valid] at h ⊢
  intro M op hM γ
  have hM' : MModels (fun x y => op y x) E := by
    intro r hr δ
    have := hM (r.1.mirror, r.2.mirror) (List.mem_map_of_mem hr) δ
    have e1 := eval_mirror (fun x y => op y x) δ r.1
    have e2 := eval_mirror (fun x y => op y x) δ r.2
    simp only at this e1 e2
    rw [← e1, ← e2]
    exact this
  have := h M (fun x y => op y x) hM' γ
  calc s.mirror.eval op γ = s.eval (fun x y => op y x) γ := eval_mirror (fun x y => op y x) γ s
    _ = t.eval (fun x y => op y x) γ := this
    _ = t.mirror.eval op γ := (eval_mirror (fun x y => op y x) γ t).symm

/-- Derivability is invariant under mirroring. -/
theorem derives_mirror (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    Derives E s t ↔ Derives (mirrorLaws E) s.mirror t.mirror := by
  refine ⟨derives_mirror_of E s t, fun h => ?_⟩
  have := derives_mirror_of _ _ _ h
  rwa [mirrorLaws_mirrorLaws, mirror_mirror, mirror_mirror] at this

variable {m : ℕ}

/-- The relators of a power word do not depend on its letter. -/
theorem rels_replicate (k N : ℕ) (ℓ : Fin m) :
    rels (List.replicate k ℓ) N = rels (List.replicate k (0 : Fin 1)) N := by
  ext x
  simp only [rels, Set.mem_range, List.map_replicate, List.prod_replicate]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun _ => a ℓ, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨fun _ => a 0, rfl⟩

theorem replicate_resFin {k : ℕ} (hk : 0 < k) (ℓ : Fin m) (N : ℕ) :
    ResFin (G (List.replicate k ℓ) N) := by
  have h := resFin_powerLaw hk N
  unfold G at h ⊢
  rw [rels_replicate]
  exact h

/-- If every `G_w(N)` is residually finite, the law of `w` has the finite separation property. -/
theorem finSepM_iff_not_derives_of_resFin (w : List (Fin m)) (hw : w ≠ []) (hR : ∀ N, ResFin (G w N))
    (s t : MagmaTerm) : FinSepM [lawW w] s t ↔ ¬ Derives [lawW w] s t := by
  have hC := (finite_theory_iff_all_resFin w hw).2 hR
  constructor
  · rintro ⟨M, _, op, hM, γ, hne⟩ hd
    exact hne (sound hd op hM γ)
  · intro hnd
    by_contra hns
    exact hnd (hC s t hns)

/-- The three kinds of words covered. -/
def CombCovered (w : List (Fin m)) : Prop :=
  (∃ ℓ, w.count ℓ = 1) ∨ (∀ i ∈ w, w.count i ≤ 2) ∨ (∃ ℓ, ∀ i ∈ w, i = ℓ)

instance (w : List (Fin m)) : Decidable (CombCovered w) := by
  unfold CombCovered
  infer_instance

/-- The right combs `x = x · w(ȳ)` of the three kinds have the finite separation property. -/
theorem comb_finSep_iff (w : List (Fin m)) (hne : w ≠ []) (hw : CombCovered w) (s t : MagmaTerm) :
    FinSepM [lawW w] s t ↔ ¬ Derives [lawW w] s t := by
  rcases hw with ⟨ℓ, hℓ⟩ | h2 | ⟨ℓ, hℓ⟩
  · exact finSepM_iff_not_derives_of_resFin w hne (once_resFin w ℓ hℓ) s t
  · exact atMostTwice_finSep_iff w hne h2 s t
  · have hrep : w = List.replicate w.length ℓ := List.eq_replicate_iff.2 ⟨rfl, hℓ⟩
    have hk : 0 < w.length := List.length_pos_of_ne_nil hne
    refine finSepM_iff_not_derives_of_resFin w hne (fun N => ?_) s t
    rw [hrep]
    exact replicate_resFin hk ℓ N

/-- So do the left combs `x = w(ȳ) · x`, by mirroring. -/
theorem mirrorComb_finSep_iff (w : List (Fin m)) (hne : w ≠ []) (hw : CombCovered w) (s t : MagmaTerm) :
    FinSepM (mirrorLaws [lawW w]) s t ↔ ¬ Derives (mirrorLaws [lawW w]) s t := by
  rw [finSepM_mirror, derives_mirror, mirrorLaws_mirrorLaws]
  exact comb_finSep_iff w hne hw s.mirror t.mirror

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic
