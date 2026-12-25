module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic.Cases

/-!
# Quadratic right-comb laws, V: the statement for words in which each letter occurs twice

`exists_chords` builds the chord diagram from the letter counts, so the results of
`CombLaws.Quadratic.Cases` hold for every nonempty word `w` with `w.count i = 2` for each letter `i` of `w`:

* `quadratic_law_resFin`: every `G_w(N)` is residually finite;
* `quadratic_law_finSep_iff`: for `x = x · w(ȳ)`, a finite model separates `s` and `t` iff the law
  does not derive `s = t` — on every identity, so finite separation is decidable (derivability is
  r.e., finite separation is r.e., and they are complementary).

The examples instantiate the three cases of the proof: `x y x z y z` (a chord of length 2 with
`g = 1`: finite case), `x y z x u z y u` (two crossing chords of one class, all chords odd:
abelian case), and `x x` (no crossing: free case).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic

open Magma

variable {m : ℕ}

theorem count_eq_card (w : List (Fin m)) (d0 : Fin m) (ℓ : Fin m) :
    w.count ℓ = ((Finset.range w.length).filter fun q => w.getD q d0 = ℓ).card := by
  have hw : w = (List.range w.length).map fun q => w.getD q d0 := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  have e1 : w.count ℓ = ((List.range w.length).filter fun q => w.getD q d0 = ℓ).length := by
    conv_lhs => rw [hw]
    rw [List.count, List.countP_map, List.countP_eq_length_filter]
    congr 1
  rw [e1, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext q
  simp

/-- The chord diagram of a word in which each letter occurs twice. -/
theorem exists_chords (w : List (Fin m)) (d0 : Fin m) (h2 : ∀ i ∈ w, w.count i = 2) :
    ∃ σ : ℕ → ℕ, Chords w d0 σ := by
  have hS : ∀ p < w.length,
      ((Finset.range w.length).filter fun q => w.getD q d0 = w.getD p d0).card = 2 := by
    intro p hp
    rw [← count_eq_card]
    apply h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    exact List.getElem_mem hp
  have hmem : ∀ p < w.length, ∀ q, q ∈ ((Finset.range w.length).filter fun q =>
      w.getD q d0 = w.getD p d0) ↔ q < w.length ∧ w.getD q d0 = w.getD p d0 := by
    intro p _ q
    simp
  have hex : ∀ p, ∃ q, p < w.length → q < w.length ∧ q ≠ p ∧ w.getD q d0 = w.getD p d0 := by
    intro p
    by_cases hp : p < w.length
    · obtain ⟨x, y, hxy, hxyS⟩ := Finset.card_eq_two.1 (hS p hp)
      have hpS := (hmem p hp p).2 ⟨hp, rfl⟩
      have hxS := (hmem p hp x).1 (by rw [hxyS]; simp)
      have hyS := (hmem p hp y).1 (by rw [hxyS]; simp)
      rw [hxyS] at hpS
      rcases Finset.mem_insert.1 hpS with h | h
      · exact ⟨y, fun _ => ⟨hyS.1, by rw [h]; exact Ne.symm hxy, hyS.2⟩⟩
      · rw [Finset.mem_singleton] at h
        exact ⟨x, fun _ => ⟨hxS.1, by rw [h]; exact hxy, hxS.2⟩⟩
    · exact ⟨p, fun h => absurd h hp⟩
  choose σ hσ using hex
  have huniq : ∀ p < w.length, ∀ q < w.length, w.getD q d0 = w.getD p d0 → q = p ∨ q = σ p := by
    intro p hp q hq hl
    obtain ⟨x, y, hxy, hxyS⟩ := Finset.card_eq_two.1 (hS p hp)
    have inS : ∀ r, r < w.length → w.getD r d0 = w.getD p d0 → r = x ∨ r = y := fun r hr hrl => by
      have := (hmem p hp r).2 ⟨hr, hrl⟩
      rw [hxyS] at this
      simpa using this
    have h1 := inS p hp rfl
    have h2 := inS q hq hl
    have h3 := inS (σ p) (hσ p hp).1 (hσ p hp).2.2
    have h4 := (hσ p hp).2.1
    omega
  refine ⟨σ, fun p hp => (hσ p hp).1, fun p hp => ?_, fun p hp => (hσ p hp).2.1,
    fun p hp => (hσ p hp).2.2, huniq⟩
  have hσp := hσ p hp
  have hσσ := hσ (σ p) hσp.1
  rcases huniq p hp (σ (σ p)) hσσ.1 (by rw [hσσ.2.2, hσp.2.2]) with h | h
  · exact h
  · exact absurd h hσσ.2.1

/-- Every `G_w(N)` is residually finite when each letter of `w` occurs exactly twice. -/
theorem quadratic_law_resFin (w : List (Fin m)) (hne : w ≠ []) (h2 : ∀ i ∈ w, w.count i = 2)
    (N : ℕ) : ResFin (G w N) := by
  obtain ⟨d0, _⟩ := List.exists_mem_of_ne_nil w hne
  obtain ⟨σ, hσ⟩ := exists_chords w d0 h2
  exact quadratic_resFin w d0 σ hσ (List.length_pos_of_ne_nil hne) N

/-- Every right-comb law `x = x · w(ȳ)` in which each letter of `w` occurs exactly twice has the
finite separation property. -/
theorem quadratic_law_finSep_iff (w : List (Fin m)) (hne : w ≠ [])
    (h2 : ∀ i ∈ w, w.count i = 2) (s t : MagmaTerm) :
    FinSepM [lawW w] s t ↔ ¬ Derives [lawW w] s t := by
  obtain ⟨d0, _⟩ := List.exists_mem_of_ne_nil w hne
  obtain ⟨σ, hσ⟩ := exists_chords w d0 h2
  exact quadratic_finSep_iff w d0 σ hσ (List.length_pos_of_ne_nil hne) s t

/-! ## The three cases, instantiated -/

/-- Finite case: `x y x z y z` (the chord of `x` has length 2, `g = 1`). -/
theorem example_finite (s t : MagmaTerm) :
    FinSepM [lawW ([0, 1, 0, 2, 1, 2] : List (Fin 3))] s t ↔
      ¬ Derives [lawW ([0, 1, 0, 2, 1, 2] : List (Fin 3))] s t :=
  quadratic_law_finSep_iff _ (by simp) (by decide) s t

/-- Abelian case: `x y z x u z y u` (chords of lengths 3, 5, 3, 3; the first two cross). -/
theorem example_abelian (s t : MagmaTerm) :
    FinSepM [lawW ([0, 1, 2, 0, 3, 2, 1, 3] : List (Fin 4))] s t ↔
      ¬ Derives [lawW ([0, 1, 2, 0, 3, 2, 1, 3] : List (Fin 4))] s t :=
  quadratic_law_finSep_iff _ (by simp) (by decide) s t

/-- Free case: `x x`. -/
theorem example_free (s t : MagmaTerm) :
    FinSepM [lawW ([0, 0] : List (Fin 1))] s t ↔ ¬ Derives [lawW ([0, 0] : List (Fin 1))] s t :=
  quadratic_law_finSep_iff _ (by simp) (by decide) s t

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic
