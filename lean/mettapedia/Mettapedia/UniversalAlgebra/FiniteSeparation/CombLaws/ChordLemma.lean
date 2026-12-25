module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The chord lemma

A perfect matching of `{0, …, k-1}` is a fixed-point-free involution `σ`. Let `g` be such that
every chord `{i, σ i}` joins two positions congruent mod `g`, `g ∣ k`, and `g` is maximal in the
sense that `2g` does not divide `k` together with every chord length (this holds for
`g = gcd(chord lengths, k)`).

**Chord lemma** (`chord_lemma`): for every `r` not divisible by `g` there are crossing chords
`i < j < σ i < σ j` with `j - i ≡ ±r (mod g)`.

Proof: otherwise, for a chord `i < σ i`, the positions inside it of the class of `i + r` are
mapped into themselves by `σ` (a chord leaving them would cross `{i, σ i}` with offset `±r`); `σ`
is a fixed-point-free involution there, so their number `(σ i - i)/g` is even. Each class has
`k/g` positions, also matched among themselves, so `k/g` is even. Then `2g` divides `k` and every
chord length — contradicting maximality.

This is the combinatorial step behind the classification of the groups `G_w(n)` of quadratic
right-comb laws: the kernel is a direct product of `g` copies of one group.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.ChordLemma

/-- A finite type with a fixed-point-free involution has even cardinality. -/
theorem even_card_of_invol {α : Type} [Fintype α] [DecidableEq α] (f : α → α)
    (hf : ∀ x, f (f x) = x) (hfix : ∀ x, f x ≠ x) : Even (Fintype.card α) := by
  have hit : f^[2 ^ 1] = id := by
    funext x
    simp [hf]
  have := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 2) (n := 1) (hp := ⟨Nat.prime_two⟩) hit
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => hfix x.1 x.2⟩
  rw [h0] at this
  exact Nat.even_iff.2 this

/-- A finset with a fixed-point-free involution has even cardinality. -/
theorem even_card_finset (S : Finset ℕ) (f : ℕ → ℕ) (hS : ∀ x ∈ S, f x ∈ S)
    (hf : ∀ x ∈ S, f (f x) = x) (hfix : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  have := even_card_of_invol (α := S) (fun x => ⟨f x.1, hS x.1 x.2⟩)
    (fun x => Subtype.ext (hf x.1 x.2)) (fun x h => hfix x.1 x.2 (congrArg Subtype.val h))
  simpa using this

/-- The numbers `u` with `a < u < a + g e` and `u ≡ a + ρ (mod g)`, for `0 < ρ < g`, are the `e`
numbers `a + ρ + g t`, `t < e`. -/
theorem card_residue (a g e ρ : ℕ) (hρ0 : 0 < ρ) (hρg : ρ < g) :
    ((Finset.range (a + g * e)).filter fun u => a < u ∧ u ≡ a + ρ [MOD g]).card = e := by
  have hg : 0 < g := by omega
  have key : (Finset.range (a + g * e)).filter (fun u => a < u ∧ u ≡ a + ρ [MOD g]) =
      (Finset.range e).image fun t => a + ρ + g * t := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, hau, hmod⟩
      obtain ⟨δ, rfl⟩ : ∃ δ, u = a + δ := ⟨u - a, by omega⟩
      have hδ : δ ≡ ρ [MOD g] := Nat.ModEq.add_left_cancel' a hmod
      have hδmod : δ % g = ρ := by rw [hδ]; exact Nat.mod_eq_of_lt hρg
      refine ⟨δ / g, ?_, ?_⟩
      · have h1 := Nat.div_add_mod δ g
        rw [hδmod] at h1
        by_contra hc
        have hc := not_lt.1 hc
        have : g * e ≤ g * (δ / g) := Nat.mul_le_mul_left g hc
        omega
      · have h1 := Nat.div_add_mod δ g
        rw [hδmod] at h1
        omega
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, by omega, ?_⟩
      · have : g * t + g ≤ g * e := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left g ht
        omega
      · show (a + ρ + g * t) % g = (a + ρ) % g
        rw [Nat.add_mul_mod_self_left]
  rw [key, Finset.card_image_of_injective _ (fun t1 t2 h => by
    have : g * t1 = g * t2 := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hg this), Finset.card_range]

/-- The numbers `u < g q` with `u ≡ 0 (mod g)` are the `q` numbers `g t`, `t < q`. -/
theorem card_class0 (g q : ℕ) (hg : 0 < g) :
    ((Finset.range (g * q)).filter fun u => u ≡ 0 [MOD g]).card = q := by
  have key : (Finset.range (g * q)).filter (fun u => u ≡ 0 [MOD g]) =
      (Finset.range q).image fun t => g * t := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, hmod⟩
      have hdvd : g ∣ u := (Nat.modEq_zero_iff_dvd).1 hmod
      obtain ⟨t, rfl⟩ := hdvd
      exact ⟨t, by
        by_contra hc
        have hc := not_lt.1 hc
        have : g * q ≤ g * t := Nat.mul_le_mul_left g hc
        omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, (Nat.modEq_zero_iff_dvd).2 ⟨t, rfl⟩⟩
      exact Nat.mul_lt_mul_of_pos_left ht hg
  rw [key, Finset.card_image_of_injective _ (fun t1 t2 h => Nat.eq_of_mul_eq_mul_left hg h),
    Finset.card_range]

/-- The chord lemma. -/
theorem chord_lemma (k g : ℕ) (σ : ℕ → ℕ) (hσk : ∀ i < k, σ i < k)
    (hinv : ∀ i < k, σ (σ i) = i) (hfix : ∀ i < k, σ i ≠ i) (hgpos : 0 < g)
    (hcls : ∀ i < k, i ≡ σ i [MOD g]) (hgk : g ∣ k)
    (hmax : ¬ ((∀ i < k, i ≡ σ i [MOD 2 * g]) ∧ 2 * g ∣ k))
    (r : ℕ) (hr : ¬ g ∣ r) :
    ∃ i j, i < k ∧ j < k ∧ i < j ∧ j < σ i ∧ σ i < σ j ∧
      (j - i ≡ r [MOD g] ∨ j - i + r ≡ 0 [MOD g]) := by
  by_contra H
  simp only [not_exists, not_and, not_or] at H
  apply hmax
  -- the representative of `r` in `(0, g)`
  set ρ := r % g with hρdef
  have hρ0 : 0 < ρ := Nat.pos_of_ne_zero fun h => hr (Nat.dvd_of_mod_eq_zero h)
  have hρg : ρ < g := Nat.mod_lt r hgpos
  have hρr : ρ ≡ r [MOD g] := Nat.mod_modEq r g
  -- every chord length is a multiple of `2g`
  have chord_even : ∀ i < k, i < σ i → i ≡ σ i [MOD 2 * g] := by
    intro i hi hlt
    obtain ⟨e, he⟩ : g ∣ σ i - i := (Nat.modEq_iff_dvd' hlt.le).1 (hcls i hi)
    have hσi : σ i = i + g * e := by omega
    let I := (Finset.range (i + g * e)).filter fun u => i < u ∧ u ≡ i + ρ [MOD g]
    have hcard : I.card = e := card_residue i g e ρ hρ0 hρg
    have hmapsto : ∀ u ∈ I, σ u ∈ I := by
      intro u hu
      simp only [I, Finset.mem_filter, Finset.mem_range] at hu ⊢
      obtain ⟨hu1, hu2, hu3⟩ := hu
      have huk : u < k := by have := hσk i hi; omega
      have hσu := hσk u huk
      have hcl : σ u ≡ i + ρ [MOD g] := (hcls u huk).symm.trans hu3
      refine ⟨?_, ?_, hcl⟩
      · -- σ u < σ i
        by_contra hc
        have hc := not_lt.1 hc
        have hne : σ u ≠ σ i := fun h => by
          have := congrArg σ h
          rw [hinv u huk, hinv i hi] at this
          omega
        have hlt2 : σ i < σ u := lt_of_le_of_ne (by omega) (Ne.symm hne)
        have := H i u hi huk hu2 (by omega) hlt2
        apply this.1
        have : u - i ≡ ρ [MOD g] := by
          have h1 : u ≡ i + ρ [MOD g] := hu3
          have h2 : u - i + i = u := Nat.sub_add_cancel hu2.le
          rw [← h2] at h1
          rw [add_comm i ρ] at h1
          exact Nat.ModEq.add_right_cancel' i h1
        exact this.trans hρr
      · -- i < σ u
        by_contra hc
        have hc := not_lt.1 hc
        have hne : σ u ≠ i := fun h => by
          have := congrArg σ h
          rw [hinv u huk] at this
          omega
        have hlt2 : σ u < i := lt_of_le_of_ne hc hne
        have hσσu : σ (σ u) = u := hinv u huk
        have := H (σ u) i hσu hi hlt2 (by rw [hσσu]; exact hu2) (by rw [hσσu]; omega)
        apply this.2
        -- i - σ u + r ≡ 0, since σ u ≡ i + ρ
        have h1 : σ u + (i - σ u) = i := Nat.add_sub_cancel' hlt2.le
        have h2 : i + ρ + (i - σ u) ≡ i [MOD g] := by
          have := Nat.ModEq.add_right (i - σ u) hcl.symm
          rw [h1] at this
          exact this
        have h3 : ρ + (i - σ u) ≡ 0 [MOD g] := by
          have : i + (ρ + (i - σ u)) ≡ i + 0 [MOD g] := by
            rw [← add_assoc, add_zero]
            exact h2
          exact Nat.ModEq.add_left_cancel' i this
        have h4 : i - σ u + r ≡ ρ + (i - σ u) [MOD g] := by
          rw [add_comm ρ]
          exact Nat.ModEq.add_left (i - σ u) hρr.symm
        exact h4.trans h3
    have hinvI : ∀ u ∈ I, σ (σ u) = u := by
      intro u hu
      simp only [I, Finset.mem_filter, Finset.mem_range] at hu
      exact hinv u (by have := hσk i hi; omega)
    have hfixI : ∀ u ∈ I, σ u ≠ u := by
      intro u hu
      simp only [I, Finset.mem_filter, Finset.mem_range] at hu
      exact hfix u (by have := hσk i hi; omega)
    have hev := even_card_finset I σ hmapsto hinvI hfixI
    rw [hcard] at hev
    obtain ⟨e', he'⟩ := hev
    rw [Nat.ModEq, hσi]
    have : g * e = 2 * g * e' := by rw [he']; ring
    rw [this, Nat.add_mul_mod_self_left]
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases lt_or_gt_of_ne (hfix i hi).symm with hlt | hlt
    · exact chord_even i hi hlt
    · have := chord_even (σ i) (hσk i hi) (by rw [hinv i hi]; exact hlt)
      rw [hinv i hi] at this
      exact this.symm
  · -- the class of `0` has `k/g` positions, matched among themselves
    obtain ⟨q, hq⟩ := hgk
    let J := (Finset.range (g * q)).filter fun u => u ≡ 0 [MOD g]
    have hcard : J.card = q := card_class0 g q hgpos
    have hJ : ∀ u ∈ J, σ u ∈ J := by
      intro u hu
      simp only [J, Finset.mem_filter, Finset.mem_range] at hu ⊢
      exact ⟨by rw [← hq]; exact hσk u (by rw [hq]; exact hu.1),
        (hcls u (by rw [hq]; exact hu.1)).symm.trans hu.2⟩
    have hev := even_card_finset J σ hJ
      (fun u hu => by
        simp only [J, Finset.mem_filter, Finset.mem_range] at hu
        exact hinv u (by rw [hq]; exact hu.1))
      (fun u hu => by
        simp only [J, Finset.mem_filter, Finset.mem_range] at hu
        exact hfix u (by rw [hq]; exact hu.1))
    rw [hcard] at hev
    obtain ⟨q', hq'⟩ := hev
    exact ⟨q', by rw [hq, hq']; ring⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.ChordLemma
