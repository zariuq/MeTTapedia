module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic.GroupRelations

/-!
# Quadratic right-comb laws, III: combinatorics of the chord diagram

* `class_even`: every residue class mod `g` holds an even number `2q` of positions, so
  `k = g · 2q`.
* The chords of a class `c` form a matching `cm` of `{0, …, 2q - 1}` (`cm_spec`, `cm_lt`,
  `cm_invol`, `cm_ne`); if no chord is an even multiple of `g`, partners have opposite parity
  (`cm_parity`).
* `even_chord_cross`: a chord that is an even multiple of `g` crosses a chord of its own class.
* `noncross_prod`: a product over a non-crossing matching whose partners are inverse is trivial,
  in any group; `comm_prod_invol`: in a commutative group any matching will do.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic

open CombLaws.ChordLemma

/-! ## Products over matchings -/

/-- Non-crossing matchings with inverse partners have trivial product. -/
theorem noncross_prod {H : Type} [Group H] (f : ℕ → H) (μ : ℕ → ℕ) :
    ∀ (L a : ℕ), (∀ t, a ≤ t → t < a + L → a ≤ μ t ∧ μ t < a + L) →
      (∀ t, a ≤ t → t < a + L → μ (μ t) = t) →
      (∀ t, a ≤ t → t < a + L → μ t ≠ t) →
      (∀ i j, a ≤ i → i < j → j < μ i → μ i < μ j → μ j < a + L → False) →
      (∀ t, a ≤ t → t < a + L → f (μ t) = (f t)⁻¹) →
      ((List.range L).map fun s => f (a + s)).prod = 1 := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a hcl hinv hne hnc hf
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  -- the partner `b` of the first position `a`
  have hb := hcl a le_rfl (by omega)
  have hba : μ a ≠ a := hne a le_rfl (by omega)
  set b := μ a with hbdef
  have hab : a < b := lt_of_le_of_ne hb.1 (Ne.symm hba)
  -- positions strictly between `a` and `b` are matched among themselves
  have inner : ∀ t, a < t → t < b → a < μ t ∧ μ t < b := by
    intro t h1 h2
    have ht := hcl t (by omega) (by omega)
    have hta : μ t ≠ a := fun h => by
      have := hinv t (by omega) (by omega)
      rw [h] at this
      omega
    have htb : μ t ≠ b := fun h => by
      have e1 := hinv t (by omega) (by omega)
      have e2 := hinv a le_rfl (by omega)
      rw [h] at e1
      rw [← hbdef] at e2
      omega
    refine ⟨by omega, ?_⟩
    by_contra hc
    exact hnc a t le_rfl h1 h2 (by omega) ht.2
  have outer : ∀ t, b < t → t < a + L → b < μ t ∧ μ t < a + L := by
    intro t h1 h2
    have ht := hcl t (by omega) h2
    have hta : μ t ≠ a := fun h => by
      have e1 := hinv t (by omega) h2
      rw [h, ← hbdef] at e1
      omega
    have htb : μ t ≠ b := fun h => by
      have e1 := hinv t (by omega) h2
      have e2 := hinv a le_rfl (by omega)
      rw [h] at e1
      rw [← hbdef] at e2
      omega
    refine ⟨?_, ht.2⟩
    by_contra hc
    have hin := inner (μ t) (by omega) (by omega)
    rw [hinv t (by omega) h2] at hin
    omega
  -- split the product at `b`
  set d := b - a with hd
  have hdL : d < L := by omega
  rw [CombLaws.CrossingFamily.prod_range_split _ L d hdL]
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [hd', List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  have e1 : ((List.range d').map ((fun s => f (a + s)) ∘ Nat.succ)).prod = 1 := by
    have := ih d' (by omega) (a + 1)
      (fun t h1 h2 => by have := inner t (by omega) (by omega); omega)
      (fun t h1 h2 => hinv t (by omega) (by omega))
      (fun t h1 h2 => hne t (by omega) (by omega))
      (fun i j h1 h2 h3 h4 h5 => hnc i j (by omega) h2 h3 h4 (by omega))
      (fun t h1 h2 => hf t (by omega) (by omega))
    rw [← this]
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    congr 1
    omega
  have e2 : ((List.range (L - (d' + 1) - 1)).map fun j => f (a + (d' + 1 + 1 + j))).prod = 1 := by
    have := ih (L - (d' + 1) - 1) (by omega) (b + 1)
      (fun t h1 h2 => by have := outer t (by omega) (by omega); omega)
      (fun t h1 h2 => hinv t (by omega) (by omega))
      (fun t h1 h2 => hne t (by omega) (by omega))
      (fun i j h1 h2 h3 h4 h5 => hnc i j (by omega) h2 h3 h4 (by omega))
      (fun t h1 h2 => hf t (by omega) (by omega))
    rw [← this]
    congr 1
    apply List.map_congr_left
    intro s _
    congr 1
    omega
  rw [e1, e2, show a + (d' + 1) = b by omega, hbdef, hf a le_rfl (by omega)]
  simp

/-- In a commutative group, any fixed-point-free matching with `f t · f (μ t) = 1` will do. -/
theorem comm_prod_invol {H : Type} [CommGroup H] (f : ℕ → H) (μ : ℕ → ℕ) (L : ℕ)
    (hμ : ∀ t < L, μ t < L) (hinv : ∀ t < L, μ (μ t) = t) (hne : ∀ t < L, μ t ≠ t)
    (hf : ∀ t < L, f t * f (μ t) = 1) : ((List.range L).map f).prod = 1 := by
  rw [← List.prod_toFinset f List.nodup_range,
    show (List.range L).toFinset = Finset.range L by ext; simp]
  exact Finset.prod_involution (fun t _ => μ t) (fun t ht => hf t (Finset.mem_range.1 ht))
    (fun t ht _ => hne t (Finset.mem_range.1 ht))
    (fun t ht => Finset.mem_range.2 (hμ t (Finset.mem_range.1 ht)))
    (fun t ht => hinv t (Finset.mem_range.1 ht))

/-- Powers of an involution on an element it inverts. -/
theorem pow_inv_apply {V : Type} [Group V] (ι : MulAut V) (hι : ∀ x, ι (ι x) = x) (y : V)
    (hy : ι y = y⁻¹) : ∀ t : ℕ, (ι ^ t) y = if Even t then y else y⁻¹
  | 0 => by simp
  | t + 1 => by
      rw [pow_succ', MulAut.mul_apply, pow_inv_apply ι hι y hy t]
      by_cases h : Even t
      · rw [ite_eq_left h, ite_eq_right (by rw [Nat.even_add_one]; exact not_not.2 h), hy]
      · rw [ite_eq_right h, ite_eq_left (by rw [Nat.even_add_one]; exact h), map_inv, hy, inv_inv]

/-! ## Counting positions -/

/-- The numbers `u` with `a < u < a + g e`, `u ≡ a (mod g)`, are the `e - 1` numbers
`a + g (t + 1)`, `t < e - 1`. -/
theorem card_class_inside (a g e : ℕ) (hg : 0 < g) :
    ((Finset.range (a + g * e)).filter fun u => a < u ∧ u ≡ a [MOD g]).card = e - 1 := by
  have key : (Finset.range (a + g * e)).filter (fun u => a < u ∧ u ≡ a [MOD g]) =
      (Finset.range (e - 1)).image fun t => a + g * (t + 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, hau, hmod⟩
      obtain ⟨δ, rfl⟩ : ∃ δ, u = a + δ := ⟨u - a, by omega⟩
      have hδ : δ ≡ 0 [MOD g] := by
        have := Nat.ModEq.add_left_cancel' a (show a + δ ≡ a + 0 [MOD g] by simpa using hmod)
        exact this
      obtain ⟨t, ht⟩ := (Nat.modEq_zero_iff_dvd).1 hδ
      subst ht
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h; simp at hau
        · exact h
      have hte : t < e := by
        by_contra hc
        have hc := not_lt.1 hc
        have : g * e ≤ g * t := Nat.mul_le_mul_left g hc
        omega
      exact ⟨t - 1, by omega, by rw [show t - 1 + 1 = t by omega]⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · have : g * (t + 1) + g ≤ g * e := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left g (by omega)
        omega
      · have : 0 < g * (t + 1) := Nat.mul_pos hg (by omega)
        omega
      · show (a + g * (t + 1)) % g = a % g
        rw [Nat.add_mul_mod_self_left]
  rw [key, Finset.card_image_of_injective _ (fun t1 t2 h => by
    have : g * (t1 + 1) = g * (t2 + 1) := by simpa using h
    have := Nat.eq_of_mul_eq_mul_left hg this
    omega), Finset.card_range]

/-! ## The chord diagram -/

section Diagram

variable {m : ℕ} {w : List (Fin m)} {d0 : Fin m} {σ : ℕ → ℕ} (hσ : Chords w d0 σ)
include hσ

/-- Each class mod `g` has an even number of positions: `k = g · 2q`. -/
theorem class_even (hk : 0 < w.length) : ∃ q, w.length = gcdC σ w.length * (2 * q) := by
  have hgpos := gcdC_pos σ hk
  obtain ⟨Q0, hQ0⟩ := gcdC_dvd_k σ w.length
  let J := (Finset.range (gcdC σ w.length * Q0)).filter fun u => u ≡ 0 [MOD gcdC σ w.length]
  have hcard : J.card = Q0 := card_class0 _ Q0 hgpos
  have hev := even_card_finset J σ
    (fun u hu => by
      simp only [J, Finset.mem_filter, Finset.mem_range] at hu ⊢
      exact ⟨by rw [← hQ0]; exact hσ.lt u (by rw [hQ0]; exact hu.1),
        (chord_cls u (by rw [hQ0]; exact hu.1)).symm.trans hu.2⟩)
    (fun u hu => by
      simp only [J, Finset.mem_filter, Finset.mem_range] at hu
      exact hσ.invol u (by rw [hQ0]; exact hu.1))
    (fun u hu => by
      simp only [J, Finset.mem_filter, Finset.mem_range] at hu
      exact hσ.ne u (by rw [hQ0]; exact hu.1))
  rw [hcard] at hev
  obtain ⟨q, hq⟩ := hev
  refine ⟨q, ?_⟩
  calc w.length = gcdC σ w.length * Q0 := hQ0
    _ = gcdC σ w.length * (2 * q) := by rw [hq]; ring

/-- Two chords of one class mod `g` cross. -/
def SameCross (σ : ℕ → ℕ) (k g : ℕ) : Prop :=
  ∃ P Q, P < Q ∧ Q < σ P ∧ σ P < σ Q ∧ σ Q < k ∧ (g : ℤ) ∣ (Q : ℤ) - P

omit hσ in
theorem chordLen_symm (p : ℕ) (hinv : σ (σ p) = p) : chordLen σ (σ p) = chordLen σ p := by
  unfold chordLen
  rw [hinv, ← Int.natAbs_neg, neg_sub]

/-- A chord that is an even multiple of `g` crosses a chord of its own class. -/
theorem even_chord_cross (hk : 0 < w.length) (p : ℕ) (hp : p < w.length)
    (h2 : 2 * gcdC σ w.length ∣ chordLen σ p) : SameCross σ w.length (gcdC σ w.length) := by
  -- take the left end of the chord
  wlog hlt : p < σ p generalizing p
  · have hlt' : σ p < σ (σ p) := by
      rw [hσ.invol p hp]
      exact lt_of_le_of_ne (not_lt.1 hlt) (hσ.ne p hp)
    exact this (σ p) (hσ.lt p hp) (by rw [chordLen_symm p (hσ.invol p hp)]; exact h2) hlt'
  by_contra hno
  set g := gcdC σ w.length with hgdef
  have hgpos : 0 < g := gcdC_pos σ hk
  obtain ⟨e, he⟩ : g ∣ σ p - p := by
    have h := gcdC_dvd_len σ w.length p hp
    have hl : chordLen σ p = σ p - p := by unfold chordLen; omega
    rw [hl] at h
    exact h
  have hσp : σ p = p + g * e := by omega
  have heven : Even e := by
    have hl : chordLen σ p = g * e := by unfold chordLen; omega
    rw [hl] at h2
    obtain ⟨r, hr⟩ := h2
    exact ⟨r, by
      have : g * e = g * (2 * r) := by rw [hr]; ring
      have := Nat.eq_of_mul_eq_mul_left hgpos this
      omega⟩
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero, add_zero] at hσp
      exact absurd hσp (hσ.ne p hp)
    · exact h
  let I := (Finset.range (p + g * e)).filter fun u => p < u ∧ u ≡ p [MOD g]
  have hcard : I.card = e - 1 := card_class_inside p g e hgpos
  have hkσ : p + g * e < w.length := by rw [← hσp]; exact hσ.lt p hp
  have hmaps : ∀ u ∈ I, σ u ∈ I := by
    intro u hu
    simp only [I, Finset.mem_filter, Finset.mem_range] at hu ⊢
    obtain ⟨hu1, hu2, hu3⟩ := hu
    have huk : u < w.length := by omega
    have hσu := hσ.lt u huk
    have hcl : σ u ≡ p [MOD g] := (chord_cls u huk).symm.trans hu3
    refine ⟨?_, ?_, hcl⟩
    · by_contra hc
      have hc := not_lt.1 hc
      have hne : σ u ≠ p + g * e := fun h => by
        have := congrArg σ h
        rw [hσ.invol u huk, ← hσp, hσ.invol p hp] at this
        omega
      apply hno
      refine ⟨p, u, hu2, by omega, by omega, hσu, ?_⟩
      exact dvd_sub_comm.1 (Nat.modEq_iff_dvd.1 hu3)
    · by_contra hc
      have hc := not_lt.1 hc
      have hne : σ u ≠ p := fun h => by
        have := congrArg σ h
        rw [hσ.invol u huk] at this
        omega
      apply hno
      refine ⟨σ u, p, lt_of_le_of_ne hc hne, by rw [hσ.invol u huk]; exact hu2,
        by rw [hσ.invol u huk, hσp]; omega, by rw [hσp]; exact hkσ, ?_⟩
      exact Nat.modEq_iff_dvd.1 hcl
  have hev := even_card_finset I σ hmaps
    (fun u hu => by
      simp only [I, Finset.mem_filter, Finset.mem_range] at hu
      exact hσ.invol u (by omega))
    (fun u hu => by
      simp only [I, Finset.mem_filter, Finset.mem_range] at hu
      exact hσ.ne u (by omega))
  rw [hcard] at hev
  obtain ⟨r, hr⟩ := heven
  obtain ⟨r', hr'⟩ := hev
  omega

/-! ### The matching of one class -/

/-- The partner of index `s` in class `c`: `σ(c + s g) = c + cm s · g`. -/
def cm (σ : ℕ → ℕ) (g c s : ℕ) : ℕ := σ (c + s * g) / g

variable (hk : 0 < w.length) {q : ℕ} (hq : w.length = gcdC σ w.length * (2 * q))
  {c : ℕ} (hc : c < gcdC σ w.length)
include hk hq hc

omit hσ hk in
theorem pos_lt (s : ℕ) (hs : s < 2 * q) : c + s * gcdC σ w.length < w.length := by
  have h1 : (s + 1) * gcdC σ w.length ≤ 2 * q * gcdC σ w.length := Nat.mul_le_mul_right _ hs
  have e : gcdC σ w.length * (2 * q) = 2 * q * gcdC σ w.length := by ring
  rw [Nat.add_mul, one_mul] at h1
  omega

omit hσ hk in
theorem cm_spec (s : ℕ) (hs : s < 2 * q) :
    σ (c + s * gcdC σ w.length) = c + cm σ (gcdC σ w.length) c s * gcdC σ w.length := by
  have hP := pos_lt hq hc s hs
  have hmod : σ (c + s * gcdC σ w.length) % gcdC σ w.length = c := by
    have := (chord_cls (σ := σ) _ hP).symm
    rw [Nat.ModEq] at this
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  unfold cm
  conv_lhs => rw [← Nat.mod_add_div' (σ (c + s * gcdC σ w.length)) (gcdC σ w.length)]
  rw [hmod]

omit hk in
theorem cm_lt (s : ℕ) (hs : s < 2 * q) : cm σ (gcdC σ w.length) c s < 2 * q := by
  have h1 := hσ.lt _ (pos_lt hq hc s hs)
  rw [cm_spec hq hc s hs] at h1
  by_contra h
  have h := not_lt.1 h
  have h2 : 2 * q * gcdC σ w.length ≤ cm σ (gcdC σ w.length) c s * gcdC σ w.length :=
    Nat.mul_le_mul_right _ h
  have e : gcdC σ w.length * (2 * q) = 2 * q * gcdC σ w.length := by ring
  omega

theorem cm_invol (s : ℕ) (hs : s < 2 * q) :
    cm σ (gcdC σ w.length) c (cm σ (gcdC σ w.length) c s) = s := by
  have h1 := cm_spec hq hc _ (cm_lt hσ hq hc s hs)
  rw [← cm_spec hq hc s hs, hσ.invol _ (pos_lt hq hc s hs)] at h1
  have hgpos := gcdC_pos σ hk
  have := Nat.eq_of_mul_eq_mul_right hgpos (show s * gcdC σ w.length =
    cm σ (gcdC σ w.length) c (cm σ (gcdC σ w.length) c s) * gcdC σ w.length by omega)
  exact this.symm

omit hk in
theorem cm_ne (s : ℕ) (hs : s < 2 * q) : cm σ (gcdC σ w.length) c s ≠ s := by
  intro h
  have := cm_spec hq hc s hs
  rw [h] at this
  exact hσ.ne _ (pos_lt hq hc s hs) this

omit hk in
theorem cm_letter (s : ℕ) (hs : s < 2 * q) :
    w.getD (c + cm σ (gcdC σ w.length) c s * gcdC σ w.length) d0 =
      w.getD (c + s * gcdC σ w.length) d0 := by
  rw [← cm_spec hq hc s hs]
  exact hσ.same _ (pos_lt hq hc s hs)

omit hσ hk in
/-- If no chord is an even multiple of `g`, partners in a class have opposite parity. -/
theorem cm_parity (hodd : ∀ p < w.length, ¬ 2 * gcdC σ w.length ∣ chordLen σ p) (s : ℕ)
    (hs : s < 2 * q) : Even s ↔ ¬ Even (cm σ (gcdC σ w.length) c s) := by
  have hP := pos_lt hq hc s hs
  have hno := hodd _ hP
  constructor
  · intro he he'
    apply hno
    obtain ⟨j, hj⟩ : Even ((cm σ (gcdC σ w.length) c s : ℤ) - s) := by
      rw [Int.even_sub]
      exact ⟨fun _ => by exact_mod_cast he, fun _ => by exact_mod_cast he'⟩
    have : ((σ (c + s * gcdC σ w.length) : ℕ) : ℤ) - ((c + s * gcdC σ w.length : ℕ) : ℤ) =
        (2 * gcdC σ w.length : ℕ) * j := by
      rw [cm_spec hq hc s hs]
      push_cast
      linear_combination (gcdC σ w.length : ℤ) * hj
    unfold chordLen
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right _ _
  · intro hne'
    by_contra he
    apply hno
    obtain ⟨j, hj⟩ : Even ((cm σ (gcdC σ w.length) c s : ℤ) - s) := by
      rw [Int.even_sub]
      constructor
      · intro h; exact absurd (by exact_mod_cast h) hne'
      · intro h; exact absurd (by exact_mod_cast h) he
    have : ((σ (c + s * gcdC σ w.length) : ℕ) : ℤ) - ((c + s * gcdC σ w.length : ℕ) : ℤ) =
        (2 * gcdC σ w.length : ℕ) * j := by
      rw [cm_spec hq hc s hs]
      push_cast
      linear_combination (gcdC σ w.length : ℤ) * hj
    unfold chordLen
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right _ _

/-- Without a crossing in one class, the matching of a class is non-crossing. -/
theorem cm_noncross (hno : ¬ SameCross σ w.length (gcdC σ w.length)) (i j : ℕ) (h1 : i < j)
    (h2 : j < cm σ (gcdC σ w.length) c i) (h3 : cm σ (gcdC σ w.length) c i <
      cm σ (gcdC σ w.length) c j) (h4 : cm σ (gcdC σ w.length) c j < 2 * q) : False := by
  have hgpos := gcdC_pos σ hk
  have hi : i < 2 * q := by omega
  have hj : j < 2 * q := by omega
  apply hno
  have m1 : i * gcdC σ w.length < j * gcdC σ w.length := Nat.mul_lt_mul_of_pos_right h1 hgpos
  have m2 : j * gcdC σ w.length < cm σ (gcdC σ w.length) c i * gcdC σ w.length :=
    Nat.mul_lt_mul_of_pos_right h2 hgpos
  have m3 : cm σ (gcdC σ w.length) c i * gcdC σ w.length <
      cm σ (gcdC σ w.length) c j * gcdC σ w.length := Nat.mul_lt_mul_of_pos_right h3 hgpos
  refine ⟨c + i * gcdC σ w.length, c + j * gcdC σ w.length, by omega, ?_, ?_, ?_, ?_⟩
  · rw [cm_spec hq hc i hi]; omega
  · rw [cm_spec hq hc i hi, cm_spec hq hc j hj]; omega
  · exact hσ.lt _ (pos_lt hq hc j hj)
  · exact ⟨(j : ℤ) - i, by push_cast; ring⟩

end Diagram

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic
