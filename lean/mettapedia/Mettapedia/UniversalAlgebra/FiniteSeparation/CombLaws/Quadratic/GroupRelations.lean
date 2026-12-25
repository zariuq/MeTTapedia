module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.ChordLemma
public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.CrossingFamily
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Quadratic right-comb laws, I: relations in the group

Let every letter of `w` occur exactly twice, and let `σ` send each position to the other position
of its letter (`Chords`): a perfect matching of the `k = |w|` positions, the chord diagram of `w`.
In `G = G_w(N+1)` put `y₀ = y_0` and `Z_{j,i} = y₀^i y_j y₀^{-(i+1)}` (`i ∈ ℤ`). Every relator
becomes `∏_{p<k} Z_{a(w_p), p} = 1` (`relZ`). With `g = gcd(k, chord lengths)` (`gcdC`):

* `Z_wrap`: `Z_{j,i+g} = Z_{j,i}⁻¹`, by Bezout over the chord lengths;
* `Z_sq`: if some chord length is an even multiple of `g`, every `Z` is an involution;
* `cross_commute`: `Z_{j,0}` and `Z_{j',r}` commute whenever `g ∤ r` — by the chord lemma;
* `same_commute`: if two chords whose left ends are congruent mod `g` cross, all `Z_{j,0}`
  commute with each other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic

/-! ## Sparse products -/

/-- A product over `range k` whose factors are trivial outside the increasing positions `P`. -/
theorem prod_range_sparse {M : Type} [Monoid M] (f : ℕ → M) :
    ∀ (k r : ℕ) (P : Fin r → ℕ), StrictMono P → (∀ i, P i < k) →
      (∀ p < k, (∀ i, P i ≠ p) → f p = 1) →
      ((List.range k).map f).prod = (List.ofFn fun i => f (P i)).prod
  | 0, 0, _, _, _, _ => by simp
  | 0, _ + 1, _, _, hk, _ => absurd (hk 0) (Nat.not_lt_zero _)
  | k + 1, r, P, hP, hk, h1 => by
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      by_cases hex : ∃ i, P i = k
      · obtain ⟨i, hi⟩ := hex
        cases r with
        | zero => exact i.elim0
        | succ r =>
          have hlast : P (Fin.last r) = k := by
            have e1 := hP.monotone (Fin.le_last i)
            have e2 := hk (Fin.last r)
            omega
          rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
            hlast]
          congr 1
          apply prod_range_sparse f k r (fun i => P (Fin.castSucc i))
            (hP.comp Fin.strictMono_castSucc)
          · intro i
            have := hP (Fin.castSucc_lt_last i)
            omega
          · intro p hp hne
            apply h1 p (by omega)
            intro i hi
            by_cases hil : i = Fin.last r
            · subst hil
              omega
            · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hil
              exact hne i' hi
      · have hk' : ∀ i, P i < k := fun i => by
          have e1 := hk i
          have e2 : P i ≠ k := fun h => hex ⟨i, h⟩
          omega
        rw [prod_range_sparse f k r P hP hk' (fun p hp hne => h1 p (by omega) hne),
          h1 k (by omega) (fun i hi => hex ⟨i, hi⟩), mul_one]

theorem strictMono_two {a b : ℕ} (h : a < b) : StrictMono ![a, b] := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  simpa using h

theorem strictMono_four {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    StrictMono ![a, b, c, d] := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · simpa using h1
  · simpa using h2
  · simpa using h3

variable {m : ℕ}

/-- A word as a product over its positions. -/
theorem prod_map_eq_range {M : Type} [Monoid M] (w : List (Fin m)) (d0 : Fin m)
    (F : Fin m → M) :
    (w.map F).prod = ((List.range w.length).map fun p => F (w.getD p d0)).prod := by
  congr 1
  apply List.ext_getElem (by simp)
  intro p h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some]

/-! ## The group -/

section Group

variable (w : List (Fin m)) (N : ℕ)

/-- `y₀`. -/
abbrev y0 : G w (N + 1) := PresentedGroup.of 0

variable {N}

/-- `Z_{j,i} = y₀^i y_j y₀^{-(i+1)}`. -/
def Z (j : Fin (N + 1)) (i : ℤ) : G w (N + 1) :=
  y0 w N ^ i * PresentedGroup.of j * y0 w N ^ (-i - 1)

theorem Z_conj (j : Fin (N + 1)) (i n : ℤ) :
    y0 w N ^ n * Z w j i * (y0 w N ^ n)⁻¹ = Z w j (i + n) := by
  simp only [Z]
  group

theorem Z_generator (i : ℤ) : Z w (0 : Fin (N + 1)) i = 1 := by
  show y0 w N ^ i * y0 w N * y0 w N ^ (-i - 1) = 1
  group

theorem Z_zero (j : Fin (N + 1)) : Z w j 0 = PresentedGroup.of j * (y0 w N)⁻¹ := by
  simp only [Z]
  group

/-- Telescoping: a word is the product of its `Z`s times a power of `y₀`. -/
theorem telescope (b : ℕ → Fin (N + 1)) : ∀ L : ℕ,
    ((List.range L).map fun p => (PresentedGroup.of (b p) : G w (N + 1))).prod =
      ((List.range L).map fun p => Z w (b p) p).prod * y0 w N ^ (L : ℤ)
  | 0 => by simp
  | L + 1 => by
      rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
        telescope b L, List.map_singleton, List.map_singleton, List.prod_singleton,
        List.prod_singleton]
      simp only [Z, Nat.cast_succ]
      group

/-- `y₀^k = 1`. -/
theorem y0_pow : y0 w N ^ w.length = 1 := by
  have h := word_rel (n := N + 1) w (fun _ => 0)
  rw [List.map_const', List.prod_replicate] at h
  exact h

theorem y0_zpow : y0 w N ^ (w.length : ℤ) = 1 := by
  rw [zpow_natCast]
  exact y0_pow w

theorem Z_period (j : Fin (N + 1)) (i : ℤ) : Z w j (i + w.length) = Z w j i := by
  rw [← Z_conj, y0_zpow]
  group

variable (d0 : Fin m)

/-- Every relator, in terms of the `Z`s. -/
theorem relZ (a : Fin m → Fin (N + 1)) :
    ((List.range w.length).map fun p => Z w (a (w.getD p d0)) p).prod = 1 := by
  have h := word_rel (n := N + 1) w a
  rw [prod_map_eq_range w d0, telescope w (fun p => a (w.getD p d0)), y0_zpow, mul_one] at h
  exact h

/-! ## The chord diagram -/

/-- `σ` matches each position of `w` with the other position of its letter. -/
structure Chords (σ : ℕ → ℕ) : Prop where
  lt : ∀ p < w.length, σ p < w.length
  invol : ∀ p < w.length, σ (σ p) = p
  ne : ∀ p < w.length, σ p ≠ p
  same : ∀ p < w.length, w.getD (σ p) d0 = w.getD p d0
  uniq : ∀ p < w.length, ∀ q < w.length, w.getD q d0 = w.getD p d0 → q = p ∨ q = σ p

variable {w d0} {σ : ℕ → ℕ} (hσ : Chords w d0 σ)
include hσ

/-- The two ends of a chord: `Z_{j,σp} = Z_{j,p}⁻¹`. -/
theorem Z_partner_lt (p : ℕ) (hp : p < w.length) (hlt : p < σ p) (j : Fin (N + 1)) :
    Z w j (σ p) = (Z w j p)⁻¹ := by
  have h := relZ w d0 (Function.update (fun _ => (0 : Fin (N + 1))) (w.getD p d0) j)
  rw [prod_range_sparse _ w.length 2 ![p, σ p] (strictMono_two hlt)
    (fun i => by fin_cases i <;> simp [hp, hσ.lt p hp])
    (fun q hq hne => by
      have hne' : w.getD q d0 ≠ w.getD p d0 := fun he => by
        rcases hσ.uniq p hp q hq he with h1 | h1
        · exact hne 0 (by simp [h1])
        · exact hne 1 (by simp [h1])
      simp only [Function.update_of_ne hne', Z_generator])] at h
  simp only [List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hσ.same p hp, Function.update_self] at h
  exact eq_inv_of_mul_eq_one_right h

theorem Z_partner (p : ℕ) (hp : p < w.length) (j : Fin (N + 1)) :
    Z w j (σ p) = (Z w j p)⁻¹ := by
  rcases lt_or_gt_of_ne (hσ.ne p hp) with h | h
  · have := Z_partner_lt hσ (σ p) (hσ.lt p hp) (by rw [hσ.invol p hp]; exact h) j
    rw [hσ.invol p hp] at this
    rw [this, inv_inv]
  · exact Z_partner_lt hσ p hp h j

/-- The length of a chord. -/
def chordLen (σ : ℕ → ℕ) (p : ℕ) : ℕ := ((σ p : ℤ) - p).natAbs

omit hσ in
theorem Z_shift_inv {j : Fin (N + 1)} {a b : ℤ} (h : Z w j a = (Z w j b)⁻¹) (n : ℤ) :
    Z w j (a + n) = (Z w j (b + n))⁻¹ := by
  rw [← Z_conj, ← Z_conj, h]
  group

/-- Shifting by a chord length inverts every `Z`. -/
theorem Z_len (p : ℕ) (hp : p < w.length) (j : Fin (N + 1)) (i : ℤ) :
    Z w j (i + chordLen σ p) = (Z w j i)⁻¹ := by
  have hP := Z_partner hσ p hp j
  rcases Int.natAbs_eq ((σ p : ℤ) - p) with h | h
  · have := Z_shift_inv hP (i - p)
    have e1 : i + (chordLen σ p : ℤ) = (σ p : ℤ) + (i - p) := by
      unfold chordLen
      rw [← h]
      ring
    rw [e1, show (p : ℤ) + (i - p) = i by ring] at *
    exact this
  · have hP' : Z w j p = (Z w j (σ p))⁻¹ := by rw [hP, inv_inv]
    have := Z_shift_inv hP' (i - σ p)
    have e : (chordLen σ p : ℤ) = (p : ℤ) - σ p := by
      unfold chordLen
      generalize ((σ p : ℤ) - p).natAbs = A at h ⊢
      omega
    have e1 : i + (chordLen σ p : ℤ) = (p : ℤ) + (i - σ p) := by rw [e]; ring
    rw [e1, show (σ p : ℤ) + (i - σ p) = i by ring] at *
    exact this

end Group

/-! ## Shifts that fix or invert every `Z` -/

section Shifts

variable (w : List (Fin m)) (N : ℕ)

/-- Shifts fixing every `Z`. -/
def Sfix : AddSubgroup ℤ where
  carrier := {l | ∀ (j : Fin (N + 1)) (i : ℤ), Z w j (i + l) = Z w j i}
  zero_mem' := by
    intro j i
    simp
  add_mem' := by
    intro a b ha hb j i
    rw [← add_assoc, hb, ha]
  neg_mem' := by
    intro a ha j i
    have := ha j (i + -a)
    rw [neg_add_cancel_right] at this
    exact this.symm

/-- Shifts fixing or inverting every `Z`. -/
def Uset : AddSubgroup ℤ where
  carrier := {l | (∀ (j : Fin (N + 1)) (i : ℤ), Z w j (i + l) = Z w j i) ∨
    (∀ (j : Fin (N + 1)) (i : ℤ), Z w j (i + l) = (Z w j i)⁻¹)}
  zero_mem' := Or.inl (by intro j i; simp)
  add_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · left; intro j i; rw [← add_assoc, hb, ha]
    · right; intro j i; rw [← add_assoc, hb, ha]
    · right; intro j i; rw [← add_assoc, hb, ha]
    · left; intro j i; rw [← add_assoc, hb, ha, inv_inv]
  neg_mem' := by
    rintro a (ha | ha)
    · left
      intro j i
      have := ha j (i + -a)
      rw [neg_add_cancel_right] at this
      exact this.symm
    · right
      intro j i
      have := ha j (i + -a)
      rw [neg_add_cancel_right] at this
      rw [this, inv_inv]

theorem mem_Uset {l : ℤ} (h : l ∈ Uset w N) (x : G w (N + 1)) (j : Fin (N + 1)) (i : ℤ) :
    Commute x (Z w j (i + l)) ↔ Commute x (Z w j i) := by
  rcases h with h | h
  · rw [h]
  · rw [h, Commute.inv_right_iff]

end Shifts

/-! ## The gcd of the chord lengths -/

/-- `gcd` of `k` and the chord lengths at the positions in `L`. -/
def gcdL (σ : ℕ → ℕ) (k : ℕ) (L : List ℕ) : ℕ := L.foldr (fun p acc => Nat.gcd (chordLen σ p) acc) k

theorem gcdL_dvd_k (σ : ℕ → ℕ) (k : ℕ) : ∀ L : List ℕ, gcdL σ k L ∣ k
  | [] => dvd_rfl
  | _ :: L => (Nat.gcd_dvd_right _ _).trans (gcdL_dvd_k σ k L)

theorem gcdL_dvd_len (σ : ℕ → ℕ) (k : ℕ) : ∀ L : List ℕ, ∀ p ∈ L, gcdL σ k L ∣ chordLen σ p
  | [], _, h => absurd h (List.not_mem_nil)
  | q :: L, p, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.gcd_dvd_left _ _
      · exact (Nat.gcd_dvd_right _ _).trans (gcdL_dvd_len σ k L p h)

theorem dvd_gcdL (σ : ℕ → ℕ) (k d : ℕ) (hk : d ∣ k) :
    ∀ L : List ℕ, (∀ p ∈ L, d ∣ chordLen σ p) → d ∣ gcdL σ k L
  | [], _ => hk
  | q :: L, h => Nat.dvd_gcd (h q List.mem_cons_self)
      (dvd_gcdL σ k d hk L fun p hp => h p (List.mem_cons_of_mem q hp))

theorem gcdL_mem (σ : ℕ → ℕ) (k : ℕ) (U : AddSubgroup ℤ) (hk : (k : ℤ) ∈ U) :
    ∀ L : List ℕ, (∀ p ∈ L, (chordLen σ p : ℤ) ∈ U) → (gcdL σ k L : ℤ) ∈ U
  | [], _ => hk
  | q :: L, h => by
      show ((Nat.gcd (chordLen σ q) (gcdL σ k L) : ℕ) : ℤ) ∈ U
      rw [Nat.gcd_eq_gcd_ab]
      have h1 := zsmul_mem (h q List.mem_cons_self) (Nat.gcdA (chordLen σ q) (gcdL σ k L))
      have h2 := zsmul_mem (gcdL_mem σ k U hk L fun p hp => h p (List.mem_cons_of_mem q hp))
        (Nat.gcdB (chordLen σ q) (gcdL σ k L))
      rw [smul_eq_mul, mul_comm] at h1 h2
      exact add_mem h1 h2

/-- `g = gcd(k, chord lengths)`. -/
def gcdC (σ : ℕ → ℕ) (k : ℕ) : ℕ := gcdL σ k (List.range k)

theorem gcdC_dvd_k (σ : ℕ → ℕ) (k : ℕ) : gcdC σ k ∣ k := gcdL_dvd_k σ k _

theorem gcdC_dvd_len (σ : ℕ → ℕ) (k p : ℕ) (hp : p < k) : gcdC σ k ∣ chordLen σ p :=
  gcdL_dvd_len σ k _ p (List.mem_range.2 hp)

theorem gcdC_pos (σ : ℕ → ℕ) {k : ℕ} (hk : 0 < k) : 0 < gcdC σ k :=
  Nat.pos_of_dvd_of_pos (gcdC_dvd_k σ k) hk

/-! ## The relations of `G` -/

section Relations

variable {w : List (Fin m)} {d0 : Fin m} {σ : ℕ → ℕ} (hσ : Chords w d0 σ) {N : ℕ}
include hσ

theorem len_mem (p : ℕ) (hp : p < w.length) : (chordLen σ p : ℤ) ∈ Uset w N :=
  Or.inr fun j i => Z_len hσ p hp j i

omit hσ in
theorem k_mem : (w.length : ℤ) ∈ Uset w N := Or.inl fun j i => Z_period w j i

theorem g_mem : (gcdC σ w.length : ℤ) ∈ Uset w N :=
  gcdL_mem σ _ _ k_mem _ fun p hp => len_mem hσ p (List.mem_range.1 hp)

/-- `Z_{j,i+g} = Z_{j,i}⁻¹`. -/
theorem Z_wrap (hk : 0 < w.length) (j : Fin (N + 1)) (i : ℤ) :
    Z w j (i + gcdC σ w.length) = (Z w j i)⁻¹ := by
  rcases g_mem (N := N) hσ with hS | hA
  · -- then the chord at position 0 both fixes and inverts
    have hS' : (gcdC σ w.length : ℤ) ∈ Sfix w N := hS
    obtain ⟨e, he⟩ := gcdC_dvd_len σ w.length 0 hk
    have hmem : (chordLen σ 0 : ℤ) ∈ Sfix w N := by
      have := zsmul_mem hS' (e : ℤ)
      rwa [smul_eq_mul, mul_comm, ← Nat.cast_mul, ← he] at this
    have hinv : ∀ (j : Fin (N + 1)) (i : ℤ), Z w j i = (Z w j i)⁻¹ := fun j i => by
      have := hmem j i
      rw [Z_len hσ 0 hk j i] at this
      exact this.symm
    rw [hS j i]
    exact hinv j i
  · exact hA j i

/-- If some chord length is an even multiple of `g`, every `Z` is an involution. -/
theorem Z_sq (hk : 0 < w.length) (p : ℕ) (hp : p < w.length)
    (heven : 2 * gcdC σ w.length ∣ chordLen σ p) (j : Fin (N + 1)) (i : ℤ) :
    Z w j i * Z w j i = 1 := by
  have h2 : (2 * (gcdC σ w.length : ℤ)) ∈ Sfix w N := by
    intro j i
    rw [two_mul, ← add_assoc, Z_wrap hσ hk, Z_wrap hσ hk, inv_inv]
  obtain ⟨e, he⟩ := heven
  have hmem : (chordLen σ p : ℤ) ∈ Sfix w N := by
    have := zsmul_mem h2 (e : ℤ)
    rwa [smul_eq_mul, mul_comm, show (2 * (gcdC σ w.length : ℤ)) * e =
      ((2 * gcdC σ w.length * e : ℕ) : ℤ) by push_cast; ring, ← he] at this
  have := hmem j i
  rw [Z_len hσ p hp] at this
  have h3 : Z w j i * Z w j i = Z w j i * (Z w j i)⁻¹ := by rw [this]
  rw [h3, mul_inv_cancel]

omit hσ in
theorem commute_conj {G : Type} [Group G] {x y : G} (h : Commute x y) (c : G) :
    Commute (c * x * c⁻¹) (c * y * c⁻¹) := by
  show c * x * c⁻¹ * (c * y * c⁻¹) = c * y * c⁻¹ * (c * x * c⁻¹)
  rw [show c * x * c⁻¹ * (c * y * c⁻¹) = c * (x * y) * c⁻¹ by group, h.eq]
  group

omit hσ in
theorem commute_shift {j j' : Fin (N + 1)} {a b : ℤ}
    (h : Commute (Z w j a) (Z w j' b)) (n : ℤ) : Commute (Z w j (a + n)) (Z w j' (b + n)) := by
  rw [← Z_conj, ← Z_conj]
  exact commute_conj h _

/-- Two crossing chords. `P < Q < σP < σQ` gives `[Z_{j,0}, Z_{j',Q-P}] = 1`. -/
theorem two_chord (P Q : ℕ) (hQ : σ Q < w.length) (h1 : P < Q) (h2 : Q < σ P) (h3 : σ P < σ Q)
    (j j' : Fin (N + 1)) : Commute (Z w j 0) (Z w j' ((Q : ℤ) - P)) := by
  have hQk : Q < w.length := by omega
  have hPk : P < w.length := by omega
  have hne : w.getD Q d0 ≠ w.getD P d0 := fun he => by
    rcases hσ.uniq P hPk Q hQk he with h | h <;> omega
  let a : Fin m → Fin (N + 1) :=
    Function.update (Function.update (fun _ => 0) (w.getD P d0) j) (w.getD Q d0) j'
  have h := relZ w d0 a
  rw [prod_range_sparse _ w.length 4 ![P, Q, σ P, σ Q] (strictMono_four h1 h2 h3)
    (fun i => by fin_cases i <;> simp [hPk, hQk, hσ.lt P hPk, hQ])
    (fun q hq hne' => by
      have e1 : w.getD q d0 ≠ w.getD P d0 := fun he => by
        rcases hσ.uniq P hPk q hq he with h | h
        · exact hne' 0 (by simp [h])
        · exact hne' 2 (by simp [h])
      have e2 : w.getD q d0 ≠ w.getD Q d0 := fun he => by
        rcases hσ.uniq Q hQk q hq he with h | h
        · exact hne' 1 (by simp [h])
        · exact hne' 3 (by simp [h])
      simp only [a, Function.update_of_ne e2, Function.update_of_ne e1, Z_generator])] at h
  have aP : a (w.getD P d0) = j := by
    simp only [a, Function.update_of_ne hne.symm, Function.update_self]
  have aQ : a (w.getD Q d0) = j' := by simp only [a, Function.update_self]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ, hσ.same P hPk,
    hσ.same Q hQk, aP, aQ, Z_partner hσ P hPk, Z_partner hσ Q hQk] at h
  have hc : Commute (Z w j P) (Z w j' Q) := by
    show Z w j P * Z w j' Q = Z w j' Q * Z w j P
    have := congrArg (· * Z w j' Q * Z w j P) h
    simp only [one_mul] at this
    rw [← this]
    group
  have := commute_shift hc (-(P : ℤ))
  rwa [show (P : ℤ) + -P = 0 by ring, show (Q : ℤ) + -P = Q - P by ring] at this

theorem commute_Z_tg (x : G w (N + 1)) (j : Fin (N + 1)) (i t : ℤ) :
    Commute x (Z w j (i + t * gcdC σ w.length)) ↔ Commute x (Z w j i) := by
  apply mem_Uset w N
  have := zsmul_mem (g_mem (N := N) hσ) t
  rwa [smul_eq_mul] at this

omit hσ in
/-- Positions in one chord are congruent mod `g`. -/
theorem chord_cls (p : ℕ) (hp : p < w.length) : p ≡ σ p [MOD gcdC σ w.length] := by
  rw [Nat.modEq_iff_dvd]
  exact Int.ofNat_dvd_left.2 (gcdC_dvd_len σ w.length p hp)

omit hσ in
/-- `g` is maximal: `2g` does not divide `k` together with every chord length. -/
theorem chord_max (hk : 0 < w.length) :
    ¬ ((∀ i < w.length, i ≡ σ i [MOD 2 * gcdC σ w.length]) ∧ 2 * gcdC σ w.length ∣ w.length) := by
  rintro ⟨h1, h2⟩
  have hd : 2 * gcdC σ w.length ∣ gcdC σ w.length :=
    dvd_gcdL σ w.length _ h2 (List.range w.length) fun p hp => by
      have := Nat.modEq_iff_dvd.1 (h1 p (List.mem_range.1 hp))
      exact Int.ofNat_dvd_left.1 (by exact_mod_cast this)
  have := Nat.le_of_dvd (gcdC_pos σ hk) hd
  have := gcdC_pos σ hk
  omega

/-- Commutation across classes. If `g ∤ r`, `Z_{j,0}` and `Z_{j',r}` commute. -/
theorem cross_commute (hk : 0 < w.length) (r : ℤ) (hr : ¬ (gcdC σ w.length : ℤ) ∣ r)
    (j j' : Fin (N + 1)) : Commute (Z w j 0) (Z w j' r) := by
  have hgpos := gcdC_pos σ hk
  have hgz : (gcdC σ w.length : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hnn : 0 ≤ r % gcdC σ w.length := Int.emod_nonneg r hgz
  obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, (r0 : ℤ) = r % gcdC σ w.length := ⟨_, Int.toNat_of_nonneg hnn⟩
  have e0 := Int.emod_add_ediv_mul r (gcdC σ w.length)
  rw [← hr0] at e0
  have hr0g : ¬ gcdC σ w.length ∣ r0 := by
    intro hd
    apply hr
    rw [← e0]
    exact dvd_add (by exact_mod_cast hd) (dvd_mul_left _ _)
  obtain ⟨i, i', _, hi', hii', h2, h3, hmod⟩ := CombLaws.ChordLemma.chord_lemma w.length (gcdC σ w.length) σ
    hσ.lt hσ.invol hσ.ne hgpos chord_cls (gcdC_dvd_k σ w.length) (chord_max hk) r0 hr0g
  have hc := fun h h' => two_chord (N := N) hσ i i' (hσ.lt i' hi') hii' h2 h3 h h'
  rcases hmod with hm | hm
  · obtain ⟨s, hs⟩ := Nat.modEq_iff_dvd.1 hm
    push_cast [Nat.cast_sub hii'.le] at hs
    have e : r = ((i' : ℤ) - i) + (s + r / gcdC σ w.length) * gcdC σ w.length := by
      linear_combination -e0 + hs
    rw [e, commute_Z_tg hσ]
    exact hc j j'
  · obtain ⟨s, hs⟩ := Nat.modEq_iff_dvd.1 hm
    push_cast [Nat.cast_sub hii'.le] at hs
    have e : ((i' : ℤ) - i) = -r + (r / gcdC σ w.length - s) * gcdC σ w.length := by
      linear_combination -e0 - hs
    have h := hc j' j
    rw [e, commute_Z_tg hσ] at h
    have := commute_shift h r
    rw [zero_add, neg_add_cancel] at this
    exact this.symm

/-- Commutation inside a class. Two crossing chords whose left ends are congruent mod `g`
make all `Z_{j,0}` commute. -/
theorem same_commute (P Q : ℕ) (hQ : σ Q < w.length) (h1 : P < Q)
    (h2 : Q < σ P) (h3 : σ P < σ Q) (hcl : (gcdC σ w.length : ℤ) ∣ (Q : ℤ) - P)
    (j j' : Fin (N + 1)) : Commute (Z w j 0) (Z w j' 0) := by
  have hc := two_chord hσ P Q hQ h1 h2 h3 j j'
  obtain ⟨s, hs⟩ := hcl
  rw [hs, show (gcdC σ w.length : ℤ) * s = 0 + s * gcdC σ w.length by ring,
    commute_Z_tg hσ] at hc
  exact hc

/-- Different coordinates `0 ≤ c ≠ c' < g` commute. -/
theorem coord_commute (hk : 0 < w.length) (c c' : ℕ) (hc : c < gcdC σ w.length)
    (hc' : c' < gcdC σ w.length) (hne : c ≠ c') (j j' : Fin (N + 1)) :
    Commute (Z w j c) (Z w j' c') := by
  have hnd : ¬ (gcdC σ w.length : ℤ) ∣ (c' : ℤ) - c := by
    rintro ⟨s, hs⟩
    rcases lt_trichotomy s 0 with h | h | h
    · have : (gcdC σ w.length : ℤ) * s ≤ -(gcdC σ w.length : ℤ) := by nlinarith
      omega
    · subst h
      omega
    · have : (gcdC σ w.length : ℤ) ≤ (gcdC σ w.length : ℤ) * s := by nlinarith
      omega
  have := commute_shift (cross_commute hσ hk _ hnd j j') c
  rwa [zero_add, sub_add_cancel] at this

end Relations

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Quadratic
