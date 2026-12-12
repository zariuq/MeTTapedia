module

public import Mettapedia.Algebra.AsymptoticSpectrum.LatentContexts
public import Mettapedia.Algebra.AsymptoticSpectrum.Spectrum
public import OAI.LinearAlgebra.SpectralBooks.DimensionLaw

/-!
# Prices of shared labels, and the context bound

A **price** is the logarithm of a spectral point's value. This module proves two laws that hold at every spectral
point.

* **The price of a shared label is linear in its entropy** (`log_value_sharedLabel`): a label of `q` values shared by
  the parties of `S` is priced at `log₂ q` times the price of a bit shared by `S`. Two labels side by side are one label
  on the pairs (`value_sharedLabel_mul`), a smaller label is a restriction of a larger one
  (`value_sharedLabel_mono`), and OpenAI's dimension law (`dimension_price_eq_logb`, comparing powers of `q` with
  powers of `2`) pins the value down.
* **Prices bound the number of latent contexts** (`log_value_le_of_hasLatentContexts`): a table explained by `r`
  latent contexts is a restriction of the label of `r` values shared by all parties, so its price is at most
  `log₂ r` times the price `δ` of a bit shared by all. Hence `log₂ r ≥ price / δ` at every spectral point.

With the flattening rank across a cut, `δ = 1` and the bound is the classical rank bound on the number of contexts.
With the Euclidean prices of the asymptotic spectrum (OpenAI, *Euclidean geometry in the asymptotic spectrum of
tensors*, 2026), `δ` is the mean width of the placed parties, so a world model whose variables sit at the points `x`
needs at least `2^(H(T; x) / W(x))` hidden contexts (`Mettapedia.Algebra.AsymptoticSpectrum.Euclidean`).

References: Strassen, *The asymptotic spectrum of tensors* (1988); OpenAI (2026), §2.2.
-/


@[expose] public section

namespace Mettapedia.Algebra.AsymptoticSpectrum

open Finset

section Pullback

variable {R : Type*} [CommSemiring R] {J : Type*} [Fintype J] [DecidableEq J]

/-- Deterministic local maps: each party replaces its value by a function of it. The result reads the table at the
image. -/
theorem restrict_pullback {V W : J → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (φ : ∀ j, W j → V j) (T : Table R V) :
    restrict (fun j (w : W j) (v : V j) => if v = φ j w then (1 : R) else 0) T = fun w => T fun j => φ j (w j) := by
  funext w
  unfold restrict
  rw [Finset.sum_eq_single (fun j => φ j (w j))]
  · simp
  · intro v _ hv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Reading a table at the image of deterministic local maps is a restriction of it. -/
theorem restricts_pullback {V W : J → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (φ : ∀ j, W j → V j) (T : Table R V) : Restricts (fun w => T fun j => φ j (w j)) T :=
  ⟨_, (restrict_pullback φ T).symm⟩

end Pullback

section SharedLabelPrices

variable {R : Type*} [CommSemiring R] {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (F : SpectralPoint R J)
  (S : Finset J)

/-- A smaller label is a restriction of a larger one. -/
theorem value_sharedLabel_mono {q q' : ℕ} [NeZero q] [NeZero q'] (h : q ≤ q') :
    F.value (sharedLabel (R := R) S q) ≤ F.value (sharedLabel (R := R) S q') := by
  have hpull : sharedLabel (R := R) S q = fun w => sharedLabel (R := R) S q' fun j => Fin.castLE h (w j) := by
    funext w
    simp only [sharedLabel, Fin.castLE_inj]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j hj => by rw [h2 j hj]; rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      have := h2 j hj
      exact Fin.ext (by simpa using congrArg Fin.val this)
  rw [hpull]
  exact F.value_le_of_restricts (restricts_pullback _ _)

/-- Labels of equal size have equal values. -/
theorem value_sharedLabel_eq_of_eq {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') :
    F.value (sharedLabel (R := R) S q) = F.value (sharedLabel (R := R) S q') := by
  subst h; rfl

/-- The label with one value is the unit: it carries nothing. -/
theorem value_sharedLabel_one : F.value (sharedLabel (R := R) S 1) = 1 := by
  have h₁ : sharedLabel (R := R) S 1 =
      fun w => unitTable (R := R) (J := J) fun j => (fun (_ : J) (_ : Fin 1) => ()) j (w j) := by
    funext w
    simp [sharedLabel, unitTable, Subsingleton.elim (w _) 0]
  have h₂ : unitTable (R := R) (J := J) =
      fun u => sharedLabel (R := R) S 1 fun j => (fun (_ : J) (_ : Unit) => (0 : Fin 1)) j (u j) := by
    funext u
    simp [sharedLabel, unitTable]
  apply le_antisymm
  · rw [h₁, ← F.unit_eq]
    exact F.value_le_of_restricts (restricts_pullback (fun (_ : J) (_ : Fin 1) => ()) unitTable)
  · rw [← F.unit_eq, h₂]
    exact F.value_le_of_restricts (restricts_pullback (fun (_ : J) (_ : Unit) => (0 : Fin 1)) _)

/-- **Two labels side by side are one label on the pairs.** -/
theorem value_sharedLabel_mul (q q' : ℕ) [NeZero q] [NeZero q'] :
    F.value (sharedLabel (R := R) S (q * q')) =
      F.value (sharedLabel (R := R) S q) * F.value (sharedLabel (R := R) S q') := by
  rw [← F.tensor_eq]
  let e : Fin q × Fin q' ≃ Fin (q * q') := finProdFinEquiv
  have he0 : e (0, 0) = 0 := by ext; simp [e, finProdFinEquiv]
  have key : ∀ (w : J → Fin q × Fin q'),
      sharedLabel (R := R) S (q * q') (fun j => e (w j)) =
        tensor (sharedLabel (R := R) S q) (sharedLabel (R := R) S q') w := by
    intro w
    simp only [sharedLabel, tensor, ite_zero_mul_ite_zero, one_mul]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun i hi j hj => ?_, fun j hj => ?_⟩, ⟨fun i hi j hj => ?_, fun j hj => ?_⟩⟩
      · exact congrArg Prod.fst (e.injective (h1 i hi j hj))
      · exact congrArg Prod.fst (e.injective ((h2 j hj).trans he0.symm))
      · exact congrArg Prod.snd (e.injective (h1 i hi j hj))
      · exact congrArg Prod.snd (e.injective ((h2 j hj).trans he0.symm))
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨fun i hi j hj => ?_, fun j hj => ?_⟩
      · exact congrArg e (Prod.ext (h1 i hi j hj) (h3 i hi j hj))
      · rw [show w j = (0, 0) from Prod.ext (h2 j hj) (h4 j hj), he0]
  apply le_antisymm
  · have : sharedLabel (R := R) S (q * q') =
        fun w => tensor (sharedLabel (R := R) S q) (sharedLabel (R := R) S q') fun j => e.symm (w j) := by
      funext w
      rw [← key]
      simp
    rw [this]
    exact F.value_le_of_restricts (restricts_pullback (fun (_ : J) (x : Fin (q * q')) => e.symm x) _)
  · have : tensor (sharedLabel (R := R) S q) (sharedLabel (R := R) S q') =
        fun w => sharedLabel (R := R) S (q * q') fun j => e (w j) := by
      funext w
      rw [key]
    rw [this]
    exact F.value_le_of_restricts (restricts_pullback (fun (_ : J) (x : Fin q × Fin q') => e x) _)

/-- `k` labels side by side are one label on the `k`-tuples. -/
theorem value_sharedLabel_pow (q : ℕ) [NeZero q] (k : ℕ) :
    F.value (sharedLabel (R := R) S (q ^ k)) = F.value (sharedLabel (R := R) S q) ^ k := by
  induction k with
  | zero => rw [value_sharedLabel_eq_of_eq F S (pow_zero q), value_sharedLabel_one, pow_zero]
  | succ k ih =>
    have : NeZero (q ^ k) := ⟨pow_ne_zero _ (NeZero.ne q)⟩
    rw [value_sharedLabel_eq_of_eq F S (pow_succ q k), value_sharedLabel_mul F S (q ^ k) q, ih, pow_succ]

/-- Every shared label is valued at least `1`. -/
theorem one_le_value_sharedLabel (q : ℕ) [NeZero q] : 1 ≤ F.value (sharedLabel (R := R) S q) := by
  rw [← value_sharedLabel_one F S]
  exact value_sharedLabel_mono F S (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))

/-- **The price of a shared label is linear in its entropy**: a label of `q` values is priced at `log₂ q` times the
price of a shared bit. -/
theorem log_value_sharedLabel (q : ℕ) [NeZero q] :
    Real.log (F.value (sharedLabel (R := R) S q)) =
      Real.logb 2 q * Real.log (F.value (sharedLabel (R := R) S 2)) := by
  -- the price of the label with `n` values, extended by `0` at `n = 0`
  let p : ℕ → ℝ := fun n => if h : n = 0 then 0 else
    have : NeZero n := ⟨h⟩
    Real.log (F.value (sharedLabel (R := R) S n))
  have hp : ∀ n [NeZero n], p n = Real.log (F.value (sharedLabel (R := R) S n)) := fun n _ =>
    dite_eq_right (NeZero.ne n)
  have hpos : ∀ n [NeZero n], (0 : ℝ) < F.value (sharedLabel (R := R) S n) := fun n _ =>
    lt_of_lt_of_le one_pos (by exact_mod_cast one_le_value_sharedLabel F S n)
  have key : p q = p 2 * Real.logb 2 q := by
    refine OAI.LinearAlgebra.SpectralBooks.dimension_price_eq_logb (fun i j hi hij => ?_) ?_ (fun i j hi hj => ?_)
      (Nat.pos_of_ne_zero (NeZero.ne q))
    · have : NeZero i := ⟨hi.ne'⟩
      have : NeZero j := ⟨(hi.trans_le hij).ne'⟩
      rw [hp, hp]
      exact Real.log_le_log (hpos i) (by exact_mod_cast value_sharedLabel_mono F S hij)
    · rw [hp, value_sharedLabel_one]
      simp
    · have : NeZero i := ⟨hi.ne'⟩
      have : NeZero j := ⟨hj.ne'⟩
      have : NeZero (i * j) := ⟨(Nat.mul_pos hi hj).ne'⟩
      rw [hp, hp, hp, value_sharedLabel_mul F S i j, NNReal.coe_mul]
      exact Real.log_mul (hpos i).ne' (hpos j).ne'
  rw [hp, hp] at key
  rw [key, mul_comm]

end SharedLabelPrices

/-! ## The context bound -/

section ContextBound

variable {R : Type*} [CommSemiring R] {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  (F : SpectralPoint R J) {V : J → Type} [∀ j, Fintype (V j)]

/-- **Prices bound the number of latent contexts.** If a table is explained by `r` latent contexts, its price is at
most `log₂ r` times the price of a bit shared by all parties: `log₂ r ≥ price / δ`. -/
theorem log_value_le_of_hasLatentContexts {T : Table R V} {r : ℕ} [NeZero r] (h : HasLatentContexts T r) :
    Real.log (F.value T) ≤ Real.logb 2 r * Real.log (F.value (sharedLabel (R := R) Finset.univ 2)) := by
  rw [← log_value_sharedLabel F Finset.univ r]
  have hle : F.value T ≤ F.value (sharedLabel (R := R) Finset.univ r) :=
    F.value_le_of_restricts (hasLatentContexts_iff_restricts_sharedLabel.mp h)
  rcases eq_zero_or_pos (F.value T) with h0 | hpos
  · rw [h0]
    simp only [NNReal.coe_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast one_le_value_sharedLabel F Finset.univ r)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)

end ContextBound

end Mettapedia.Algebra.AsymptoticSpectrum
