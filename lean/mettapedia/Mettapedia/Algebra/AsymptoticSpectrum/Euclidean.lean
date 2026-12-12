module

public import Mettapedia.Algebra.AsymptoticSpectrum.Prices
public import Mettapedia.Algebra.AsymptoticSpectrum.Inference
public import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
public import OAI.LinearAlgebra.SpectralBooks.RawLogPrice
public import OAI.LinearAlgebra.SpectralBooks.BinaryJointConvexity

/-!
# Euclidean prices bound the number of latent contexts

OpenAI's spectral placement prices (*Euclidean geometry in the asymptotic spectrum of tensors*, 2026) price a table
whose parties sit at points of a metric space. On distinct points, a price is the logarithm of a spectral point scaled
by the price of a bit shared by the occupied sites (`SpectralPlacementPrices.normalized`), that is OpenAI's raw log
price at one spectral point (`exists_price_eq_rawLogPrice`). Hence:

* `price_le_of_restricts`: **local processing cannot raise a placed price**, a data-processing inequality; in
  particular Bayesian updating by local evidence cannot (`price_update_le`);
* `price_le_logb_mul_diagonal`: a table explained by `r` latent contexts is priced at most `log₂ r` times the price of
  a bit shared by its sites;
* `price_le_logb_mul_meanWidth`: on a convex Euclidean chart of a CAT(0) spectral space, that price is the mean width
  of the sites. This is OpenAI's flat law, whose convexity hypothesis holds over every field: the price of a shared
  bit is jointly convex along geodesics (`SiteTensor.rawDiagonalJointConvexity`,
  `SpectralPlacementPrices.jointlyConvexDiagonal_of_raw`). A world model whose variables sit at the points `y` and
  that is explained by `r` latent contexts satisfies `price ≤ log₂ r · W(y)`: it needs at least `2^(price / W(y))`
  hidden contexts;
* `price_le_logb_mul_meanWidth_of_nonneg`: the same for nonnegative tables, that is unnormalized joint
  distributions, read as real tensors;
* `price_update_le_logb_mul_meanWidth`: **conditional data certify hidden contexts.** The bound holds for every
  update of the model by local evidence, so the price of a selected subpopulation, or of noisy readings of the
  variables, already bounds the contexts of the whole model from below.

The bound grows with the price of what the variables share and falls with the spread of their sites. Every
two-point placement recovers a flattening across a cut, where the shared bit costs the distance and the price is
that distance times `log₂` of the flattening rank.
-/


@[expose] public section

namespace Mettapedia.Algebra.AsymptoticSpectrum

open Finset OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

section Placed

variable {K : Type*} [Field K] {X : Type*} [MetricSpace X] (P : SpectralPlacementPrices K X)
  {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J] {V : J → Type} [∀ j, Fintype (V j)]

/-- A placed price is OpenAI's raw log price at one spectral point, at the scale of the price of a shared bit. -/
theorem exists_price_eq_rawLogPrice (x : J ↪ X) :
    ∃ φ : normalizedSpectrum (fun a b : TensorClass.{0} J K => a ≤ b), ∀ S : Raw.{0} J K,
      P.price S x = rawLogPrice φ (P.price (Raw.diagonal J K (Fin 2)) x) S := by
  obtain ⟨φ, hφ⟩ := P.normalized x
  refine ⟨φ, fun S => ?_⟩
  by_cases hS : S.coeff = 0
  · rw [P.zero_tensor S hS x, rawLogPrice_zero φ _ S hS]
  · rw [hφ S hS, rawLogPrice]

/-- **Local processing cannot raise a placed price.** -/
theorem price_le_of_restricts (x : J ↪ X) {W : J → Type} [∀ j, Fintype (W j)] {T : Table K W} {T' : Table K V}
    (h : Restricts T T') : P.price (tableRaw T) x ≤ P.price (tableRaw T') x := by
  obtain ⟨φ, hφ⟩ := exists_price_eq_rawLogPrice P x
  rw [hφ (tableRaw T), hφ (tableRaw T')]
  exact rawLogPrice_mono φ (P.diagonal_pos x).le (ofRaw_le_iff.mp (tableClass_le_iff.mpr h))

/-- **Bayesian updating by local evidence cannot raise a placed price.** -/
theorem price_update_le (x : J ↪ X) [∀ j, DecidableEq (V j)] (ℓ : ∀ j, V j → K) (T : Table K V) :
    P.price (tableRaw (update ℓ T)) x ≤ P.price (tableRaw T) x :=
  price_le_of_restricts P x (restricts_update ℓ T)

/-- **Placed prices bound latent contexts.** A table explained by `r` latent contexts, its parties placed at
distinct points, is priced at most `log₂ r` times the price of a bit shared by its sites. -/
theorem price_le_logb_mul_diagonal (x : J ↪ X) {T : Table K V} {r : ℕ} [NeZero r] (h : HasLatentContexts T r) :
    P.price (tableRaw T) x ≤ Real.logb 2 r * P.price (Raw.diagonal J K (Fin 2)) x := by
  have hdiag : 0 ≤ P.price (Raw.diagonal J K (Fin 2)) x := (P.diagonal_pos x).le
  have hr : 0 ≤ Real.logb 2 r :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))
  by_cases hT : T = 0
  · rw [P.zero_tensor (tableRaw T) hT x]
    exact mul_nonneg hr hdiag
  · obtain ⟨φ, hφ⟩ := P.normalized x
    rw [hφ (tableRaw T) hT, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hdiag
    have hle : SpectralPoint.value φ T ≤ r := by
      have h' := SpectralPoint.value_le_of_restricts φ (hasLatentContexts_iff_restricts_sharedLabel.mp h)
      rwa [SpectralPoint.value_sharedLabel_univ] at h'
    change Real.logb 2 (SpectralPoint.value φ T : ℝ) ≤ Real.logb 2 r
    by_cases h0 : SpectralPoint.value φ T = 0
    · rw [h0, NNReal.coe_zero, Real.logb_zero]
      exact hr
    · exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast pos_iff_ne_zero.mpr h0)
        (by exact_mod_cast hle)

end Placed

section Flat

variable {K : Type*} [Field K] {X : Type} [MetricSpace X] (P : SpectralPlacementPrices K X)
  (hX : OAI.HyperbolicObstruction.CATZero X) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq E]
  {J : Type} [Fintype J] [DecidableEq J] [Nontrivial J] {V : J → Type} [∀ j, Fintype (V j)]

include hX in
/-- **Euclidean prices bound latent contexts.** On a convex Euclidean chart of a CAT(0) spectral space, a world model
whose variables sit at the distinct points `y` of the chart and that is explained by `r` latent contexts is priced at
most `log₂ r` times the mean width `W(y)` of the sites: it needs at least `2^(price / W(y))` contexts. -/
theorem price_le_logb_mul_meanWidth {C : Set E} (hc : Convex ℝ C)
    {e : E → X} (he : ∀ a ∈ C, ∀ b ∈ C, dist (e a) (e b) = dist a b) (y : J ↪ E) (hyC : ∀ j, y j ∈ C)
    {T : Table K V} {r : ℕ} [NeZero r] (h : HasLatentContexts T r) :
    P.price (tableRaw T) (e ∘ y) ≤ Real.logb 2 r * meanWidth (univ.image y) (univ_nonempty.image _) := by
  have hinj : Function.Injective (e ∘ y) := fun i j hij => y.injective <| by
    have hd := he (y i) (hyC i) (y j) (hyC j)
    rw [show e (y i) = e (y j) from hij, dist_self] at hd
    exact dist_eq_zero.mp hd.symm
  have key := price_le_logb_mul_diagonal P ⟨e ∘ y, hinj⟩ h
  have hflat : P.price (Raw.diagonal J K (Fin 2)) (e ∘ y) = meanWidth (univ.image y) (univ_nonempty.image _) := by
    classical
    rw [P.price_binaryDiagonal_eq, ← Finset.image_image]
    exact P.flatDiagonalLaw_chart hX (P.jointlyConvexDiagonal_of_raw hX (rawDiagonalJointConvexity K)) hc he _ _ (by
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact hyC j)
  simpa only [Function.Embedding.coeFn_mk, hflat] using key

include hX in
/-- **Euclidean prices bound the latent classes of a probability model.** A nonnegative table, an unnormalized joint
distribution, explained by `r` latent classes: read as a real tensor and placed on a flat chart, it is priced at most
`log₂ r` times the mean width of its sites. -/
theorem price_le_logb_mul_meanWidth_of_nonneg (P : SpectralPlacementPrices ℝ X) {C : Set E} (hc : Convex ℝ C)
    {e : E → X}
    (he : ∀ a ∈ C, ∀ b ∈ C, dist (e a) (e b) = dist a b) (y : J ↪ E) (hyC : ∀ j, y j ∈ C)
    {T : Table NNReal V} {r : ℕ} [NeZero r] (h : HasLatentContexts T r) :
    P.price (tableRaw (fun v => (T v : ℝ))) (e ∘ y) ≤
      Real.logb 2 r * meanWidth (univ.image y) (univ_nonempty.image _) :=
  price_le_logb_mul_meanWidth P hX hc he y hyC (h.map NNReal.toRealHom)

include hX in
/-- **Conditional data certify hidden contexts.** Every update of a model explained by `r` latent contexts by local
evidence is priced at most `log₂ r` times the mean width of the sites. -/
theorem price_update_le_logb_mul_meanWidth {C : Set E} (hc : Convex ℝ C)
    {e : E → X} (he : ∀ a ∈ C, ∀ b ∈ C, dist (e a) (e b) = dist a b) (y : J ↪ E) (hyC : ∀ j, y j ∈ C)
    {T : Table K V} {r : ℕ} [NeZero r] (h : HasLatentContexts T r) (ℓ : ∀ j, V j → K) :
    P.price (tableRaw (update ℓ T)) (e ∘ y) ≤ Real.logb 2 r * meanWidth (univ.image y) (univ_nonempty.image _) :=
  price_le_logb_mul_meanWidth P hX hc he y hyC (h.update ℓ)

end Flat

end Mettapedia.Algebra.AsymptoticSpectrum
