module

public import Mettapedia.Algebra.AsymptoticSpectrum.Spectrum
public import Mettapedia.Algebra.AsymptoticSpectrum.LatentContexts

/-!
# Inference on tables

Bayesian inference by local evidence is a restriction, and Bayes' rule over latent contexts is one computation in
every commutative semiring.

* **Updating is restricting** (`update_eq_restrict`). Party `j` weighs its own value by a likelihood `ℓ j`: a hard
  observation is an indicator, soft evidence a likelihood, no evidence the constant `1`. The updated table, the
  likelihoods times the prior, is a restriction of the prior by local maps that keep each value and weigh it.
  Marginalizing a party, coarse-graining its value and passing it through a noisy channel are restrictions by
  definition. Hence no spectral point increases under inference (`SpectralPoint.value_update_le`), and latent
  contexts survive it (`HasLatentContexts.restrict`, `HasLatentContexts.update`): a lower bound on the contexts of an
  updated table bounds the contexts of the model, so conditional data certify hidden structure.
* **Bayes' rule over latent contexts** (`contextPosterior`). In a model explained by the contexts `u`, the evidence
  `ℓ` weighs context `c` by `Π_j Σ_x ℓ j x · u c j x`. These weights sum to the total weight of the updated table
  (`sum_update_eq_sum_contextPosterior`), and every semiring homomorphism commutes with the computation
  (`map_contextPosterior`).
* **The possibilistic posterior is the support of the Bayesian one** (`contextPosterior_ne_zero_iff`). Where weights
  cannot cancel, context `c` keeps a nonzero weight exactly when, at every party, some value is possible in `c` and
  compatible with the evidence. Evidence only rules contexts out (`contextPosterior_ne_zero_of_evidence`), and which
  contexts remain depends only on which weights vanish (`contextPosterior_ne_zero_congr`). The Bayesian weights carry
  more: two pieces of evidence with the same support can leave both contexts possible and reverse which is the more
  probable (`flip_contextPosterior`).

References: Pearl, *Probabilistic Reasoning in Intelligent Systems* (1988), on virtual evidence; Aji and McEliece,
*The generalized distributive law* (2000); Dubois and Prade, *Possibility Theory* (1988).
-/


@[expose] public section

namespace Mettapedia.Algebra.AsymptoticSpectrum

open Finset

/-! ## Updating by local evidence -/

section Update

variable {R : Type*} [CommSemiring R] {J : Type*} {V : J → Type*}

/-- The local map of the evidence at party `j`: it keeps the value and weighs it by the likelihood. -/
def evidenceMap [∀ j, DecidableEq (V j)] (ℓ : ∀ j, V j → R) (j : J) (a x : V j) : R :=
  if a = x then ℓ j x else 0

variable [Fintype J]

/-- **Bayes' rule on a table, by local evidence.** Party `j` weighs its own value by the likelihood `ℓ j`. The updated
table is the likelihoods times the prior, unnormalized. -/
def update (ℓ : ∀ j, V j → R) (T : Table R V) : Table R V :=
  fun v => (∏ j, ℓ j (v j)) * T v

/-- **Latent contexts survive updating**: the evidence weighs each context's factors. -/
theorem HasLatentContexts.update {T : Table R V} {r : ℕ} (h : HasLatentContexts T r) (ℓ : ∀ j, V j → R) :
    HasLatentContexts (AsymptoticSpectrum.update ℓ T) r := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun c j x => ℓ j x * u c j x, fun v => ?_⟩
  simp only [AsymptoticSpectrum.update, hu, Finset.mul_sum, ← Finset.prod_mul_distrib]

variable [DecidableEq J]

/-- **Updating is restricting**: the updated table is the prior under the local maps of the evidence. -/
theorem update_eq_restrict [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (ℓ : ∀ j, V j → R) (T : Table R V) :
    update ℓ T = restrict (evidenceMap ℓ) T := by
  funext w
  simp only [update, restrict]
  rw [Finset.sum_eq_single w]
  · simp [evidenceMap]
  · intro v _ hv
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ v j := by
      by_contra h
      push Not at h
      exact hv (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [evidenceMap, hj]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ w) h

/-- An updated table is a restriction of the prior. -/
theorem restricts_update [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (ℓ : ∀ j, V j → R) (T : Table R V) :
    Restricts (update ℓ T) T :=
  ⟨evidenceMap ℓ, update_eq_restrict ℓ T⟩

/-- **Latent contexts survive local processing**: each context's factor at a party passes through that party's
local map. -/
theorem HasLatentContexts.restrict {W : J → Type*} [∀ j, Fintype (V j)] {T : Table R V} {r : ℕ}
    (h : HasLatentContexts T r) (M : ∀ j, W j → V j → R) :
    HasLatentContexts (AsymptoticSpectrum.restrict M T) r := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun c j w => ∑ x, M j w x * u c j x, fun w => ?_⟩
  simp only [AsymptoticSpectrum.restrict, hu, Finset.mul_sum, ← Finset.prod_mul_distrib, Fintype.prod_sum]
  exact Finset.sum_comm

end Update

/-! ## Spectral points cannot increase under inference -/

section Spectral

variable {R : Type*} [CommSemiring R] {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {V : J → Type}
  [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

/-- **No spectral point increases under inference.** -/
theorem SpectralPoint.value_update_le (F : SpectralPoint R J) (ℓ : ∀ j, V j → R) (T : Table R V) :
    F.value (update ℓ T) ≤ F.value T :=
  F.value_le_of_restricts (restricts_update ℓ T)

end Spectral

/-! ## Bayes' rule over latent contexts -/

section Contexts

variable {R : Type*} [CommSemiring R] {J : Type*} [Fintype J] {V : J → Type*} [∀ j, Fintype (V j)] {r : ℕ}

/-- **Bayes' rule over latent contexts.** In a model explained by the contexts `u`, the evidence `ℓ` weighs context
`c` by the product over parties of the evidence's weight in that context. Normalized, these weights are the posterior
over the contexts. -/
def contextPosterior (u : Fin r → ∀ j, V j → R) (ℓ : ∀ j, V j → R) (c : Fin r) : R :=
  ∏ j, ∑ x, ℓ j x * u c j x

/-- **The evidence splits over the contexts**: the total weight of the updated table is the sum of the contexts'
posterior weights. -/
theorem sum_update_eq_sum_contextPosterior [DecidableEq J] {T : Table R V} {u : Fin r → ∀ j, V j → R}
    (hu : ∀ v, T v = ∑ c, ∏ j, u c j (v j)) (ℓ : ∀ j, V j → R) :
    ∑ v, update ℓ T v = ∑ c, contextPosterior u ℓ c := by
  simp only [update, hu, contextPosterior, Finset.mul_sum, ← Finset.prod_mul_distrib, Fintype.prod_sum]
  exact Finset.sum_comm

omit [Fintype J] [∀ j, Fintype (V j)] in
/-- **Semiring homomorphisms commute with Bayes' rule over contexts.** -/
theorem map_contextPosterior [Fintype J] [∀ j, Fintype (V j)] {R' : Type*} [CommSemiring R'] (f : R →+* R')
    (u : Fin r → ∀ j, V j → R) (ℓ : ∀ j, V j → R) (c : Fin r) :
    f (contextPosterior u ℓ c) = contextPosterior (fun c j x => f (u c j x)) (fun j x => f (ℓ j x)) c := by
  simp only [contextPosterior, map_prod, map_sum, map_mul]

section Support

variable [PartialOrder R] [CanonicallyOrderedAdd R] [NoZeroDivisors R] [Nontrivial R]

/-- **The possibilistic posterior is the support of the Bayesian one.** Where weights cannot cancel, context `c`
keeps a nonzero weight exactly when, at every party, some value is both compatible with the evidence and possible in
`c`. -/
theorem contextPosterior_ne_zero_iff (u : Fin r → ∀ j, V j → R) (ℓ : ∀ j, V j → R) (c : Fin r) :
    contextPosterior u ℓ c ≠ 0 ↔ ∀ j, ∃ x, ℓ j x ≠ 0 ∧ u c j x ≠ 0 := by
  simp only [contextPosterior, ne_eq, Finset.prod_eq_zero_iff, Finset.sum_eq_zero_iff, mul_eq_zero,
    Finset.mem_univ, true_and, forall_const, not_exists, not_forall, not_or]

/-- **Evidence only rules contexts out**: a context possible after the evidence was possible before it. -/
theorem contextPosterior_ne_zero_of_evidence {u : Fin r → ∀ j, V j → R} {ℓ : ∀ j, V j → R} {c : Fin r}
    (h : contextPosterior u ℓ c ≠ 0) : contextPosterior u (fun _ _ => 1) c ≠ 0 := by
  rw [contextPosterior_ne_zero_iff] at h ⊢
  exact fun j => (h j).imp fun _ hx => ⟨one_ne_zero, hx.2⟩

/-- **Which contexts remain depends only on which weights vanish**, whatever the semirings. -/
theorem contextPosterior_ne_zero_congr {R' : Type*} [CommSemiring R'] [PartialOrder R'] [CanonicallyOrderedAdd R']
    [NoZeroDivisors R'] [Nontrivial R'] {u : Fin r → ∀ j, V j → R} {ℓ : ∀ j, V j → R}
    {u' : Fin r → ∀ j, V j → R'} {ℓ' : ∀ j, V j → R'} (hu : ∀ c j x, u c j x = 0 ↔ u' c j x = 0)
    (hℓ : ∀ j x, ℓ j x = 0 ↔ ℓ' j x = 0) (c : Fin r) :
    contextPosterior u ℓ c ≠ 0 ↔ contextPosterior u' ℓ' c ≠ 0 := by
  simp only [contextPosterior_ne_zero_iff, ne_eq, hu, hℓ]

end Support

end Contexts

/-! ## The Bayesian weights carry more than the possibilities -/

/-- Two contexts over one variable with two values, each context favouring its own value two to one. -/
def flipContexts : Fin 2 → Unit → Fin 2 → ℕ := fun c _ x => if c = x then 2 else 1

/-- Evidence favouring the value `a` three to one. -/
def flipEvidence (a : Fin 2) : Unit → Fin 2 → ℕ := fun _ x => if x = a then 3 else 1

/-- **Same possibilities, opposite beliefs.** Both pieces of evidence give every value a nonzero weight, so both
contexts stay possible under either; the context favoured by the evidence for `0` is `0`, and by the evidence for `1`
is `1`. -/
theorem flip_contextPosterior :
    (∀ a c, contextPosterior flipContexts (flipEvidence a) c ≠ 0) ∧
      contextPosterior flipContexts (flipEvidence 0) 1 < contextPosterior flipContexts (flipEvidence 0) 0 ∧
      contextPosterior flipContexts (flipEvidence 1) 0 < contextPosterior flipContexts (flipEvidence 1) 1 := by
  decide

end Mettapedia.Algebra.AsymptoticSpectrum
