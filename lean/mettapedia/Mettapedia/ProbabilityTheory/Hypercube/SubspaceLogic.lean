module

public import Mettapedia.ProbabilityTheory.Hypercube.OrthomodularVertex
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Subspace logic: the quantum vertex in Hilbert space

Birkhoff and von Neumann ("The logic of quantum mechanics", Ann. of Math. 37 (1936) 823–843)
read the propositions about a quantum system as the closed subspaces of its Hilbert space,
ordered by inclusion, with the orthogonal complement as negation. This module places the
orthomodular lattice `MO2` of the hypercube's quantum vertex inside that lattice and identifies
its valuation `bornMO2` with the Born rule.

## Results

* `instOrthomodularLattice`: the subspaces of a finite-dimensional inner product space form an
  orthomodular lattice, with Mathlib's lattice and bounded order and `oc K = Kᗮ`.
* `distrib_iff_finrank_le_one`: the subspace lattice of a finite-dimensional vector space is
  distributive exactly in dimension at most one. On a qubit three lines violate the distributive
  law (`euclideanSpace_two_not_distrib`); in dimension one the law holds
  (`euclideanSpace_one_distrib`).
* `IsOrthoEmbedding`, `mo2Map`, `mo2Map_isOrthoEmbedding_iff`: MO2 embeds in an orthomodular
  lattice along `p, q` exactly when every answer to the first question meets every answer to the
  second only in `⊥`.
* `mo2Map_lines_isOrthoEmbedding`: in a plane, two lines that are neither equal nor orthogonal
  span a copy of MO2.
* `lineMap_isOrthoEmbedding_iff`, `lineMap_isOrthoEmbedding_of_orthonormal`: two orthogonal bases
  of a plane realize MO2 by `a ↦ ⟨e₀⟩, a' ↦ ⟨e₁⟩, b ↦ ⟨f₀⟩, b' ↦ ⟨f₁⟩` exactly when `f₀` is
  parallel to neither `e₀` nor `e₁`; otherwise `b` collapses onto `a` or `a'`.
* `unitary_isOrthoEmbedding_iff`: the computational basis and its image under a unitary `U`
  realize MO2 exactly when no entry of `U` is zero (`unitary_col_ne_zero_iff`: for a `2 × 2`
  unitary this is the first column). Positive control `hadamardLines_isOrthoEmbedding`; negative
  control `diagonal_collapse`.
* `bornMO2_eq_norm_sq_starProjection`: on the lines of the computational basis and of the rotated
  basis `(e₀ ± e₁)/√2` (`hadamardLines`, an embedding by `hadamardLines_isOrthoEmbedding`),
  `bornMO2 (ψ 0) (ψ 1)` is the squared length of the orthogonal projection of the unit vector
  `ψ`: the valuation of the quantum vertex is the Born rule.

## Reading

L. G. Meredith (*Finding Mind*, draft, Ch. 33 and Ch. 39) holds that complex amplitudes give
interference and do not by themselves give the Born rule. Here the Born rule enters as the
squared length of a projection on the subspace lattice. Which assignments of weights to
amplitudes are forced to be Born weights, and why a qubit alone does not force them (Gleason,
1957), is the subject of `Mettapedia.ProbabilityTheory.QuantumProbability.BornRule`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.ProbabilityTheory.Hypercube.SubspaceLogic

open Mettapedia.ProbabilityTheory.Hypercube.OrthomodularVertex
open OrthomodularLattice (oc oc_oc oc_antitone inf_oc sup_oc)
open Module (finrank)
open scoped InnerProductSpace

/-! ## Orthocomplement laws -/

section Ortho

variable {α : Type*} [OrthomodularLattice α]

theorem oc_le_oc_iff {x y : α} : oc x ≤ oc y ↔ y ≤ x :=
  ⟨fun h => by simpa only [oc_oc] using oc_antitone _ _ h, oc_antitone _ _⟩

theorem oc_bot : oc (⊥ : α) = ⊤ := by
  simpa only [bot_sup_eq] using sup_oc (⊥ : α)

theorem oc_top : oc (⊤ : α) = ⊥ := by
  simpa only [top_inf_eq] using inf_oc (⊤ : α)

/-- De Morgan's law for the orthocomplement. -/
theorem oc_sup (x y : α) : oc (x ⊔ y) = oc x ⊓ oc y := by
  refine le_antisymm (le_inf (oc_antitone _ _ le_sup_left) (oc_antitone _ _ le_sup_right)) ?_
  rw [← oc_le_oc_iff, oc_oc]
  exact sup_le (by simpa only [oc_oc] using oc_antitone _ _ (inf_le_left : oc x ⊓ oc y ≤ oc x))
    (by simpa only [oc_oc] using oc_antitone _ _ (inf_le_right : oc x ⊓ oc y ≤ oc y))

theorem sup_eq_oc_inf (x y : α) : x ⊔ y = oc (oc x ⊓ oc y) := by
  rw [← oc_sup, oc_oc]

theorem oc_inf_self (x : α) : oc x ⊓ x = ⊥ := by
  rw [inf_comm, inf_oc]

theorem oc_sup_self (x : α) : oc x ⊔ x = ⊤ := by
  rw [sup_comm, sup_oc]

end Ortho

/-! ## Embeddings of MO2 -/

/-- An embedding of orthomodular lattices: an injective map preserving `⊓`, `⊔` and the
orthocomplement. -/
structure IsOrthoEmbedding {α β : Type*} [OrthomodularLattice α] [OrthomodularLattice β]
    (f : α → β) : Prop where
  injective : Function.Injective f
  map_inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y
  map_sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y
  map_oc : ∀ x, f (oc x) = oc (f x)

section MO2Map

variable {α : Type*} [OrthomodularLattice α]

/-- The map `MO2 → α` sending the first question to `p`, the second to `q`, and the negated
answers to their orthocomplements. -/
def mo2Map (p q : α) : MO2 → α
  | .bot => ⊥
  | .top => ⊤
  | .a => p
  | .a' => oc p
  | .b => q
  | .b' => oc q

private theorem mo2_inf (x y : MO2) : x ⊓ y = MO2.infM x y := rfl
private theorem mo2_sup (x y : MO2) : x ⊔ y = MO2.supM x y := rfl
private theorem mo2_oc (x : MO2) : oc x = MO2.ocM x := rfl

private theorem not_bot_and_oc_bot {x : α} (hne : (⊥ : α) ≠ ⊤) (hx : x = ⊥) (hx' : oc x = ⊥) :
    False :=
  hne (by rw [← hx', hx, oc_bot])

/-- **MO2 embeds along any totally incompatible pair.** If every answer to the first question
meets every answer to the second only in `⊥`, the two questions span a copy of MO2. -/
theorem mo2Map_isOrthoEmbedding {p q : α} (hne : (⊥ : α) ≠ ⊤) (h₁ : p ⊓ q = ⊥)
    (h₂ : p ⊓ oc q = ⊥) (h₃ : oc p ⊓ q = ⊥) (h₄ : oc p ⊓ oc q = ⊥) :
    IsOrthoEmbedding (mo2Map p q) := by
  have s₁ : p ⊔ q = ⊤ := by rw [sup_eq_oc_inf, h₄, oc_bot]
  have s₂ : p ⊔ oc q = ⊤ := by rw [sup_eq_oc_inf, oc_oc, h₃, oc_bot]
  have s₃ : oc p ⊔ q = ⊤ := by rw [sup_eq_oc_inf, oc_oc, h₂, oc_bot]
  have s₄ : oc p ⊔ oc q = ⊤ := by rw [sup_eq_oc_inf, oc_oc, oc_oc, h₁, oc_bot]
  have h₁' : q ⊓ p = ⊥ := by rw [inf_comm, h₁]
  have h₂' : oc q ⊓ p = ⊥ := by rw [inf_comm, h₂]
  have h₃' : q ⊓ oc p = ⊥ := by rw [inf_comm, h₃]
  have h₄' : oc q ⊓ oc p = ⊥ := by rw [inf_comm, h₄]
  have s₁' : q ⊔ p = ⊤ := by rw [sup_comm, s₁]
  have s₂' : oc q ⊔ p = ⊤ := by rw [sup_comm, s₂]
  have s₃' : q ⊔ oc p = ⊤ := by rw [sup_comm, s₃]
  have s₄' : oc q ⊔ oc p = ⊤ := by rw [sup_comm, s₄]
  have np : p ≠ ⊥ := fun hp => not_bot_and_oc_bot (x := q) hne
    (by rwa [hp, oc_bot, top_inf_eq] at h₃) (by rwa [hp, oc_bot, top_inf_eq] at h₄)
  have np' : oc p ≠ ⊥ := fun hp => not_bot_and_oc_bot (x := q) hne
    (by rwa [← oc_oc p, hp, oc_bot, top_inf_eq] at h₁)
    (by rwa [← oc_oc p, hp, oc_bot, top_inf_eq] at h₂)
  have nq : q ≠ ⊥ := fun hq => not_bot_and_oc_bot (x := p) hne
    (by rwa [hq, oc_bot, inf_top_eq] at h₂) (by rwa [hq, oc_bot, inf_top_eq] at h₄)
  have nq' : oc q ≠ ⊥ := fun hq => not_bot_and_oc_bot (x := p) hne
    (by rwa [← oc_oc q, hq, oc_bot, inf_top_eq] at h₁)
    (by rwa [← oc_oc q, hq, oc_bot, inf_top_eq] at h₃)
  have tp : p ≠ ⊤ := fun h => np' (by rw [h, oc_top])
  have tp' : oc p ≠ ⊤ := fun h => np (by rw [← oc_oc p, h, oc_top])
  have tq : q ≠ ⊤ := fun h => nq' (by rw [h, oc_top])
  have tq' : oc q ≠ ⊤ := fun h => nq (by rw [← oc_oc q, h, oc_top])
  have d₁ : p ≠ oc p := fun h => np (by rw [← inf_idem p]; nth_rw 2 [h]; exact inf_oc p)
  have d₂ : q ≠ oc q := fun h => nq (by rw [← inf_idem q]; nth_rw 2 [h]; exact inf_oc q)
  have d₃ : p ≠ q := fun h => np (by rw [← inf_idem p]; nth_rw 2 [h]; exact h₁)
  have d₄ : p ≠ oc q := fun h => np (by rw [← inf_idem p]; nth_rw 2 [h]; exact h₂)
  have d₅ : oc p ≠ q := fun h => np' (by rw [← inf_idem (oc p)]; nth_rw 2 [h]; exact h₃)
  have d₆ : oc p ≠ oc q := fun h => np' (by rw [← inf_idem (oc p)]; nth_rw 2 [h]; exact h₄)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp only [mo2Map] at h <;>
      first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  · intro x y
    cases x <;> cases y <;>
      simp only [mo2_inf, MO2.infM, mo2Map, inf_idem, bot_inf_eq, inf_bot_eq, top_inf_eq,
        inf_top_eq, inf_oc, oc_inf_self, h₁, h₂, h₃, h₄, h₁', h₂', h₃', h₄']
  · intro x y
    cases x <;> cases y <;>
      simp only [mo2_sup, MO2.supM, mo2Map, sup_idem, bot_sup_eq, sup_bot_eq, top_sup_eq,
        sup_top_eq, sup_oc, oc_sup_self, s₁, s₂, s₃, s₄, s₁', s₂', s₃', s₄']
  · intro x
    cases x <;> simp only [mo2_oc, MO2.ocM, mo2Map, oc_bot, oc_top, oc_oc]

/-- **MO2 embeddings are exactly totally incompatible pairs.** -/
theorem mo2Map_isOrthoEmbedding_iff {p q : α} :
    IsOrthoEmbedding (mo2Map p q) ↔
      (⊥ : α) ≠ ⊤ ∧ p ⊓ q = ⊥ ∧ p ⊓ oc q = ⊥ ∧ oc p ⊓ q = ⊥ ∧ oc p ⊓ oc q = ⊥ := by
  refine ⟨fun e => ⟨fun h => ?_, (e.map_inf .a .b).symm, (e.map_inf .a .b').symm,
    (e.map_inf .a' .b).symm, (e.map_inf .a' .b').symm⟩, fun ⟨hne, h₁, h₂, h₃, h₄⟩ =>
    mo2Map_isOrthoEmbedding hne h₁ h₂ h₃ h₄⟩
  exact absurd (e.injective (a₁ := MO2.bot) (a₂ := MO2.top) h) (by decide)

end MO2Map

/-! ## The orthomodular lattice of subspaces -/

section Instance

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Birkhoff–von Neumann.** The subspaces of a finite-dimensional inner product space, with
Mathlib's lattice structure and the orthogonal complement, form an orthomodular lattice. -/
instance instOrthomodularLattice : OrthomodularLattice (Submodule 𝕜 E) where
  toLattice := inferInstance
  toBoundedOrder := inferInstance
  oc K := Kᗮ
  oc_oc K := K.orthogonal_orthogonal
  oc_antitone _ _ h := Submodule.orthogonal_le h
  inf_oc K := K.inf_orthogonal_eq_bot
  sup_oc _ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  orthomodular _ _ h := (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h).symm

@[simp] theorem oc_eq (K : Submodule 𝕜 E) : oc K = Kᗮ := rfl

/-- The lattice carried by the instance is Mathlib's, up to reducible unfolding. -/
example : (OrthomodularLattice.toLattice : Lattice (Submodule 𝕜 E)) =
    (inferInstance : CompleteLattice (Submodule 𝕜 E)).toLattice := by
  with_reducible_and_instances rfl

/-- The bounded order carried by the instance is Mathlib's, up to reducible unfolding. -/
example : (OrthomodularLattice.toBoundedOrder : BoundedOrder (Submodule 𝕜 E)) =
    (inferInstance : CompleteLattice (Submodule 𝕜 E)).toBoundedOrder := by
  with_reducible_and_instances rfl

end Instance

/-! ## Distributivity holds exactly in dimension at most one -/

section Distributivity

variable {R V : Type*} [DivisionRing R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]

theorem eq_bot_or_eq_top_of_finrank_le_one (h : finrank R V ≤ 1) (A : Submodule R V) :
    A = ⊥ ∨ A = ⊤ := by
  have hA := Submodule.finrank_le A
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hA.trans h) with h0 | h1
  · exact Or.inl (Submodule.finrank_eq_zero.1 h0)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (by omega))

/-- **The subspace lattice is distributive exactly in dimension at most one.** In dimension at
least two, the lines of independent `x`, `y` and `x + y` violate the distributive law. -/
theorem distrib_iff_finrank_le_one :
    (∀ A B C : Submodule R V, A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C) ↔ finrank R V ≤ 1 := by
  constructor
  · intro hd
    by_contra hlt
    rw [not_le] at hlt
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := R) (by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hlt hx
    rw [LinearIndependent.pair_iff] at hxy
    have hA : R ∙ (x + y) ≤ (R ∙ x) ⊔ (R ∙ y) :=
      (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.add_mem_sup (Submodule.mem_span_singleton_self x)
          (Submodule.mem_span_singleton_self y))
    have hB : (R ∙ (x + y)) ⊓ (R ∙ x) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz.1
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hz.2
      have := hxy (b - a) (-a) (by rw [sub_smul, neg_smul, hb, smul_add]; abel)
      rw [neg_eq_zero.1 this.2, zero_smul]
    have hC : (R ∙ (x + y)) ⊓ (R ∙ y) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz.1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hz.2
      have := hxy a (a - c) (by rw [sub_smul, hc, smul_add]; abel)
      rw [this.1, zero_smul]
    have h := hd (R ∙ (x + y)) (R ∙ x) (R ∙ y)
    rw [inf_eq_left.2 hA, hB, hC, sup_bot_eq, Submodule.span_singleton_eq_bot] at h
    exact one_ne_zero (hxy 1 1 (by rw [one_smul, one_smul, h])).1
  · intro h A B C
    rcases eq_bot_or_eq_top_of_finrank_le_one h A with rfl | rfl <;>
    rcases eq_bot_or_eq_top_of_finrank_le_one h B with rfl | rfl <;>
    rcases eq_bot_or_eq_top_of_finrank_le_one h C with rfl | rfl <;> simp

/-- **A qubit's subspace lattice is not distributive.** -/
theorem euclideanSpace_two_not_distrib :
    ¬ ∀ A B C : Submodule ℂ (EuclideanSpace ℂ (Fin 2)), A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
  rw [distrib_iff_finrank_le_one, finrank_euclideanSpace_fin]
  omega

/-- **Negative control**: in dimension one the subspace lattice is distributive. -/
theorem euclideanSpace_one_distrib :
    ∀ A B C : Submodule ℂ (EuclideanSpace ℂ (Fin 1)), A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
  rw [distrib_iff_finrank_le_one, finrank_euclideanSpace_fin]

end Distributivity

/-! ## Lines of a plane -/

section Lines

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Two distinct lines meet only in `0`. -/
theorem inf_eq_bot_of_finrank_eq_one [FiniteDimensional 𝕜 E] {K L : Submodule 𝕜 E}
    (hK : finrank 𝕜 K = 1) (hL : finrank 𝕜 L = 1) (h : K ≠ L) : K ⊓ L = ⊥ := by
  have hle : finrank 𝕜 ↥(K ⊓ L) ≤ 1 := hK ▸ Submodule.finrank_mono inf_le_left
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
  · exact Submodule.finrank_eq_zero.1 h0
  · exact absurd ((Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hK.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (h1.trans hL.symm))) h

/-- In a plane, the orthocomplement of a line is a line. -/
theorem finrank_orthogonal_of_finrank_eq_one [FiniteDimensional 𝕜 E] (hE : finrank 𝕜 E = 2)
    {K : Submodule 𝕜 E} (hK : finrank 𝕜 K = 1) : finrank 𝕜 Kᗮ = 1 := by
  have := K.finrank_add_finrank_orthogonal
  omega

/-- In a plane, the orthocomplement of the line of `v` is the line of any nonzero `w ⊥ v`. -/
theorem orthogonal_span_singleton_eq [FiniteDimensional 𝕜 E] (hE : finrank 𝕜 E = 2) {v w : E}
    (hv : v ≠ 0) (hw : w ≠ 0) (h : ⟪v, w⟫_𝕜 = 0) : (𝕜 ∙ v)ᗮ = 𝕜 ∙ w :=
  (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h))
    ((finrank_span_singleton hw).trans
      (finrank_orthogonal_of_finrank_eq_one hE (finrank_span_singleton hv)).symm)).symm

/-- A nonzero vector on a line spans that line. -/
theorem span_singleton_eq_of_mem {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) (h : w ∈ 𝕜 ∙ v) :
    𝕜 ∙ w = 𝕜 ∙ v :=
  Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 h)
    ((finrank_span_singleton hw).trans (finrank_span_singleton hv).symm)

/-- **A qubit realizes MO2.** In a plane, two lines that are neither equal nor orthogonal,
with their orthocomplements, span a copy of MO2. -/
theorem mo2Map_lines_isOrthoEmbedding [FiniteDimensional 𝕜 E] (hE : finrank 𝕜 E = 2)
    {K L : Submodule 𝕜 E} (hK : finrank 𝕜 K = 1) (hL : finrank 𝕜 L = 1) (h₁ : L ≠ K)
    (h₂ : L ≠ Kᗮ) : IsOrthoEmbedding (mo2Map K L) := by
  have hK' := finrank_orthogonal_of_finrank_eq_one hE hK
  have hL' := finrank_orthogonal_of_finrank_eq_one hE hL
  have hne : (⊥ : Submodule 𝕜 E) ≠ ⊤ := fun h => by
    have hKb : K = ⊥ := eq_bot_iff.2 (h ▸ le_top)
    rw [hKb, finrank_bot] at hK
    exact zero_ne_one hK
  refine mo2Map_isOrthoEmbedding hne ?_ ?_ ?_ ?_
  · exact inf_eq_bot_of_finrank_eq_one hK hL (Ne.symm h₁)
  · exact inf_eq_bot_of_finrank_eq_one hK hL' fun h =>
      h₂ (by rw [oc_eq] at h; rw [h, L.orthogonal_orthogonal])
  · exact inf_eq_bot_of_finrank_eq_one hK' hL (Ne.symm h₂)
  · exact inf_eq_bot_of_finrank_eq_one hK' hL' fun h =>
      h₁ (by rw [oc_eq, oc_eq] at h; rw [← K.orthogonal_orthogonal, h, L.orthogonal_orthogonal])

variable (𝕜) in
/-- The six subspaces of two pairs of vectors: `a, a'` go to the lines of `e₀, e₁`, and `b, b'`
to the lines of `f₀, f₁`. -/
def lineMap (e₀ e₁ f₀ f₁ : E) : MO2 → Submodule 𝕜 E
  | .bot => ⊥
  | .top => ⊤
  | .a => 𝕜 ∙ e₀
  | .a' => 𝕜 ∙ e₁
  | .b => 𝕜 ∙ f₀
  | .b' => 𝕜 ∙ f₁

theorem lineMap_eq_mo2Map [FiniteDimensional 𝕜 E] (hE : finrank 𝕜 E = 2) {e₀ e₁ f₀ f₁ : E}
    (he₀ : e₀ ≠ 0) (he₁ : e₁ ≠ 0) (he : ⟪e₀, e₁⟫_𝕜 = 0) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0)
    (hf : ⟪f₀, f₁⟫_𝕜 = 0) : lineMap 𝕜 e₀ e₁ f₀ f₁ = mo2Map (𝕜 ∙ e₀) (𝕜 ∙ f₀) := by
  funext x
  cases x
  · rfl
  · rfl
  · rfl
  · exact (orthogonal_span_singleton_eq hE he₀ he₁ he).symm
  · rfl
  · exact (orthogonal_span_singleton_eq hE hf₀ hf₁ hf).symm

/-- **Two orthogonal bases of a plane in general position realize MO2.** The map
`a ↦ ⟨e₀⟩, a' ↦ ⟨e₁⟩, b ↦ ⟨f₀⟩, b' ↦ ⟨f₁⟩` is an embedding of orthomodular lattices exactly when
`f₀` is parallel to neither `e₀` nor `e₁`; otherwise `b` collapses onto `a` or `a'`. -/
theorem lineMap_isOrthoEmbedding_iff [FiniteDimensional 𝕜 E] (hE : finrank 𝕜 E = 2)
    {e₀ e₁ f₀ f₁ : E} (he₀ : e₀ ≠ 0) (he₁ : e₁ ≠ 0) (he : ⟪e₀, e₁⟫_𝕜 = 0) (hf₀ : f₀ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hf : ⟪f₀, f₁⟫_𝕜 = 0) :
    IsOrthoEmbedding (lineMap 𝕜 e₀ e₁ f₀ f₁) ↔ f₀ ∉ 𝕜 ∙ e₀ ∧ f₀ ∉ 𝕜 ∙ e₁ := by
  constructor
  · intro emb
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · exact absurd (emb.injective (a₁ := MO2.b) (a₂ := MO2.a)
        (span_singleton_eq_of_mem he₀ hf₀ hmem)) (by decide)
    · exact absurd (emb.injective (a₁ := MO2.b) (a₂ := MO2.a')
        (span_singleton_eq_of_mem he₁ hf₀ hmem)) (by decide)
  · rintro ⟨h₀, h₁⟩
    rw [lineMap_eq_mo2Map hE he₀ he₁ he hf₀ hf₁ hf]
    refine mo2Map_lines_isOrthoEmbedding hE (finrank_span_singleton he₀)
      (finrank_span_singleton hf₀) (fun h => h₀ ?_) (fun h => h₁ ?_)
    · exact h ▸ Submodule.mem_span_singleton_self f₀
    · rw [orthogonal_span_singleton_eq hE he₀ he₁ he] at h
      exact h ▸ Submodule.mem_span_singleton_self f₀

/-- The orthonormal form: an orthonormal pair `f₀, f₁` parallel to neither vector of an
orthonormal pair `e₀, e₁` of a plane realizes MO2. -/
theorem lineMap_isOrthoEmbedding_of_orthonormal [FiniteDimensional 𝕜 E] (hE : finrank 𝕜 E = 2)
    {e₀ e₁ f₀ f₁ : E} (he : Orthonormal 𝕜 ![e₀, e₁]) (hf : Orthonormal 𝕜 ![f₀, f₁])
    (h₀ : f₀ ∉ 𝕜 ∙ e₀) (h₁ : f₀ ∉ 𝕜 ∙ e₁) : IsOrthoEmbedding (lineMap 𝕜 e₀ e₁ f₀ f₁) :=
  (lineMap_isOrthoEmbedding_iff hE (he.ne_zero 0) (he.ne_zero 1) (he.2 zero_ne_one)
    (hf.ne_zero 0) (hf.ne_zero 1) (hf.2 zero_ne_one)).2 ⟨h₀, h₁⟩

end Lines

/-! ## The qubit: bases related by a unitary -/

section Qubit

variable {𝕜 : Type*} [RCLike 𝕜]

theorem mem_span_single_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι}
    {v : EuclideanSpace 𝕜 ι} :
    v ∈ 𝕜 ∙ EuclideanSpace.single i (1 : 𝕜) ↔ ∀ j, j ≠ i → v j = 0 := by
  constructor
  · intro hv j hj
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp [hj]
  · intro h
    refine Submodule.mem_span_singleton.2 ⟨v i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, h j hj]

/-- The image `U eⱼ` of a basis vector is the `j`-th column of `U`. -/
theorem toEuclideanLin_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι 𝕜) (i j : ι) :
    Matrix.toEuclideanLin U (EuclideanSpace.single j 1) i = U i j := by
  simp [Matrix.toLpLin_apply]

theorem inner_toEuclideanLin_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι 𝕜) (j k : ι) :
    ⟪Matrix.toEuclideanLin U (EuclideanSpace.single j 1),
      Matrix.toEuclideanLin U (EuclideanSpace.single k 1)⟫_𝕜 = (star U * U) j k := by
  simp [PiLp.inner_apply, toEuclideanLin_single_apply, Matrix.mul_apply, mul_comm]

/-- A `2 × 2` unitary has no zero entry exactly when its first column has none: its entries
satisfy `‖U₀₁‖ = ‖U₁₀‖` and `‖U₁₁‖ = ‖U₀₀‖`. -/
theorem unitary_col_ne_zero_iff (U : Matrix.unitaryGroup (Fin 2) 𝕜) :
    (∀ i, (U : Matrix (Fin 2) (Fin 2) 𝕜) i 0 ≠ 0) ↔
      ∀ i j, (U : Matrix (Fin 2) (Fin 2) 𝕜) i j ≠ 0 := by
  have h₁ := Matrix.mem_unitaryGroup_iff'.1 U.2
  have h₂ := Matrix.mem_unitaryGroup_iff.1 U.2
  have c₀ := congrArg RCLike.re (congrFun (congrFun h₁ 0) 0)
  have c₁ := congrArg RCLike.re (congrFun (congrFun h₁ 1) 1)
  have r₀ := congrArg RCLike.re (congrFun (congrFun h₂ 0) 0)
  simp [Matrix.mul_apply, Fin.sum_univ_two, RCLike.conj_mul, RCLike.mul_conj] at c₀ c₁ r₀
  have key : ∀ x y : 𝕜, ‖x‖ ^ 2 = ‖y‖ ^ 2 → (x = 0 ↔ y = 0) := fun x y h => by
    rw [← norm_eq_zero, ← norm_eq_zero (a := y), ← sq_eq_zero_iff (a := ‖x‖), h, sq_eq_zero_iff]
  have k₁ := key _ _ (show ‖(U : Matrix (Fin 2) (Fin 2) 𝕜) 0 1‖ ^ 2 =
    ‖(U : Matrix (Fin 2) (Fin 2) 𝕜) 1 0‖ ^ 2 by linarith)
  have k₂ := key _ _ (show ‖(U : Matrix (Fin 2) (Fin 2) 𝕜) 1 1‖ ^ 2 =
    ‖(U : Matrix (Fin 2) (Fin 2) 𝕜) 0 0‖ ^ 2 by linarith)
  simp only [Fin.forall_fin_two, ne_eq, k₁, k₂]
  tauto

/-- **Two bases related by a basis-changing unitary realize MO2.** For a unitary `U` on the
qubit, the computational lines `⟨e₀⟩, ⟨e₁⟩` and the rotated lines `⟨U e₀⟩, ⟨U e₁⟩` form a copy of
MO2 exactly when no entry of `U` is zero. -/
theorem unitary_isOrthoEmbedding_iff (U : Matrix.unitaryGroup (Fin 2) 𝕜) :
    IsOrthoEmbedding (lineMap 𝕜 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (Matrix.toEuclideanLin (U : Matrix (Fin 2) (Fin 2) 𝕜) (EuclideanSpace.single 0 1))
      (Matrix.toEuclideanLin (U : Matrix (Fin 2) (Fin 2) 𝕜) (EuclideanSpace.single 1 1))) ↔
      ∀ i j, (U : Matrix (Fin 2) (Fin 2) 𝕜) i j ≠ 0 := by
  have hU : star (U : Matrix (Fin 2) (Fin 2) 𝕜) * U = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have col_ne : ∀ j : Fin 2,
      Matrix.toEuclideanLin (U : Matrix (Fin 2) (Fin 2) 𝕜) (EuclideanSpace.single j 1) ≠ 0 := by
    intro j h
    have := inner_toEuclideanLin_single (U : Matrix (Fin 2) (Fin 2) 𝕜) j j
    rw [h, inner_zero_left, hU, Matrix.one_apply_eq] at this
    exact zero_ne_one this
  have single_ne : ∀ j : Fin 2, EuclideanSpace.single j (1 : 𝕜) ≠ 0 := fun j => by simp
  rw [← unitary_col_ne_zero_iff, lineMap_isOrthoEmbedding_iff (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := 2))
    (single_ne 0) (single_ne 1) (by simp [EuclideanSpace.inner_single_left]) (col_ne 0)
    (col_ne 1) (by rw [inner_toEuclideanLin_single, hU, Matrix.one_apply_ne zero_ne_one]),
    mem_span_single_iff, mem_span_single_iff, Fin.forall_fin_two]
  simp [Fin.forall_fin_two, toEuclideanLin_single_apply, and_comm]

/-- **Negative control**: a diagonal unitary leaves every basis line in place; `b` collapses
onto `a`, and MO2 is not realized. -/
theorem diagonal_collapse (d : Fin 2 → 𝕜)
    (hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin 2) 𝕜) :
    lineMap 𝕜 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single 0 1))
        (Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single 1 1)) .b =
      lineMap 𝕜 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single 0 1))
        (Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single 1 1)) .a ∧
    ¬ IsOrthoEmbedding (lineMap 𝕜 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single 0 1))
      (Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single 1 1))) := by
  have h10 : (Matrix.diagonal d) 1 0 = 0 := Matrix.diagonal_apply_ne _ (by decide)
  have hU : star (Matrix.diagonal d) * Matrix.diagonal d = 1 := Matrix.mem_unitaryGroup_iff'.1 hd
  have hf₀ : Matrix.toEuclideanLin (Matrix.diagonal d) (EuclideanSpace.single 0 1) ≠ 0 := by
    intro h
    have := inner_toEuclideanLin_single (Matrix.diagonal d) 0 0
    rw [h, inner_zero_left, hU, Matrix.one_apply_eq] at this
    exact zero_ne_one this
  refine ⟨span_singleton_eq_of_mem (by simp) hf₀ (mem_span_single_iff.2 ?_), fun h =>
    (unitary_isOrthoEmbedding_iff ⟨_, hd⟩).1 h 1 0 h10⟩
  intro j hj
  rw [Fin.eq_one_of_ne_zero j hj, toEuclideanLin_single_apply, h10]

/-! ## The Born valuation on the qubit's lines -/

/-- The computational lines `⟨e₀⟩, ⟨e₁⟩` and the rotated lines `⟨e₀ + e₁⟩, ⟨e₀ - e₁⟩`, which are
the lines of the rotated basis `(e₀ ± e₁)/√2`. -/
noncomputable def hadamardLines : MO2 → Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  lineMap ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)

/-- **Positive control**: the computational and rotated bases realize MO2. -/
theorem hadamardLines_isOrthoEmbedding : IsOrthoEmbedding hadamardLines := by
  refine (lineMap_isOrthoEmbedding_iff (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 2)) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left]) ?_ ?_ ?_).2 ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
    simp at this
  · intro h
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
    simp at this
  · simp [inner_add_left, inner_sub_right, EuclideanSpace.inner_single_left]
  · rw [mem_span_single_iff]
    intro h
    simpa using h 1 (by decide)
  · rw [mem_span_single_iff]
    intro h
    simpa using h 0 (by decide)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] in
/-- The squared length of the projection of `w` onto the line of `v`. -/
theorem norm_sq_starProjection_span (v w : E) :
    ‖(𝕜 ∙ v).starProjection w‖ ^ 2 = ‖⟪v, w⟫_𝕜‖ ^ 2 / ‖v‖ ^ 2 := by
  rw [Submodule.starProjection_singleton, norm_smul, norm_div, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _)]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    field_simp

/-- **The valuation of the quantum vertex is the Born rule.** For a unit vector `ψ` of the qubit,
`bornMO2` on its two amplitudes is, on every element of MO2, the squared length of the
orthogonal projection of `ψ` onto the corresponding subspace. -/
theorem bornMO2_eq_norm_sq_starProjection (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1)
    (p : MO2) : bornMO2 (ψ 0) (ψ 1) p = ‖(hadamardLines p).starProjection ψ‖ ^ 2 := by
  have two : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ) + EuclideanSpace.single 1 1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have two' : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ) - EuclideanSpace.single 1 1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  cases p
  · show (0 : ℝ) = ‖(⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection ψ‖ ^ 2
    rw [Submodule.starProjection_bot]
    simp
  · show (1 : ℝ) = ‖(⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection ψ‖ ^ 2
    rw [Submodule.starProjection_top]
    simp [hψ]
  · show Complex.normSq (ψ 0) = ‖(ℂ ∙ EuclideanSpace.single 0 1).starProjection ψ‖ ^ 2
    rw [norm_sq_starProjection_span, EuclideanSpace.inner_single_left]
    simp [Complex.normSq_eq_norm_sq]
  · show Complex.normSq (ψ 1) = ‖(ℂ ∙ EuclideanSpace.single 1 1).starProjection ψ‖ ^ 2
    rw [norm_sq_starProjection_span, EuclideanSpace.inner_single_left]
    simp [Complex.normSq_eq_norm_sq]
  · show Complex.normSq (ψ 0 + ψ 1) / 2 = ‖(ℂ ∙ (EuclideanSpace.single 0 1 +
      EuclideanSpace.single 1 1)).starProjection ψ‖ ^ 2
    rw [norm_sq_starProjection_span, two, inner_add_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp [Complex.normSq_eq_norm_sq]
  · show Complex.normSq (ψ 0 - ψ 1) / 2 = ‖(ℂ ∙ (EuclideanSpace.single 0 1 -
      EuclideanSpace.single 1 1)).starProjection ψ‖ ^ 2
    rw [norm_sq_starProjection_span, two', inner_sub_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    simp [Complex.normSq_eq_norm_sq]

end Qubit

end Mettapedia.ProbabilityTheory.Hypercube.SubspaceLogic
