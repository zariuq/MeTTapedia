module

public import Mettapedia.Algebra.AsymptoticSpectrum.Freshness
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.RingTheory.Flat.Basic

/-!
# Flattening rank: a spectral point

Split the parties by a cut `s` into two sides. A table over a field is then a matrix, its rows indexed by the joint
values of one side and its columns by those of the other (`cutMatrix`). Its rank is a spectral point whenever the cut
is nontrivial (`flatteningPoint`):

* local maps multiply the flattening on both sides, so they cannot raise its rank;
* the flattening of a tensor product is the Kronecker product of the flattenings, and rank multiplies
  (`rank_kronecker`);
* the flattening of a direct sum is block diagonal up to zero rows and columns, and rank adds;
* the unit table flattens to the `1 × 1` identity.

A wire between the two sides of the cut is valued `q`, one on a single side `1`
(`le_rank_cutMatrix_sharedLabel_of_split`, `rank_cutMatrix_sharedLabel_le_one_of_side`).
So the price of freshness becomes concrete: a run that makes a fresh name known on both sides of a cut sends it across
that cut (`exists_send_across_cut`).

The route of `rank_kronecker` and of the block-diagonal rank follows OpenAI's formalization accompanying *Euclidean
geometry in the asymptotic spectrum of tensors* (2026), modules `KroneckerRank` and `BlockDiagRank`.
-/


@[expose] public section

namespace Mettapedia.Algebra.AsymptoticSpectrum

open Finset Matrix

open scoped Kronecker

section MatrixRank

variable {K : Type*} [Field K]

/-- Matrix rank is multiplicative on Kronecker products: the range of a Kronecker product is the tensor product of
the ranges, and over a field the tensor product of subspaces embeds. -/
theorem rank_kronecker {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) : (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

/-- The rank of a block diagonal matrix is the sum of the ranks of its blocks. -/
theorem rank_fromBlocks_diagonal {I J I' J' : Type*} [Fintype J] [Fintype J'] (A : Matrix I J K)
    (B : Matrix I' J' K) : (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I I' K K
  let d := LinearEquiv.sumArrowLequivProdArrow J J' K K
  have h : (Matrix.fromBlocks A 0 0 B).mulVecLin =
      e.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap B.mulVecLin) ∘ₗ d.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext (i | i) <;> simp [Matrix.fromBlocks_mulVec, e, d] <;> rfl
  rw [Matrix.rank, h, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  rfl

/-- **Sandwich.** If `M = E * X * F` and `X = E' * M * F'`, then `M` and `X` have the same rank. -/
theorem rank_eq_of_sandwich {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    {M : Matrix m n K} {X : Matrix m' n' K} {E : Matrix m m' K} {F : Matrix n' n K} {E' : Matrix m' m K}
    {F' : Matrix n n' K} (h₁ : M = E * X * F) (h₂ : X = E' * M * F') : M.rank = X.rank :=
  le_antisymm (h₁ ▸ (rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
    (h₂ ▸ (rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

end MatrixRank

/-! ## The flattening across a cut -/

section Cut

variable {K : Type*} [Field K] {J : Type} [Fintype J] [DecidableEq J] (s : J → Prop) [DecidablePred s]

/-- The joint value that takes the parties in `s` from `r` and the others from `c`. -/
def glue {V : J → Type*} (r : (i : {i // s i}) → V i) (c : (i : {i // ¬ s i}) → V i) : (j : J) → V j :=
  fun j => if h : s j then r ⟨j, h⟩ else c ⟨j, h⟩

/-- The flattening of a table across the cut `s`: its rows are the joint values of the parties in `s`, its columns
those of the others. -/
def cutMatrix {V : J → Type*} (T : Table K V) : Matrix ((i : {i // s i}) → V i) ((i : {i // ¬ s i}) → V i) K :=
  fun r c => T (glue s r c)

omit [Fintype J] [DecidableEq J] in
@[simp] theorem glue_left {V : J → Type*} (r : (i : {i // s i}) → V i) (c : (i : {i // ¬ s i}) → V i)
    (i : {i // s i}) : glue s r c i = r i := by
  simp [glue, i.property]

omit [Fintype J] [DecidableEq J] in
@[simp] theorem glue_right {V : J → Type*} (r : (i : {i // s i}) → V i) (c : (i : {i // ¬ s i}) → V i)
    (i : {i // ¬ s i}) : glue s r c i = c i := by
  simp [glue, i.property]

/-- **Local maps multiply the flattening on both sides**, by the products of the local maps on each side. -/
theorem cutMatrix_restrict {V W : J → Type*} [∀ j, Fintype (V j)] (M : ∀ j, W j → V j → K) (T : Table K V) :
    cutMatrix s (restrict M T) =
      (Matrix.of fun (r : (i : {i // s i}) → W i) (a : (i : {i // s i}) → V i) => ∏ i : {i // s i}, M i (r i) (a i)) *
        cutMatrix s T *
        Matrix.of fun (a : (i : {i // ¬ s i}) → V i) (c : (i : {i // ¬ s i}) → W i) => ∏ i : {i // ¬ s i}, M i (c i) (a i) := by
  classical
  ext r c
  rw [cutMatrix, restrict, ← (Equiv.piEquivPiSubtypeProd s V).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [show ∀ p : ((i : {i // s i}) → V i) × ((i : {i // ¬ s i}) → V i),
    (Equiv.piEquivPiSubtypeProd s V).symm p = glue s p.1 p.2 from fun _ => rfl]
  rw [← Fintype.prod_subtype_mul_prod_subtype s]
  simp only [glue_left, glue_right, cutMatrix]
  ring

/-- Local maps cannot raise the rank of a flattening. -/
theorem rank_cutMatrix_restrict_le {V W : J → Type*} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)]
    (M : ∀ j, W j → V j → K) (T : Table K V) : (cutMatrix s (restrict M T)).rank ≤ (cutMatrix s T).rank := by
  rw [cutMatrix_restrict]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- Pairs of joint values, read value by value. -/
def pairEquiv {ι : Type*} (V V' : ι → Type*) : ((i : ι) → V i × V' i) ≃ ((i : ι) → V i) × ((i : ι) → V' i) where
  toFun v := (fun i => (v i).1, fun i => (v i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype J] [DecidableEq J] in
/-- **The flattening of a tensor product is the Kronecker product of the flattenings.** -/
theorem cutMatrix_tensor {V V' : J → Type*} (T : Table K V) (T' : Table K V') :
    cutMatrix s (tensor T T') =
      (cutMatrix s T ⊗ₖ cutMatrix s T').submatrix (pairEquiv _ _) (pairEquiv _ _) := by
  ext r c
  simp only [cutMatrix, tensor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pairEquiv, Equiv.coe_fn_mk]
  congr 1 <;> congr 1 <;> funext j <;> by_cases h : s j <;> simp [glue, h]

/-- **The flattening of a direct sum** is the block diagonal matrix of the flattenings, once the joint values from a
single summand are embedded and every other row and column, which vanishes, is dropped. Both sides of the cut must be
inhabited. -/
theorem rank_cutMatrix_directSum (hs : ∃ i, s i) (hns : ∃ i, ¬ s i) {V V' : J → Type*} [∀ j, Fintype (V j)]
    [∀ j, Fintype (V' j)] (T : Table K V) (T' : Table K V') :
    (cutMatrix s (directSum T T')).rank = (cutMatrix s T).rank + (cutMatrix s T').rank := by
  classical
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨k₀, hk₀⟩ := hns
  have : Nonempty J := ⟨i₀⟩
  -- embeddings of the joint values from one summand
  let ρ : ((i : {i // s i}) → V i) ⊕ ((i : {i // s i}) → V' i) → (i : {i // s i}) → V i ⊕ V' i :=
    Sum.elim (fun a i => Sum.inl (a i)) (fun b i => Sum.inr (b i))
  let γ : ((i : {i // ¬ s i}) → V i) ⊕ ((i : {i // ¬ s i}) → V' i) → (i : {i // ¬ s i}) → V i ⊕ V' i :=
    Sum.elim (fun a i => Sum.inl (a i)) (fun b i => Sum.inr (b i))
  have hρ : Function.Injective ρ := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (funext fun i => Sum.inl_injective (congrFun h i))
    · exact absurd (congrFun h ⟨i₀, hi₀⟩) (by simp [ρ])
    · exact absurd (congrFun h ⟨i₀, hi₀⟩) (by simp [ρ])
    · exact congrArg Sum.inr (funext fun i => Sum.inr_injective (congrFun h i))
  have hγ : Function.Injective γ := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (funext fun i => Sum.inl_injective (congrFun h i))
    · exact absurd (congrFun h ⟨k₀, hk₀⟩) (by simp [γ])
    · exact absurd (congrFun h ⟨k₀, hk₀⟩) (by simp [γ])
    · exact congrArg Sum.inr (funext fun i => Sum.inr_injective (congrFun h i))
  set Mx := cutMatrix s (directSum T T')
  set Bl := Matrix.fromBlocks (cutMatrix s T) 0 0 (cutMatrix s T')
  -- on embedded joint values the flattening is the block matrix
  have hKA : ∀ x y, Mx (ρ x) (γ y) = Bl x y := by
    rintro (a | a) (b | b)
    · have : glue (V := fun j => V j ⊕ V' j) s (ρ (Sum.inl a)) (γ (Sum.inl b)) = fun j => Sum.inl (glue s a b j) := by
        funext j; by_cases h : s j <;> simp [glue, h, ρ, γ]
      simp only [Mx, Bl, cutMatrix, this, directSum_inl, Matrix.fromBlocks_apply₁₁]
    · have : (glue (V := fun j => V j ⊕ V' j) s (ρ (Sum.inl a)) (γ (Sum.inr b)) i₀).isLeft := by simp [glue, hi₀, ρ]
      have h' : (glue (V := fun j => V j ⊕ V' j) s (ρ (Sum.inl a)) (γ (Sum.inr b)) k₀).isRight := by simp [glue, hk₀, γ]
      simp only [Mx, Bl, cutMatrix, directSum_mixed _ _ _ this h', Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · have : (glue (V := fun j => V j ⊕ V' j) s (ρ (Sum.inr a)) (γ (Sum.inl b)) k₀).isLeft := by simp [glue, hk₀, γ]
      have h' : (glue (V := fun j => V j ⊕ V' j) s (ρ (Sum.inr a)) (γ (Sum.inl b)) i₀).isRight := by simp [glue, hi₀, ρ]
      simp only [Mx, Bl, cutMatrix, directSum_mixed _ _ _ this h', Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · have : glue (V := fun j => V j ⊕ V' j) s (ρ (Sum.inr a)) (γ (Sum.inr b)) = fun j => Sum.inr (glue s a b j) := by
        funext j; by_cases h : s j <;> simp [glue, h, ρ, γ]
      simp only [Mx, Bl, cutMatrix, this, directSum_inr, Matrix.fromBlocks_apply₂₂]
  -- a row or a column that mixes the summands vanishes
  have isLeft_of : ∀ {α β : Type _} (x : α ⊕ β), x.isRight = false → x.isLeft = true := by
    intro α β x h; cases x <;> simp_all
  have isRight_of : ∀ {α β : Type _} (x : α ⊕ β), x.isLeft = false → x.isRight = true := by
    intro α β x h; cases x <;> simp_all
  have hrow : ∀ r c, r ∉ Set.range ρ → Mx r c = 0 := by
    intro r c hr
    have hL : ¬ ∀ i, (r i).isLeft = true := fun hL =>
      hr ⟨Sum.inl fun i => (r i).getLeft (hL i), funext fun i => by simp [ρ]⟩
    have hR : ¬ ∀ i, (r i).isRight = true := fun hR =>
      hr ⟨Sum.inr fun i => (r i).getRight (hR i), funext fun i => by simp [ρ]⟩
    push Not at hL hR
    obtain ⟨i, hi⟩ := hL
    obtain ⟨k, hk⟩ := hR
    exact directSum_mixed T T' (glue s r c) (i := k.val) (k := i.val)
      (by rw [glue_left]; exact isLeft_of _ (by simpa using hk))
      (by rw [glue_left]; exact isRight_of _ (by simpa using hi))
  have hcol : ∀ r c, c ∉ Set.range γ → Mx r c = 0 := by
    intro r c hc
    have hL : ¬ ∀ i, (c i).isLeft = true := fun hL =>
      hc ⟨Sum.inl fun i => (c i).getLeft (hL i), funext fun i => by simp [γ]⟩
    have hR : ¬ ∀ i, (c i).isRight = true := fun hR =>
      hc ⟨Sum.inr fun i => (c i).getRight (hR i), funext fun i => by simp [γ]⟩
    push Not at hL hR
    obtain ⟨i, hi⟩ := hL
    obtain ⟨k, hk⟩ := hR
    exact directSum_mixed T T' (glue s r c) (i := k.val) (k := i.val)
      (by rw [glue_right]; exact isLeft_of _ (by simpa using hk))
      (by rw [glue_right]; exact isRight_of _ (by simpa using hi))
  -- the sandwich: embed the block matrix, and select it back
  let E : Matrix ((i : {i // s i}) → V i ⊕ V' i) (((i : {i // s i}) → V i) ⊕ ((i : {i // s i}) → V' i)) K :=
    Matrix.of fun r x => if r = ρ x then 1 else 0
  let F : Matrix (((i : {i // ¬ s i}) → V i) ⊕ ((i : {i // ¬ s i}) → V' i)) ((i : {i // ¬ s i}) → V i ⊕ V' i) K :=
    Matrix.of fun y c => if c = γ y then 1 else 0
  have h₂ : Bl = Eᵀ * Mx * Fᵀ := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, F, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (hKA x y).symm
  have h₁ : Mx = E * Bl * F := by
    ext r c
    simp only [Matrix.mul_apply, E, F, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    by_cases hr : r ∈ Set.range ρ
    · obtain ⟨x₀, rfl⟩ := hr
      simp only [hρ.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases hc : c ∈ Set.range γ
      · obtain ⟨y₀, rfl⟩ := hc
        simp only [hγ.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        exact hKA x₀ y₀
      · rw [hcol _ _ hc]
        refine (Finset.sum_eq_zero fun y _ => ?_).symm
        rw [ite_eq_right fun h => hc ⟨y, h.symm⟩]
    · rw [hrow _ _ hr]
      refine (Finset.sum_eq_zero fun y _ => ?_).symm
      split_ifs
      · exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hr ⟨x, h.symm⟩
      · rfl
  rw [rank_eq_of_sandwich h₁ h₂, rank_fromBlocks_diagonal]

/-- The unit table flattens to the `1 × 1` matrix `1`. -/
theorem rank_cutMatrix_unitTable : (cutMatrix s (unitTable (R := K) (J := J))).rank = 1 := by
  classical
  have h₁ : cutMatrix s (unitTable (R := K) (J := J)) =
      (Matrix.of fun (_ : (i : {i // s i}) → Unit) (_ : Unit) => (1 : K)) * (1 : Matrix Unit Unit K) *
        Matrix.of fun (_ : Unit) (_ : (i : {i // ¬ s i}) → Unit) => (1 : K) := by
    ext r c
    simp [cutMatrix, unitTable, Matrix.mul_apply]
  have h₂ : (1 : Matrix Unit Unit K) =
      (Matrix.of fun (_ : Unit) (_ : (i : {i // s i}) → Unit) => (1 : K)) * cutMatrix s (unitTable (R := K) (J := J)) *
        Matrix.of fun (_ : (i : {i // ¬ s i}) → Unit) (_ : Unit) => (1 : K) := by
    ext u v
    simp [cutMatrix, unitTable, Matrix.mul_apply]
  rw [rank_eq_of_sandwich h₁ h₂, Matrix.rank_one, Fintype.card_unit]

/-- **Flattening rank across a nontrivial cut is a spectral point.** -/
noncomputable def flatteningPoint [Nonempty J] (hs : ∃ i, s i) (hns : ∃ i, ¬ s i) : SpectralPoint K J :=
  SpectralPoint.ofValuation (@fun _ _ T => ((cutMatrix s T).rank : NNReal))
    (@fun _ _ _ _ M T => by exact_mod_cast rank_cutMatrix_restrict_le s M T)
    (@fun _ _ _ _ T T' => by
      rw [cutMatrix_tensor, Matrix.rank_submatrix, rank_kronecker]
      push_cast
      ring)
    (@fun _ _ _ _ T T' => by
      rw [rank_cutMatrix_directSum s hs hns]
      push_cast
      ring)
    (by
      rw [rank_cutMatrix_unitTable]
      simp)
    (@fun V _ => by
      have : cutMatrix s (0 : Table K V) = 0 := by ext r c; rfl
      simp [this])

/-! ## Shared labels across a cut -/

/-- A label held on one side of the cut has flattening rank at most `1`: the other side holds `0`. -/
theorem rank_cutMatrix_sharedLabel_le_one_of_side {q : ℕ} [NeZero q] {S : Finset J}
    (hside : (∀ i ∈ S, s i) ∨ ∀ i ∈ S, ¬ s i) :
    (cutMatrix s (sharedLabel (R := K) S q)).rank ≤ 1 := by
  classical
  rcases hside with hS | hS
  · -- the columns hold only parties outside `S`, which must hold `0`
    have h : cutMatrix s (sharedLabel (R := K) S q) =
        (Matrix.of fun r (_ : Unit) => sharedLabel (R := K) S q (glue s r 0)) *
          Matrix.of fun (_ : Unit) (c : (i : {i // ¬ s i}) → Fin q) => if c = 0 then (1 : K) else 0 := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, cutMatrix]
      by_cases hc : c = 0
      · simp [hc]
      · rw [ite_eq_right hc, mul_zero]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
        simp only [sharedLabel]
        refine ite_eq_right fun h => hj ?_
        have := h.2 j (fun hjS => j.property (hS j hjS))
        simpa using this
    have hv : (Matrix.of fun (_ : Unit) (c : (i : {i // ¬ s i}) → Fin q) =>
        if c = 0 then (1 : K) else 0).rank ≤ 1 := by
      simpa using Matrix.rank_le_card_height (Matrix.of fun (_ : Unit) (c : (i : {i // ¬ s i}) → Fin q) =>
        if c = 0 then (1 : K) else 0)
    rw [h]
    exact (rank_mul_le_right _ _).trans hv
  · have h : cutMatrix s (sharedLabel (R := K) S q) =
        (Matrix.of fun (r : (i : {i // s i}) → Fin q) (_ : Unit) => if r = 0 then (1 : K) else 0) *
          Matrix.of fun (_ : Unit) c => sharedLabel (R := K) S q (glue s 0 c) := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, cutMatrix]
      by_cases hr : r = 0
      · simp [hr]
      · rw [ite_eq_right hr, zero_mul]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hr
        simp only [sharedLabel]
        refine ite_eq_right fun h => hj ?_
        have := h.2 j (fun hjS => (hS j hjS) j.property)
        simpa using this
    have hu : (Matrix.of fun (r : (i : {i // s i}) → Fin q) (_ : Unit) =>
        if r = 0 then (1 : K) else 0).rank ≤ 1 := by
      simpa using Matrix.rank_le_card_width (Matrix.of fun (r : (i : {i // s i}) → Fin q) (_ : Unit) =>
        if r = 0 then (1 : K) else 0)
    rw [h]
    exact (rank_mul_le_left _ _).trans hu

/-- A label shared across the cut has flattening rank at least `q`: its `q` values on one side meet the same `q` on
the other. -/
theorem le_rank_cutMatrix_sharedLabel_of_split {q : ℕ} [NeZero q] {S : Finset J} {a b : J} (ha : a ∈ S)
    (hsa : s a) (hb : b ∈ S) (hsb : ¬ s b) :
    q ≤ (cutMatrix s (sharedLabel (R := K) S q)).rank := by
  classical
  let ra : Fin q → (i : {i // s i}) → Fin q := fun x i => if (i : J) ∈ S then x else 0
  let cb : Fin q → (i : {i // ¬ s i}) → Fin q := fun x i => if (i : J) ∈ S then x else 0
  have entry : ∀ x y, cutMatrix s (sharedLabel (R := K) S q) (ra x) (cb y) = if x = y then 1 else 0 := by
    intro x y
    have hg : glue (V := fun _ => Fin q) s (ra x) (cb y) = fun j => if j ∈ S then (if s j then x else y) else 0 := by
      funext j
      by_cases hj : s j <;> by_cases hjS : j ∈ S <;> simp [glue, hj, hjS, ra, cb]
    unfold cutMatrix sharedLabel
    rw [hg]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, ite_eq_left]
      refine ⟨fun i hi j hj => ?_, fun j hj => by simp [hj]⟩
      by_cases h1 : s i <;> by_cases h2 : s j <;> simp [hi, hj, h1, h2]
    · rw [ite_eq_right hxy, ite_eq_right]
      intro h
      have := h.1 a ha b hb
      simp [ha, hb, hsa, hsb] at this
      exact hxy this
  have h : (1 : Matrix (Fin q) (Fin q) K) =
      (Matrix.of fun x r => if r = ra x then (1 : K) else 0) * cutMatrix s (sharedLabel (R := K) S q) *
        Matrix.of fun c y => if c = cb y then (1 : K) else 0 := by
    ext x y
    rw [Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [entry]
  calc q = (1 : Matrix (Fin q) (Fin q) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ ≤ _ := by rw [h]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end Cut

/-! ## A fresh name crosses every cut it spreads across -/

/-- **A run that makes a fresh name known on both sides of a cut sends it across that cut.** This is the price of
freshness at the flattening point of the cut: every wire within one side is worth at most `1`, and the shared label
across the cut is worth at least `q ≥ 2`. -/
theorem exists_send_across_cut {J : Type} [Fintype J] [DecidableEq J] (s : J → Prop) [DecidablePred s]
    {N : Type} [Fintype N] [DecidableEq N] {q : ℕ} [NeZero q] (hq : 2 ≤ q) (creator : N → J)
    (run : List (Send N J)) (hv : ValidRun (freshHolders creator) run) {x : N} {S : Finset J}
    (hSx : S ⊆ afterRun (freshHolders creator) run x) {a b : J} (ha : a ∈ S) (hsa : s a) (hb : b ∈ S)
    (hsb : ¬ s b) :
    ∃ m ∈ run, ¬ (s m.sender ↔ s m.receiver) := by
  classical
  by_contra hcross
  push Not at hcross
  have : Nonempty J := ⟨a⟩
  let F := flatteningPoint (K := ℚ) s ⟨a, hsa⟩ ⟨b, hsb⟩
  have hwire : ∀ m ∈ run, F.value (sharedLabel (R := ℚ) {m.sender, m.receiver} q) ≤ 1 := by
    intro m hm
    have hside : (∀ i ∈ ({m.sender, m.receiver} : Finset J), s i) ∨
        ∀ i ∈ ({m.sender, m.receiver} : Finset J), ¬ s i := by
      by_cases h : s m.sender
      · left; intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h
        · rw [Finset.mem_singleton.mp hi]; exact (hcross m hm).mp h
      · right; intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h
        · rw [Finset.mem_singleton.mp hi]; exact fun h' => h ((hcross m hm).mpr h')
    show ((cutMatrix s (sharedLabel (R := ℚ) {m.sender, m.receiver} q)).rank : NNReal) ≤ 1
    exact_mod_cast rank_cutMatrix_sharedLabel_le_one_of_side (K := ℚ) (q := q) s hside
  have hlist : ∀ l : List (Send N J), (∀ m ∈ l, F.value (sharedLabel (R := ℚ) {m.sender, m.receiver} q) ≤ 1) →
      wireValue F q l ≤ 1 := by
    intro l
    induction l with
    | nil => intro _; simp [wireValue]
    | cons m rest ih =>
      intro hl
      simp only [wireValue, List.map_cons, List.prod_cons]
      exact mul_le_one' (hl m List.mem_cons_self) (ih fun m' hm' => hl m' (List.mem_cons_of_mem _ hm'))
  have hprod : wireValue F q run ≤ 1 := hlist run hwire
  have hlow : (q : NNReal) ≤ F.value (sharedLabel (R := ℚ) S q) := by
    show (q : NNReal) ≤ ((cutMatrix s (sharedLabel (R := ℚ) S q)).rank : NNReal)
    exact_mod_cast le_rank_cutMatrix_sharedLabel_of_split (K := ℚ) s ha hsa hb hsb
  have hfresh := value_sharedLabel_le_wireValue (q := q) F creator run hv ⟨a, ha⟩ hSx
  have : (q : NNReal) ≤ 1 := hlow.trans (hfresh.trans hprod)
  have : q ≤ 1 := by exact_mod_cast this
  omega


end Mettapedia.Algebra.AsymptoticSpectrum
