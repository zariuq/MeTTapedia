module

public import Mettapedia.GSLT.Amplitude.TransferOperator
public import Mettapedia.GSLT.Amplitude.Contention
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRunsQuantum
public import Mathlib.LinearAlgebra.Matrix.Permanent

@[expose] public section

/-!
# Completion: what is normalized, and where

Meredith, *Finding Mind*, Section 39.3.2 and Proposition 39.2. Over `ℂ` the one-step image of
a configuration is a superposition of the outcomes of its maximal matchings, each matching
weighted by the product of the clause values of its candidates. Its squared norm is taken
**after** summing over the matchings with a common outcome (the fibre convention); this is the
record-respecting readout `endReadout` of `AnnotatedRunsQuantum`, computed exactly in `ℚ[i]`.

## The column is the fibre readout

* `stepColumn` is the column of the one-step operator: the amplitude of an outcome is the sum of
  the weights of the matchings that reach it. Its squared norm is the fibre readout
  (`sqNorm_stepColumn`), so a unit column is exactly the completion condition.
* Reindexing a family along a bijection that maps ends injectively keeps the readout
  (`endReadout_congr_bij`).

## Components factor in the readout

* **Independent families multiply** (`endReadout_pi`): when a step chooses one alternative in
  each of several families, weights multiply and outcomes are tuples, the readout is the
  product of the families' readouts.
* **Proposition 39.2, for a configuration** (`completionReadout_eq_prod`): when the outcome of a
  maximal matching is an injective function of the outcomes of its restrictions to the
  contention components (components write disjoint factors), the squared norm of the column
  is the product of the components' fibre readouts. So unit readouts in every component give a
  unit column (`completionReadout_eq_one`).
* **The per-component condition is not necessary at a configuration**
  (`completion_not_necessary`): two independent races with component readouts `2` and `1/2`
  have a unit column. It is necessary when it must hold at every sub-configuration made of some
  of the components (`prod_subsets_eq_one_iff`).
* **Without disjoint factors the readouts do not multiply** (`merged_outcomes_control`): two
  components emitting onto one channel, each with unit readout, merge the outcomes `(p, q)` and
  `(q, p)` and give squared norm `913/625`.

## Scattering, and the minimal interferometer

* **A component of `m` patterns and `m` data with a symmetric continuation carries the
  permanent** (`scattering_permanent`): all `m!` matchings reach one outcome, and the outcome's
  amplitude is `Matrix.permanent A` when the clause value of a matching is the product of
  per-pair values `A`. This is the permanent-shaped sum of Remarks 14.12 and 39.6.
* **The minimal interferometer** (`interferometer_symmetric`, `interferometer_distinguishing`):
  with two matchings of values `a`, `b`, a symmetric continuation reads `|a + b|²` and a
  distinguishing one reads `|a|² + |b|²`; at `b = -a` the symmetric reading is `0`.
* **Indistinguishable candidates do not raise the rate** (Remark 30.5,
  `identical_candidates_readout`): `m` candidates of one component with one value and one
  outcome read `m² |a|²`, so completion normalizes the outcome to probability one.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude

open Mettapedia.GSLT.Weighting (sqNorm)
open Mettapedia.Algebra.RationalComplexAmplitude (Amplitude born intoComplex born_agrees_complex)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRuns.AmplitudeRuns
  (fiber endReadout endReadout_of_one_end endReadout_of_injOn classicalWeight born_add
    interference born_zero)

/-! ## The column of the one-step operator -/

section Column

variable {β E : Type*} [DecidableEq E]

/-- **The column of the one-step operator**: the amplitude of an outcome `e` is the sum of the
weights of the alternatives that reach it. -/
noncomputable def stepColumn (ends : β → E) (amp : β → Amplitude) (B : Finset β) : E → ℂ :=
  fun e => intoComplex (∑ b ∈ fiber ends B e, amp b)

/-- **The squared norm of a column is the fibre readout.** -/
theorem sqNorm_stepColumn [Fintype E] (ends : β → E) (amp : β → Amplitude) (B : Finset β) :
    sqNorm (stepColumn ends amp B) = (endReadout ends amp B : ℝ) := by
  unfold sqNorm stepColumn endReadout
  rw [Rat.cast_sum]
  simp only [born_agrees_complex]
  refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
  have empty : fiber ends B e = ∅ := by
    ext b
    simp only [fiber, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hb hbe
    exact he (Finset.mem_image.mpr ⟨b, hb, hbe⟩)
  simp [empty]

/-- **Reindexing keeps the readout.** A bijection between two families that matches the
amplitudes and maps the ends injectively leaves the fibre readout unchanged. -/
theorem endReadout_congr_bij {β' E' : Type*} [DecidableEq E'] (ends : β → E)
    (amp : β → Amplitude) (B : Finset β) (ends' : β' → E') (amp' : β' → Amplitude)
    (B' : Finset β') (g : E → E') (g_inj : Function.Injective g) (i : ∀ b ∈ B, β')
    (hi : ∀ b hb, i b hb ∈ B') (i_inj : ∀ a ha b hb, i a ha = i b hb → a = b)
    (i_surj : ∀ b' ∈ B', ∃ b hb, i b hb = b')
    (h_ends : ∀ b hb, ends' (i b hb) = g (ends b)) (h_amp : ∀ b hb, amp' (i b hb) = amp b) :
    endReadout ends' amp' B' = endReadout ends amp B := by
  have image : B'.image ends' = (B.image ends).image g := by
    ext e'
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨b, hb, rfl⟩ := i_surj b' hb'
      exact ⟨ends b, ⟨b, hb, rfl⟩, (h_ends b hb).symm⟩
    · rintro ⟨e, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨i b hb, hi b hb, h_ends b hb⟩
  unfold endReadout
  rw [image, Finset.sum_image fun x _ y _ h => g_inj h]
  refine Finset.sum_congr rfl fun e _ => congrArg born ?_
  refine (Finset.sum_bij (fun b hb => i b (Finset.mem_filter.mp hb).1) ?_ ?_ ?_ ?_).symm
  · intro b hb
    obtain ⟨hbB, hbe⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hi b hbB, by rw [h_ends, hbe]⟩
  · intro a ha b hb h
    exact i_inj a _ b _ h
  · intro b' hb'
    obtain ⟨hb'B, hb'e⟩ := Finset.mem_filter.mp hb'
    obtain ⟨b, hb, rfl⟩ := i_surj b' hb'B
    refine ⟨b, Finset.mem_filter.mpr ⟨hb, g_inj ?_⟩, rfl⟩
    rw [← h_ends b hb, hb'e]
  · intro b hb
    exact (h_amp b _).symm

end Column

/-! ## Independent families multiply -/

section Product

variable {J : Type*} [Fintype J] [DecidableEq J] {β E : J → Type*} [∀ j, DecidableEq (E j)]

/-- The fibre of a tuple of ends is the product of the fibres. -/
theorem fiber_pi (B : ∀ j, Finset (β j)) (ends : ∀ j, β j → E j) (e : ∀ j, E j) :
    fiber (fun m : ∀ j, β j => fun j => ends j (m j)) (Fintype.piFinset B) e =
      Fintype.piFinset fun j => fiber (ends j) (B j) (e j) := by
  ext m
  simp only [fiber, Finset.mem_filter, Fintype.mem_piFinset, funext_iff]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

/-- **Independent families multiply.** A step choosing one alternative in each of several
families, with weights multiplying and outcomes forming a tuple, has the product of the
families' readouts. -/
theorem endReadout_pi (B : ∀ j, Finset (β j)) (ends : ∀ j, β j → E j)
    (amp : ∀ j, β j → Amplitude) :
    endReadout (fun m : ∀ j, β j => fun j => ends j (m j)) (fun m => ∏ j, amp j (m j))
        (Fintype.piFinset B) =
      ∏ j, endReadout (ends j) (amp j) (B j) := by
  classical
  have fibers := fiber_pi B ends
  have image : (Fintype.piFinset B).image (fun m : ∀ j, β j => fun j => ends j (m j)) =
      Fintype.piFinset fun j => (B j).image (ends j) := by
    ext e
    simp only [Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨m, hm, rfl⟩ j
      exact ⟨m j, hm j, rfl⟩
    · intro h
      choose m hm he using h
      exact ⟨m, hm, funext he⟩
  unfold endReadout
  rw [image]
  simp only [fibers]
  have inner : ∀ e : ∀ j, E j,
      born (∑ m ∈ Fintype.piFinset (fun j => fiber (ends j) (B j) (e j)), ∏ j, amp j (m j)) =
        ∏ j, born (∑ b ∈ fiber (ends j) (B j) (e j), amp j b) := by
    intro e
    rw [← Finset.prod_univ_sum, map_prod]
  simp only [inner]
  exact (Finset.prod_univ_sum (fun j => (B j).image (ends j))
    (fun j e => born (∑ b ∈ fiber (ends j) (B j) e, amp j b))).symm

end Product

/-! ## Proposition 39.2 at a configuration -/

section Configuration

variable {Cand C F : Type*} [Fintype Cand] [DecidableEq Cand] [Fintype C] [DecidableEq C]
  [DecidableEq F] (G : SimpleGraph Cand) [DecidableRel G.Adj]

/-- The maximal matchings of a configuration. -/
def maximalMatchings : Finset (Finset Cand) := Finset.univ.filter (IsMaximalMatching G)

/-- The maximal matchings of a block of candidates. -/
def maximalMatchingsWithin (B : Finset Cand) : Finset (Finset Cand) :=
  Finset.univ.filter (IsMaximalWithin G B)

/-- **The weight of a matching**: the product of the clause values of its candidates. -/
def matchingWeight (ψ : Cand → Amplitude) (M : Finset Cand) : Amplitude := ∏ σ ∈ M, ψ σ

/-- **The completion readout of a configuration**: the fibre readout of its maximal matchings,
the squared norm of its column. -/
def completionReadout (ψ : Cand → Amplitude) (out : Finset Cand → F) : ℚ :=
  endReadout out (matchingWeight ψ) (maximalMatchings G)

/-- **Proposition 39.2, for a configuration.** If the outcome of every maximal matching is an
injective function `g` of the outcomes of its restrictions to the components, the squared norm
of the column is the product of the components' fibre readouts. -/
theorem completionReadout_eq_prod {E : C → Type*} [∀ j, DecidableEq (E j)] {comp : Cand → C}
    (respects : Respects G comp) (ψ : Cand → Amplitude) (outC : ∀ j, Finset Cand → E j)
    (out : Finset Cand → F) (g : (∀ j, E j) → F) (g_inj : Function.Injective g)
    (factor : ∀ M, IsMaximalMatching G M →
      out M = g fun j => outC j (M.filter fun σ => comp σ = j)) :
    completionReadout G ψ out =
      ∏ j, endReadout (outC j) (matchingWeight ψ) (maximalMatchingsWithin G (block comp j)) := by
  rw [← endReadout_pi (fun j => maximalMatchingsWithin G (block comp j)) outC
    (fun _ => matchingWeight ψ)]
  unfold completionReadout
  refine (endReadout_congr_bij (fun m : C → Finset Cand => fun j => outC j (m j))
    (fun m => ∏ j, matchingWeight ψ (m j))
    (Fintype.piFinset fun j => maximalMatchingsWithin G (block comp j)) out (matchingWeight ψ)
    (maximalMatchings G) g g_inj (fun N _ => Finset.univ.biUnion N) ?_ ?_ ?_ ?_ ?_)
  · intro N hN
    have hN' := Fintype.mem_piFinset.mp hN
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and] at hN'
    simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isMaximalMatching_iff_blocks respects]
    intro j
    rw [filter_biUnion N (fun i => (hN' i).1.1)]
    exact hN' j
  · intro N hN N' hN' h
    have hN1 := Fintype.mem_piFinset.mp hN
    have hN2 := Fintype.mem_piFinset.mp hN'
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and] at hN1 hN2
    funext j
    rw [← filter_biUnion N (fun i => (hN1 i).1.1) j, ← filter_biUnion N' (fun i => (hN2 i).1.1) j,
      h]
  · intro M hM
    simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    refine ⟨fun j => M.filter fun σ => comp σ = j, ?_, biUnion_filter comp M⟩
    refine Fintype.mem_piFinset.mpr fun j => ?_
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isMaximalMatching_iff_blocks respects M).mp hM j
  · intro N hN
    have hN' := Fintype.mem_piFinset.mp hN
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and] at hN'
    have mem : Finset.univ.biUnion N ∈ maximalMatchings G := by
      simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [isMaximalMatching_iff_blocks respects]
      intro j
      rw [filter_biUnion N (fun i => (hN' i).1.1)]
      exact hN' j
    simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at mem
    rw [factor _ mem]
    congr 1
    funext j
    rw [filter_biUnion N (fun i => (hN' i).1.1)]
  · intro N hN
    have hN' := Fintype.mem_piFinset.mp hN
    simp only [maximalMatchingsWithin, Finset.mem_filter, Finset.mem_univ, true_and] at hN'
    unfold matchingWeight
    refine Finset.prod_biUnion fun i _ j _ hij => ?_
    refine Finset.disjoint_left.mpr fun σ hσi hσj => hij ?_
    rw [← (mem_block comp i σ).mp ((hN' i).1.1 hσi), (mem_block comp j σ).mp ((hN' j).1.1 hσj)]

/-- **Unit readouts in every component give a unit column.** -/
theorem completionReadout_eq_one {E : C → Type*} [∀ j, DecidableEq (E j)] {comp : Cand → C}
    (respects : Respects G comp) (ψ : Cand → Amplitude) (outC : ∀ j, Finset Cand → E j)
    (out : Finset Cand → F) (g : (∀ j, E j) → F) (g_inj : Function.Injective g)
    (factor : ∀ M, IsMaximalMatching G M →
      out M = g fun j => outC j (M.filter fun σ => comp σ = j))
    (unit : ∀ j, endReadout (outC j) (matchingWeight ψ)
      (maximalMatchingsWithin G (block comp j)) = 1) :
    completionReadout G ψ out = 1 := by
  rw [completionReadout_eq_prod G respects ψ outC out g g_inj factor]
  exact Finset.prod_eq_one fun j _ => unit j

end Configuration

/-- **The per-component condition is necessary when it must hold on every sub-configuration.**
A family of readouts has product one over every set of components exactly when every readout
is one. -/
theorem prod_subsets_eq_one_iff {J : Type*} [DecidableEq J] (r : J → ℚ) (S : Finset J) :
    (∀ T ⊆ S, ∏ j ∈ T, r j = 1) ↔ ∀ j ∈ S, r j = 1 := by
  constructor
  · intro h j hj
    simpa using h {j} (Finset.singleton_subset_iff.mpr hj)
  · intro h T hT
    exact Finset.prod_eq_one fun j hj => h j (hT hj)

/-! ## Controls -/

section Controls

/-- The real amplitude `q` in `ℚ[i]`, as a pair of coordinates. -/
def realAmp (q : ℚ) : Amplitude := ⟨q, 0⟩

/-- `realAmp` is the canonical embedding of the rationals. -/
theorem realAmp_eq_algebraMap (q : ℚ) : realAmp q = algebraMap ℚ Amplitude q := by
  ext <;> simp [realAmp]

theorem born_realAmp (q : ℚ) : born (realAmp q) = q * q := by
  simp [Mettapedia.Algebra.RationalComplexAmplitude.born_formula, realAmp]

theorem realAmp_add (p q : ℚ) : realAmp p + realAmp q = realAmp (p + q) := by
  ext <;> simp [realAmp]

theorem realAmp_mul (p q : ℚ) : realAmp p * realAmp q = realAmp (p * q) := by
  ext <;> simp [realAmp]

theorem realAmp_one : realAmp 1 = 1 := by
  ext <;> simp [realAmp, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Clause values of two independent races: `1, 1` in the first and `1/2, 1/2` in the second. -/
def scaledRaces : Fin 4 → Amplitude
  | 0 => 1
  | 1 => 1
  | 2 => realAmp (1 / 2)
  | 3 => realAmp (1 / 2)

/-- The outcome of a matching of two independent races: the candidates it fires. -/
def racesOut (M : Finset (Fin 4)) : Finset (Fin 4) := M

theorem maximalMatchings_twoRaces :
    maximalMatchings (conflict twoRacesUses) = {{0, 2}, {0, 3}, {1, 2}, {1, 3}} := by
  ext M
  simp only [maximalMatchings, Finset.mem_filter, Finset.mem_univ, true_and, twoRaces_maximal]

/-- **The per-component condition is not necessary at a configuration.** Two independent races
whose readouts are `2` and `1/2` have a unit column. -/
theorem completion_not_necessary :
    completionReadout (conflict twoRacesUses) scaledRaces racesOut = 1 ∧
      endReadout racesOut (matchingWeight scaledRaces)
          (maximalMatchingsWithin (conflict twoRacesUses) (block twoRacesComp 0)) = 2 ∧
      endReadout racesOut (matchingWeight scaledRaces)
          (maximalMatchingsWithin (conflict twoRacesUses) (block twoRacesComp 1)) = 1 / 2 := by
  have h0 : maximalMatchingsWithin (conflict twoRacesUses) (block twoRacesComp 0) =
      {{0}, {1}} := by
    ext M
    simp only [maximalMatchingsWithin, isMaximalWithin_iff, conflict_adj, block, twoRacesComp]
    revert M
    decide
  have h1 : maximalMatchingsWithin (conflict twoRacesUses) (block twoRacesComp 1) =
      {{2}, {3}} := by
    ext M
    simp only [maximalMatchingsWithin, isMaximalWithin_iff, conflict_adj, block, twoRacesComp]
    revert M
    decide
  have inj : ∀ (B : Finset (Finset (Fin 4))) , Set.InjOn racesOut B := fun _ _ _ _ _ h => h
  refine ⟨?_, ?_, ?_⟩
  · rw [completionReadout, endReadout_of_injOn _ (inj _), maximalMatchings_twoRaces]
    rw [classicalWeight, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [matchingWeight, Finset.prod_insert (show (0 : Fin 4) ∉ ({2} : Finset (Fin 4)) by
      decide), Finset.prod_insert (show (0 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide),
      Finset.prod_insert (show (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) by decide),
      Finset.prod_insert (show (1 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide),
      Finset.prod_singleton, scaledRaces, one_mul, born_realAmp]
    norm_num
  · rw [endReadout_of_injOn _ (inj _), h0, classicalWeight, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [matchingWeight, Finset.prod_singleton, scaledRaces, map_one]
    norm_num
  · rw [endReadout_of_injOn _ (inj _), h1, classicalWeight, Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [matchingWeight, Finset.prod_singleton, scaledRaces, born_realAmp]
    norm_num

/-- The outcome of two components that emit onto one channel: the bag of the two tokens. -/
def mergedOut (m : Fin 2 → Bool) : Multiset Bool := {m 0, m 1}

/-- The values `3/5` on `false` and `4/5` on `true`, in each component. -/
def mergedAmp (b : Bool) : Amplitude := if b then realAmp (4 / 5) else realAmp (3 / 5)

/-- **Without disjoint factors the readouts do not multiply.** Each component has unit readout,
the joint outcomes `(false, true)` and `(true, false)` are one bag, and the squared norm is
`913/625`. -/
theorem merged_outcomes_control :
    endReadout (fun b : Bool => b) mergedAmp Finset.univ = 1 ∧
      endReadout mergedOut (fun m => ∏ j, mergedAmp (m j))
        (Fintype.piFinset fun _ : Fin 2 => (Finset.univ : Finset Bool)) = 913 / 625 := by
  refine ⟨?_, ?_⟩
  · rw [endReadout_of_injOn _ fun _ _ _ _ h => h]
    simp [classicalWeight, mergedAmp, born_realAmp]
    norm_num
  · simp only [Fintype.piFinset_univ]
    unfold endReadout fiber
    have image : (Finset.univ : Finset (Fin 2 → Bool)).image mergedOut =
        {{false, false}, {false, true}, {true, true}} := by decide
    rw [image]
    have f1 : (Finset.univ.filter fun m : Fin 2 → Bool => mergedOut m = {false, false}) =
        {![false, false]} := by decide
    have f2 : (Finset.univ.filter fun m : Fin 2 → Bool => mergedOut m = {false, true}) =
        {![false, true], ![true, false]} := by decide
    have f3 : (Finset.univ.filter fun m : Fin 2 → Bool => mergedOut m = {true, true}) =
        {![true, true]} := by decide
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, f1, f2,
      f3]
    simp [Fin.prod_univ_two, mergedAmp, Mettapedia.Algebra.RationalComplexAmplitude.born_formula,
      realAmp]
    norm_num

end Controls

/-! ## Scattering and the minimal interferometer -/

section Scattering

variable {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [DecidableEq E]

/-- **Scattering** (after Meredith's Theorem of the working note on the complex instance). The
candidates of a component of `m` patterns and `m` data are the bijections; with a symmetric
continuation all of them reach one outcome, and when the clause value of a bijection is the
product of per-pair values `A` the outcome carries the permanent of `A`. -/
theorem scattering_permanent [Nonempty n] (A : Matrix n n Amplitude) (o : E) :
    endReadout (fun _ : Equiv.Perm n => o) (fun π => ∏ i, A (π i) i) Finset.univ =
      born A.permanent := by
  rw [endReadout_of_one_end _ Finset.univ_nonempty fun _ _ => rfl, Matrix.permanent]

/-- **The minimal interferometer, symmetric.** Two matchings of values `a` and `b` reaching one
outcome read `|a + b|²`. -/
theorem interferometer_symmetric (a b : Amplitude) (o : E) :
    endReadout (fun _ : Bool => o) (fun x => if x then a else b) Finset.univ =
      born a + born b + interference a b := by
  rw [endReadout_of_one_end _ Finset.univ_nonempty fun _ _ => rfl, Fintype.sum_bool, ite_eq_left rfl,
    ite_eq_right (by decide), born_add]

/-- **The minimal interferometer, distinguishing.** Two matchings reaching distinct outcomes
read `|a|² + |b|²`. -/
theorem interferometer_distinguishing (a b : Amplitude) :
    endReadout (fun x : Bool => x) (fun x => if x then a else b) Finset.univ = born a + born b := by
  rw [endReadout_of_injOn _ fun _ _ _ _ h => h, classicalWeight, Fintype.sum_bool, ite_eq_left rfl,
    ite_eq_right (by decide)]

/-- **Destructive interference at the interferometer**: opposite values on a symmetric
continuation read `0`, while distinguishing continuations read `2 |a|²`. -/
theorem interferometer_destructive (a : Amplitude) (o : E) :
    endReadout (fun _ : Bool => o) (fun x => if x then a else -a) Finset.univ = 0 ∧
      endReadout (fun x : Bool => x) (fun x => if x then a else -a) Finset.univ =
        2 * born a := by
  refine ⟨?_, ?_⟩
  · rw [endReadout_of_one_end _ Finset.univ_nonempty fun _ _ => rfl, Fintype.sum_bool, ite_eq_left rfl,
      ite_eq_right (by decide), add_neg_cancel, born_zero]
  · rw [interferometer_distinguishing, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRuns.AmplitudeRuns.born_neg]
    ring

/-- **Indistinguishable candidates do not raise the rate** (Remark 30.5). Candidates of one
component with one value and one outcome read `m² |a|²`. -/
theorem identical_candidates_readout {β : Type*} (B : Finset β) (hB : B.Nonempty) (a : Amplitude)
    (o : E) : endReadout (fun _ : β => o) (fun _ => a) B = (B.card : ℚ) ^ 2 * born a := by
  rw [endReadout_of_one_end _ hB fun _ _ => rfl, Finset.sum_const, nsmul_eq_mul, map_mul]
  congr 1
  rw [Mettapedia.Algebra.RationalComplexAmplitude.born_formula]
  simp
  ring

end Scattering

end Mettapedia.GSLT.Amplitude

end
