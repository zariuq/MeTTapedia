module

public import Mettapedia.InformationTheory.FiniteProbability
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Finite, countable and atomless probability

The finite simplex has a measure interpretation through the discrete PMF
bridge. Countable atomic measures, atomless Borel measures and finitely
additive charges give separate witnesses for support and regularity.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.MeasurableModels

open MeasureTheory Finset Filter Mettapedia.InformationTheory
open scoped BigOperators ENNReal

section DiscreteBridge

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def toPMF (p : Prob X) : PMF X :=
  ⟨fun x => ENNReal.ofReal (p.1 x), by
    have total : (∑ x, ENNReal.ofReal (p.1 x)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.2.1 x), p.2.2, ENNReal.ofReal_one]
    exact total ▸ hasSum_fintype _⟩

@[simp] theorem toPMF_apply (p : Prob X) (x : X) :
    toPMF p x = ENNReal.ofReal (p.1 x) := rfl

theorem toPMF_bind (prior : Prob X) (kernel : X → Prob Y) :
    toPMF (Prob.bind prior kernel) = (toPMF prior).bind (fun x => toPMF (kernel x)) := by
  ext y
  simp only [toPMF_apply, Prob.bind_apply, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (prior.2.1 x) ((kernel x).2.1 y))]
  exact Finset.sum_congr rfl fun x _ => ENNReal.ofReal_mul (prior.2.1 x)

/-- The discrete finite rows are stochastic kernels on the measurable spaces. -/
noncomputable def ofFiniteRows [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (rows : X → Prob Y) : ProbabilityTheory.Kernel X Y :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun x => (toPMF (rows x)).toMeasure

instance [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (rows : X → Prob Y) : ProbabilityTheory.IsMarkovKernel (ofFiniteRows rows) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure ((toPMF (rows _)).toMeasure))⟩

theorem measure_prediction [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (p : Prob X) (rows : X → Prob Y) {event : Set Y} (measurable : MeasurableSet event) :
    (toPMF (Prob.bind p rows)).toMeasure event =
      ∑ x, toPMF p x * ofFiniteRows rows x event := by
  rw [toPMF_bind, PMF.toMeasure_bind_apply _ _ event measurable, tsum_fintype]
  rfl

end DiscreteBridge

noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem geometric_not_finitely_supported :
    ¬ ∃ s : Set ℕ, s.Finite ∧ ProbabilityTheory.geometricMeasure half sᶜ = 0 := by
  rintro ⟨s, finite, zero⟩
  obtain ⟨n, outside⟩ := finite.exists_notMem
  have contained : ({n} : Set ℕ) ⊆ sᶜ := Set.singleton_subset_iff.mpr outside
  have le := measure_mono (μ := ProbabilityTheory.geometricMeasure half) contained
  rw [zero, ProbabilityTheory.geometricMeasure_singleton (show half ≠ 0 by
    intro equal
    have := congrArg Subtype.val equal
    norm_num [half] at this)] at le
  have mass : 0 < ((1 - (half : ℝ)) ^ n * (half : ℝ)) := by
    change 0 < ((1 - 1 / 2 : ℝ) ^ n * (1 / 2))
    positivity
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr mass)) le

noncomputable def uniformInterval : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure uniformInterval := by
  refine ⟨?_⟩
  norm_num [uniformInterval, Measure.restrict_apply_univ, Real.volume_Icc]

instance : NullSingletonClass uniformInterval :=
  inferInstanceAs (NullSingletonClass ((volume : Measure ℝ).restrict (Set.Icc 0 1)))

theorem uniformInterval_atomless (s : Set ℝ) (countable : s.Countable) :
    uniformInterval s = 0 :=
  countable.measure_zero _

theorem uniformInterval_innerRegular : uniformInterval.InnerRegular := by
  unfold uniformInterval
  infer_instance

/-- Normalized finitely additive real-valued charges. -/
structure Charge (X : Type*) where
  mass : Set X → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  empty : mass ∅ = 0
  total : mass Set.univ = 1
  add_disjoint : ∀ {a b}, Disjoint a b → mass (a ∪ b) = mass a + mass b

namespace Charge

variable {X I : Type*}

theorem sum_disjoint (q : Charge X) (events : I → Set X)
    (disjoint : Pairwise fun a b => Disjoint (events a) (events b)) (indices : Finset I) :
    q.mass (⋃ i ∈ indices, events i) = ∑ i ∈ indices, q.mass (events i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [q.empty]
  | insert i rest fresh ih =>
    have union : (⋃ j ∈ insert i rest, events j) = events i ∪ (⋃ j ∈ rest, events j) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      aesop
    have separate : Disjoint (events i) (⋃ j ∈ rest, events j) := by
      refine Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun hj => ?_
      exact disjoint (fun eq => fresh (eq ▸ hj))
    rw [union, q.add_disjoint separate, ih, Finset.sum_insert fresh]

/-- A disjoint family on a finite outcome space has only finitely many
nonempty members. Countable additivity is then finite additivity. -/
theorem countablyAdditive_of_finite [Finite X] (q : Charge X) (events : ℕ → Set X)
    (disjoint : Pairwise fun a b => Disjoint (events a) (events b)) :
    HasSum (fun i => q.mass (events i)) (q.mass (⋃ i, events i)) := by
  classical
  let support : Set ℕ := {i | (events i).Nonempty}
  let selected : support → X := fun i => i.2.choose
  have injective : Function.Injective selected := by
    intro i j same
    apply Subtype.ext
    by_contra different
    have member : selected j ∈ events j := j.2.choose_spec
    rw [← same] at member
    exact Set.disjoint_left.mp (disjoint different) i.2.choose_spec member
  let _ : Finite support := Finite.of_injective selected injective
  have finite := Set.toFinite support
  let indices := finite.toFinset
  have outside (i : ℕ) (not_in : i ∉ indices) : events i = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    exact fun exists_value => not_in (finite.mem_toFinset.mpr exists_value)
  have union : (⋃ i, events i) = ⋃ i ∈ indices, events i := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      exact ⟨i, finite.mem_toFinset.mpr ⟨x, hx⟩, hx⟩
    · rintro ⟨i, _, hx⟩
      exact ⟨i, hx⟩
  rw [union, q.sum_disjoint events disjoint]
  exact hasSum_sum_of_ne_finset_zero fun i not_in => by rw [outside i not_in, q.empty]

end Charge

open scoped Classical in
noncomputable def ultrafilterCharge {X : Type*} (u : Ultrafilter X) : Charge X where
  mass s := if s ∈ u then 1 else 0
  nonneg s := by split_ifs <;> norm_num
  empty := by simp
  total := ite_eq_left (Filter.univ_mem : (Set.univ : Set X) ∈ (u : Filter X))
  add_disjoint {a b} disjoint := by
    by_cases ha : a ∈ u <;> by_cases hb : b ∈ u
    · have overlap : a ∩ b ∈ u := Filter.inter_mem ha hb
      rw [Set.disjoint_iff_inter_eq_empty.mp disjoint] at overlap
      exact (Filter.empty_notMem (u : Filter X) overlap).elim
    · simp [Ultrafilter.union_mem_iff, ha, hb]
    · simp [Ultrafilter.union_mem_iff, ha, hb]
    · simp [Ultrafilter.union_mem_iff, ha, hb]

theorem cofiniteCharge_not_countablyAdditive :
    ¬ HasSum (fun n : ℕ => (ultrafilterCharge (Filter.hyperfilter ℕ)).mass {n})
      ((ultrafilterCharge (Filter.hyperfilter ℕ)).mass (⋃ n : ℕ, {n})) := by
  let q := ultrafilterCharge (Filter.hyperfilter ℕ)
  have zero (n : ℕ) : q.mass {n} = 0 := by
    classical
    exact ite_eq_right (Set.finite_singleton n).notMem_hyperfilter
  have union : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by
    ext n
    simp
  change ¬ HasSum (fun n : ℕ => q.mass {n}) (q.mass (⋃ n : ℕ, {n}))
  rw [union, q.total]
  intro sum_one
  simp only [zero] at sum_one
  exact one_ne_zero (sum_one.unique (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0))

end Mettapedia.ProbabilityTheory.Hypercube.MeasurableModels
