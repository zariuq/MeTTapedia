module

public import Mettapedia.ProbabilityTheory.TermLogic.Contexts
public import Mettapedia.Algebra.AsymptoticSpectrum.LatentContexts

/-!
# Latent partitions are latent contexts

`Contexts.lean` reads a reasoner's implicit context as a latent partition `K` of the space. `LatentContexts` counts
the contexts a joint table needs. They are one notion, for any finite set of variables:

* if the variables are independent within each cell of a partition into `r` cells, their joint table is explained by
  `r` latent contexts (`hasLatentContexts_of_partition`), so every lower bound on latent contexts bounds the size of
  every latent partition of every world (`card_le_of_latentPartition`);
* conversely, every explanation by `r` latent contexts with nonnegative weights is a latent partition of some world
  (`latentPartition_of_hasLatentContexts`);
* **the support of the posterior over the cells is the possibilistic posterior**
  (`condProb_ne_zero_iff_of_indepWithin`): if the observed variables are independent within a cell, an observation
  keeps the cell possible exactly when each observed value is possible in it. The variable-by-variable filter is
  always sound (`measureReal_inter_ne_zero_of_iInter`), and without independence it is not exact
  (`dependentCell_condProb_eq_zero`): a cell that is not a context can make each value possible and their
  combination impossible.

The **cycle world** makes the bound concrete. Labels `t j`, one for each edge of a cycle of variables, are drawn
independently; variable `j` sees the labels `j` and `j + 1`. A partition into points makes the variables independent
within each cell, and on two or more variables no partition with fewer cells does (`cycleWorld_card_le`,
`cycleWorld_pointPartition`): the world needs exactly `Π_j |L j|` contexts, however the reasoner carves it. On three
variables it is the triangle of pairwise shared labels.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.TermLogic

open MeasureTheory Set Function Mettapedia.Algebra.AsymptoticSpectrum

section Partition

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {J : Type*} [Fintype J] {V : J → Type*}

/-- The events `A j`, one per variable, are independent within the context `K`:
`P(⋂_j A j | K) = Π_j P(A j | K)`, in product form, so that it also holds, vacuously, in a context of probability
zero. -/
def IndepWithin (A : J → Set Ω) (K : Set Ω) : Prop :=
  μ.real ((⋂ j, A j) ∩ K) * μ.real K ^ (Fintype.card J - 1) = ∏ j, μ.real (A j ∩ K)

/-- The joint table of variables, each given by the events of its values. -/
noncomputable def jointTable (E : ∀ j, V j → Set Ω) : Table NNReal V :=
  fun v => (μ.real (⋂ j, E j (v j))).toNNReal

omit [Fintype J] in
private theorem coe_toNNReal_measureReal (s : Set Ω) : ((μ.real s).toNNReal : ℝ) = μ.real s :=
  Real.coe_toNNReal _ measureReal_nonneg

variable [IsFiniteMeasure μ]

omit [Fintype J] in
/-- Total probability over a finite measurable partition. -/
theorem measureReal_eq_sum_partition {r : ℕ} {K : Fin r → Set Ω} (hd : Pairwise (Disjoint on K))
    (hm : ∀ k, MeasurableSet (K k)) (hcover : ⋃ k, K k = univ) {S : Set Ω} (hS : MeasurableSet S) :
    μ.real S = ∑ k, μ.real (S ∩ K k) := by
  have hS' : S = ⋃ k, S ∩ K k := by rw [← inter_iUnion, hcover, inter_univ]
  conv_lhs => rw [hS']
  exact measureReal_iUnion_fintype
    (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right) (fun k => hS.inter (hm k))

variable {μ}

/-- **A latent partition is a latent-context explanation.** If the variables are independent within each of the `r`
cells, their joint table is a sum over the cells of products of one factor per variable. -/
theorem hasLatentContexts_of_partition [Nonempty J] {r : ℕ} {E : ∀ j, V j → Set Ω}
    (hE : ∀ j x, MeasurableSet (E j x)) {K : Fin r → Set Ω} (hd : Pairwise (Disjoint on K))
    (hm : ∀ k, MeasurableSet (K k)) (hcover : ⋃ k, K k = univ)
    (hindep : ∀ k (v : (j : J) → V j), IndepWithin μ (fun j => E j (v j)) (K k)) :
    HasLatentContexts (jointTable μ E) r := by
  classical
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  let d : Fin r → J → ℝ := fun k j => if j = j₀ then μ.real (K k) ^ (Fintype.card J - 1) else 1
  have hd0 : ∀ k j, 0 ≤ d k j := fun k j => by
    simp only [d]; split_ifs <;> positivity
  refine ⟨fun k j x => (μ.real (E j x ∩ K k) / d k j).toNNReal, fun v => ?_⟩
  apply NNReal.coe_injective
  simp only [jointTable, NNReal.coe_sum, NNReal.coe_prod, coe_toNNReal_measureReal]
  rw [measureReal_eq_sum_partition μ hd hm hcover (MeasurableSet.iInter fun j => hE j (v j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoe : ∀ j, ((μ.real (E j (v j) ∩ K k) / d k j).toNNReal : ℝ) = μ.real (E j (v j) ∩ K k) / d k j :=
    fun j => Real.coe_toNNReal _ (div_nonneg measureReal_nonneg (hd0 k j))
  simp only [hcoe]
  rw [Finset.prod_div_distrib]
  have hdprod : ∏ j, d k j = μ.real (K k) ^ (Fintype.card J - 1) := by
    simp [d, Finset.prod_ite_eq']
  rw [hdprod]
  have h := hindep k v
  unfold IndepWithin at h
  by_cases hK : μ.real (K k) = 0
  · rw [measureReal_mono_null inter_subset_right hK,
      Finset.prod_eq_zero (Finset.mem_univ j₀) (measureReal_mono_null inter_subset_right hK), zero_div]
  · rw [eq_div_iff (pow_ne_zero _ hK)]
    exact h

/-- **Fooling sets bound every latent partition.** A partition of the world that makes the variables independent
within each cell has at least as many cells as any fooling set of their joint table. -/
theorem card_le_of_latentPartition [Nonempty J] {r : ℕ} {E : ∀ j, V j → Set Ω}
    (hE : ∀ j x, MeasurableSet (E j x)) {K : Fin r → Set Ω} (hd : Pairwise (Disjoint on K))
    (hm : ∀ k, MeasurableSet (K k)) (hcover : ⋃ k, K k = univ)
    (hindep : ∀ k (v : (j : J) → V j), IndepWithin μ (fun j => E j (v j)) (K k))
    {F : Finset ((j : J) → V j)} (hF : IsFoolingSet (jointTable μ E) F) : F.card ≤ r :=
  card_le_of_isFoolingSet hF (hasLatentContexts_of_partition hE hd hm hcover hindep)

/-- **A cycle of pairwise shared labels needs a context per assignment.** On two or more variables, if the joint table
is positive exactly on consistent values, every latent partition has at least `Π_j |L j|` cells. -/
theorem card_le_of_latentPartition_cycle {n : ℕ} [NeZero n] (hn : 1 < n) {L : Fin n → Type*}
    [∀ j, Fintype (L j)] {r : ℕ} {E : ∀ j : Fin n, L j × L (j + 1) → Set Ω}
    (hE : ∀ j x, MeasurableSet (E j x)) {K : Fin r → Set Ω} (hd : Pairwise (Disjoint on K))
    (hm : ∀ k, MeasurableSet (K k)) (hcover : ⋃ k, K k = univ)
    (hindep : ∀ k (v : (j : Fin n) → L j × L (j + 1)), IndepWithin μ (fun j => E j (v j)) (K k))
    (hsupp : ∀ v : (j : Fin n) → L j × L (j + 1),
      μ.real (⋂ j, E j (v j)) ≠ 0 ↔ ∀ j, (v j).2 = (v (j + 1)).1) :
    ∏ j, Fintype.card (L j) ≤ r := by
  refine card_le_of_cycle_support hn (fun v => ?_) (hasLatentContexts_of_partition hE hd hm hcover hindep)
  rw [← hsupp v, jointTable, ne_eq, Real.toNNReal_eq_zero, not_le, ne_eq]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne measureReal_nonneg (Ne.symm h)⟩

omit [IsFiniteMeasure μ] in
/-- Variables are independent within any single point: each side is the point's mass to the power of the number of
variables, or zero. -/
theorem indepWithin_singleton [Nonempty J] [MeasurableSingletonClass Ω] (A : J → Set Ω) (ω : Ω) :
    IndepWithin μ A {ω} := by
  classical
  unfold IndepWithin
  have key : ∀ S : Set Ω, μ.real (S ∩ {ω}) = if ω ∈ S then μ.real {ω} else 0 := by
    intro S
    split_ifs with h
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h)]
    · rw [inter_singleton_eq_empty.mpr h, measureReal_empty]
  simp only [key, Finset.prod_ite_zero, Finset.mem_univ, true_imp_iff, Finset.prod_const, Finset.card_univ,
    mem_iInter]
  split_ifs
  · rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
  · rw [zero_mul]

omit [Fintype J] in
/-- **The variable-by-variable filter is sound.** If observing all the events keeps the cell `K` possible, each
event is possible in `K`. -/
theorem measureReal_inter_ne_zero_of_iInter {A : J → Set Ω} {K : Set Ω} (h : μ.real ((⋂ j, A j) ∩ K) ≠ 0)
    (j : J) : μ.real (A j ∩ K) ≠ 0 :=
  fun h0 => h (measureReal_mono_null (inter_subset_inter_left K (iInter_subset A j)) h0)

/-- **Within a context the filter is exact.** If the events are independent within the cell `K`, observing all of
them keeps `K` possible exactly when each is possible in `K`. -/
theorem measureReal_iInter_inter_ne_zero_iff {A : J → Set Ω} {K : Set Ω} (hindep : IndepWithin μ A K) :
    μ.real ((⋂ j, A j) ∩ K) ≠ 0 ↔ ∀ j, μ.real (A j ∩ K) ≠ 0 := by
  refine ⟨measureReal_inter_ne_zero_of_iInter, fun h h0 => ?_⟩
  unfold IndepWithin at hindep
  rw [h0, zero_mul] at hindep
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => h j) hindep.symm

/-- **The support of the posterior over the cells is the possibilistic posterior.** If the observed events are
independent within the cell `K`, the posterior probability of `K` given all of them (`condProb_context_eq_bayes`) is
nonzero exactly when each is possible in `K`. -/
theorem condProb_ne_zero_iff_of_indepWithin {A : J → Set Ω} {K : Set Ω} (hindep : IndepWithin μ A K) :
    condProb μ K (⋂ j, A j) ≠ 0 ↔ ∀ j, μ.real (A j ∩ K) ≠ 0 := by
  rw [← measureReal_iInter_inter_ne_zero_iff hindep, condProb, inter_comm K]
  refine ⟨fun h h0 => h (by rw [h0, zero_div]), fun h => div_ne_zero h fun h0 => h ?_⟩
  exact measureReal_mono_null inter_subset_left h0

end Partition

/-! ## A cell that is not a context -/

section DependentCell

/-- Two observations on a world of three points: `X = 0` holds at the points `0` and `2`, `Y = 0` at `1` and `2`. -/
def dependentObservations : Fin 2 → Set (Fin 3) := ![{0, 2}, {1, 2}]

/-- **Without independence within the cell, the filter is not exact.** On the cell `{0, 1}`, where `X` and `Y` never
vanish together, each observation is possible, yet observing both rules the cell out. -/
theorem dependentCell_condProb_eq_zero :
    (∀ j, (Measure.count : Measure (Fin 3)).real (dependentObservations j ∩ {0, 1}) ≠ 0) ∧
      condProb (Measure.count : Measure (Fin 3)) {0, 1} (⋂ j, dependentObservations j) = 0 := by
  have hX : dependentObservations 0 ∩ {0, 1} = {0} := by
    ext x
    fin_cases x <;> simp [dependentObservations]
  have hY : dependentObservations 1 ∩ {0, 1} = {1} := by
    ext x
    fin_cases x <;> simp [dependentObservations]
  have hXY : ({0, 1} : Set (Fin 3)) ∩ ⋂ j, dependentObservations j = ∅ := by
    ext x
    fin_cases x <;> simp [dependentObservations, Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
  · simp [hX, Measure.real]
  · simp [hY, Measure.real]
  · rw [condProb, hXY, measureReal_empty, zero_div]

end DependentCell

/-! ## The cycle world -/

section CycleWorld

variable {n : ℕ} [NeZero n] (a : Fin n → ℕ)

/-- Labels drawn independently and uniformly, one for each edge of a cycle of variables; each world counted once. -/
noncomputable def cycleWorld : Measure ((j : Fin n) → Fin (a j)) := Measure.count

instance : IsFiniteMeasure (cycleWorld a) := by unfold cycleWorld; infer_instance

/-- Variable `j` sees the labels `j` and `j + 1`. -/
def cycleEvent (j : Fin n) (x : Fin (a j) × Fin (a (j + 1))) : Set ((j : Fin n) → Fin (a j)) :=
  {t | t j = x.1 ∧ t (j + 1) = x.2}

variable {a}

theorem cycleWorld_joint_ne_zero_iff (v : (j : Fin n) → Fin (a j) × Fin (a (j + 1))) :
    (cycleWorld a).real (⋂ j, cycleEvent a j (v j)) ≠ 0 ↔ ∀ j, (v j).2 = (v (j + 1)).1 := by
  constructor
  · intro h j
    by_contra hj
    apply h
    have hempty : (⋂ j, cycleEvent a j (v j)) = ∅ := by
      ext t
      simp only [mem_iInter, cycleEvent, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      by_contra hall
      push Not at hall
      exact hj ((hall j).2.symm.trans (hall (j + 1)).1)
    rw [hempty, measureReal_empty]
  · intro hcons
    have hpoint : (⋂ j, cycleEvent a j (v j)) = {fun j => (v j).1} := by
      ext t
      simp only [mem_iInter, cycleEvent, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · intro h
        funext j
        exact (h j).1
      · rintro rfl j
        exact ⟨rfl, (hcons j).symm⟩
    simp [hpoint, cycleWorld, measureReal_def]

/-- **On two or more variables, the cycle world needs `Π_j |L j|` contexts.** Every partition that makes the
variables independent within each cell has at least `Π_j a j` cells. -/
theorem cycleWorld_card_le (hn : 1 < n) {r : ℕ} {K : Fin r → Set ((j : Fin n) → Fin (a j))}
    (hd : Pairwise (Disjoint on K)) (hm : ∀ k, MeasurableSet (K k)) (hcover : ⋃ k, K k = univ)
    (hindep : ∀ k (v : (j : Fin n) → Fin (a j) × Fin (a (j + 1))),
      IndepWithin (cycleWorld a) (fun j => cycleEvent a j (v j)) (K k)) :
    ∏ j, a j ≤ r := by
  simpa using card_le_of_latentPartition_cycle (μ := cycleWorld a) (L := fun j => Fin (a j)) hn
    (fun _ _ => (Set.toFinite _).measurableSet) hd hm hcover hindep cycleWorld_joint_ne_zero_iff

/-- **And `Π_j |L j|` contexts suffice**: the partition of the cycle world into its points makes the variables
independent within each cell. -/
theorem cycleWorld_pointPartition :
    ∃ K : Fin (∏ j, a j) → Set ((j : Fin n) → Fin (a j)), Pairwise (Disjoint on K) ∧
      (∀ k, MeasurableSet (K k)) ∧ (⋃ k, K k = univ) ∧
      ∀ k (v : (j : Fin n) → Fin (a j) × Fin (a (j + 1))),
        IndepWithin (cycleWorld a) (fun j => cycleEvent a j (v j)) (K k) := by
  let e : ((j : Fin n) → Fin (a j)) ≃ Fin (∏ j, a j) := Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
  refine ⟨fun k => {e.symm k}, fun k k' hkk' => ?_, fun _ => (Set.toFinite _).measurableSet, ?_,
    fun k _ => indepWithin_singleton _ _⟩
  · exact disjoint_singleton.mpr (e.symm.injective.ne hkk')
  · ext ω
    simp only [mem_iUnion, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨e ω, by simp⟩

end CycleWorld

/-! ## Every explanation by latent contexts is a latent partition of some world -/

section Realization

variable {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {r : ℕ}

/-- The world of an explanation by latent contexts: a value of each variable, and the context. -/
abbrev LatentWorld (V : J → Type*) (r : ℕ) : Type _ := ((j : J) → V j) × Fin r

instance : MeasurableSpace (LatentWorld V r) := ⊤

instance : DiscreteMeasurableSpace (LatentWorld V r) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The measure that weighs each world by its context's factors. -/
noncomputable def latentMeasure (u : Fin r → ∀ j, V j → NNReal) : Measure (LatentWorld V r) :=
  ∑ ω : LatentWorld V r, ((∏ j, u ω.2 j (ω.1 j) : NNReal) : ENNReal) • Measure.dirac ω

/-- The mass of a box of worlds. -/
theorem latentMeasure_real_box (u : Fin r → ∀ j, V j → NNReal) (SV : ∀ j, Finset (V j)) (SK : Finset (Fin r)) :
    (latentMeasure u).real {ω : LatentWorld V r | (∀ j, ω.1 j ∈ SV j) ∧ ω.2 ∈ SK} =
      ∑ k ∈ SK, ∏ j, ∑ x ∈ SV j, (u k j x : ℝ) := by
  classical
  have hS : MeasurableSet {ω : LatentWorld V r | (∀ j, ω.1 j ∈ SV j) ∧ ω.2 ∈ SK} := MeasurableSet.of_discrete
  rw [measureReal_def]
  simp only [latentMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  rw [ENNReal.toReal_sum (fun ω _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (by
    unfold Set.indicator; split_ifs <;> simp))]
  have key : ∀ ω : LatentWorld V r,
      (((∏ j, u ω.2 j (ω.1 j) : NNReal) : ENNReal) *
        {ω : LatentWorld V r | (∀ j, ω.1 j ∈ SV j) ∧ ω.2 ∈ SK}.indicator 1 ω).toReal =
      if ω ∈ Fintype.piFinset SV ×ˢ SK then ∏ j, (u ω.2 j (ω.1 j) : ℝ) else 0 := by
    rintro ⟨v, k⟩
    by_cases h : (∀ j, v j ∈ SV j) ∧ k ∈ SK
    · have hm : (v, k) ∈ {ω : LatentWorld V r | (∀ j, ω.1 j ∈ SV j) ∧ ω.2 ∈ SK} := h
      rw [Set.indicator_of_mem hm]
      simp [Finset.mem_product, Fintype.mem_piFinset, h]
    · have hm : (v, k) ∉ {ω : LatentWorld V r | (∀ j, ω.1 j ∈ SV j) ∧ ω.2 ∈ SK} := h
      rw [Set.indicator_of_notMem hm]
      simp only [Finset.mem_product, Fintype.mem_piFinset]
      simp [h]
  rw [Finset.sum_congr rfl fun ω _ => key ω, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_product,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_univ_sum]

/-- Variable `j` takes the value `x`. -/
def latentEvent (j : J) (x : V j) : Set (LatentWorld V r) := {ω | ω.1 j = x}

/-- The context's cells. -/
def latentCell (k : Fin r) : Set (LatentWorld V r) := {ω | ω.2 = k}

omit [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] in
private theorem prod_ite_self_else (j : J) (a : ℝ) (b : J → ℝ) :
    (∏ i, if i = j then a else b i) = a * ∏ i ∈ Finset.univ.erase j, b i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)

/-- **Realization.** Every explanation by `r` latent contexts with nonnegative weights is a latent partition: in its
world the variables are independent within each of the `r` cells, and their joint table is `T`. -/
theorem latentPartition_of_hasLatentContexts [Nonempty J] {T : Table NNReal V} (h : HasLatentContexts T r) :
    ∃ μ : Measure (LatentWorld V r),
      ((⋃ k : Fin r, latentCell (V := V) k) = univ) ∧ Pairwise (Disjoint on latentCell (V := V) (r := r)) ∧
      (∀ k (v : (j : J) → V j), IndepWithin μ (fun j => latentEvent j (v j)) (latentCell k)) ∧
      jointTable μ latentEvent = T := by
  classical
  obtain ⟨u, hT⟩ := h
  have box : ∀ (SV : ∀ j, Finset (V j)) (SK : Finset (Fin r)) (S : Set (LatentWorld V r)),
      S = {ω : LatentWorld V r | (∀ j, ω.1 j ∈ SV j) ∧ ω.2 ∈ SK} →
      (latentMeasure u).real S = ∑ k ∈ SK, ∏ j, ∑ x ∈ SV j, (u k j x : ℝ) := by
    rintro SV SK S rfl
    exact latentMeasure_real_box u SV SK
  refine ⟨latentMeasure u, ?_, ?_, ?_, ?_⟩
  · ext ω; simp [latentCell]
  · intro k k' hkk'
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hkk' (h1.symm.trans h2)
  · intro k v
    unfold IndepWithin
    set S : J → ℝ := fun j => ∑ x, (u k j x : ℝ)
    rw [box (fun j => {v j}) {k} _ (by ext ω; simp [latentEvent, latentCell]),
      box (fun _ => Finset.univ) {k} _ (by ext ω; simp [latentCell])]
    have hj : ∀ j, (latentMeasure u).real (latentEvent j (v j) ∩ latentCell k) =
        (u k j (v j) : ℝ) * ∏ i ∈ Finset.univ.erase j, S i := by
      intro j
      let SV : ∀ i, Finset (V i) := Function.update (fun i => (Finset.univ : Finset (V i))) j {v j}
      have hset : latentEvent j (v j) ∩ latentCell k =
          {ω : LatentWorld V r | (∀ i, ω.1 i ∈ SV i) ∧ ω.2 ∈ ({k} : Finset (Fin r))} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun i => ?_, by simpa [latentCell] using h2⟩
          by_cases hi : i = j
          · subst hi
            simpa [SV, latentEvent] using h1
          · simp [SV, Function.update_of_ne hi]
        · rintro ⟨h1, h2⟩
          exact ⟨by simpa [SV, latentEvent] using h1 j, by simpa [latentCell] using h2⟩
      have hprod : (∏ i, ∑ x ∈ SV i, (u k i x : ℝ)) = ∏ i, (if i = j then (u k j (v j) : ℝ) else S i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = j
        · subst hi
          simp [SV]
        · simp [SV, hi, S]
      rw [box SV {k} _ hset, Finset.sum_singleton, hprod, prod_ite_self_else]
    simp only [hj, Finset.sum_singleton, Finset.prod_mul_distrib]
    congr 1
    -- every factor `S i` appears once for each other variable
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun i => Finset.univ.erase i) (by simp [and_comm, ne_comm])]
    simp [Finset.prod_const, Finset.card_erase_of_mem, Finset.prod_pow, S]
  · funext v
    apply NNReal.coe_injective
    simp only [jointTable]
    rw [Real.coe_toNNReal _ measureReal_nonneg, box (fun j => {v j}) Finset.univ _ (by ext ω; simp [latentEvent]),
      hT v]
    simp [NNReal.coe_sum, NNReal.coe_prod]

end Realization

end Mettapedia.ProbabilityTheory.TermLogic
