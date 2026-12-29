module

public import Mettapedia.Logic.WorldModel.DefiniteViews.NestedWeights
public import Mettapedia.Logic.WorldModel.DefiniteViews.RandomPrice
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Drawing a definite view from the weights

The agent of this module holds one definite view.  Question by question it reads an endless list of random
draws, prepared once and for all; a draw proposes an answer together with a height between zero and one.
The agent holds the first proposal that continues what it holds for the earlier questions and whose height is
below the weight of the proposed answer (`NestedWeights`), as a fraction of the largest possible weight.  When
views are excluded, weights go down, and the agent changes its mind only when the proposal that it holds does
not pass any more.  At one question this is known as correlated sampling (Kleinberg and Tardos 2002, Holenstein
2007), and as the shrinking dartboard (Geulen, Vöcking and Winkler 2010).

* `prob_held`: at every stage the first `k` answers have the probabilities `belief`.
* `prob_change_le`: from one stage to the next they change with probability at most the sum of the expected
  losses at the levels below `k`.
* `drawnAgent`: the agent with coins.  Its average price for one question is bounded by the exponents alone
  (`averagePrice_drawnAgent_le`).  Almost surely it never contradicts what it was told
  (`neverContradicts_drawnAgent`) and settles on a view that is coherent so far (`settles_drawnAgent`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uW uL uA

/-- The ways to answer the first `k` questions. -/
abbrev Ways (A : ℕ → Type uA) (k : ℕ) : Type uA := ∀ i : Fin k, A i

section Draws

variable {A : ℕ → Type uA} [∀ q, Fintype (A q)]

/-- Every set of ways is an event. -/
local instance waysMeasurableSpace (k : ℕ) : MeasurableSpace (Ways A k) := ⊤

local instance waysDiscrete (k : ℕ) : DiscreteMeasurableSpace (Ways A k) := ⟨fun _ => trivial⟩

/-- One draw at level `k`: a way to answer the first `k + 1` questions, and a height between zero and
one. -/
abbrev Draw (A : ℕ → Type uA) (k : ℕ) : Type uA := Ways A (k + 1) × unitInterval

/-- All ways are equally likely, and the height is uniform and independent of the way. -/
noncomputable def drawMeasure (A : ℕ → Type uA) [∀ q, Fintype (A q)] (k : ℕ) : Measure (Draw A k) :=
  (uniformOn (univ : Set (Ways A (k + 1)))).prod volume

/-- For every number of questions an endless list of independent draws. -/
abbrev Draws (A : ℕ → Type uA) : Type uA := ∀ k, ℕ → Draw A k

/-- The list for level `k`. -/
noncomputable def listMeasure (A : ℕ → Type uA) [∀ q, Fintype (A q)] (k : ℕ) : Measure (ℕ → Draw A k) :=
  Measure.infinitePi fun _ => drawMeasure A k

/-- All draws are independent. -/
noncomputable def drawsMeasure (A : ℕ → Type uA) [∀ q, Fintype (A q)] : Measure (Draws A) :=
  Measure.infinitePi fun k => listMeasure A k

variable [∀ q, Nonempty (A q)]

instance (k : ℕ) : IsProbabilityMeasure (uniformOn (univ : Set (Ways A k))) :=
  isProbabilityMeasure_uniformOn finite_univ univ_nonempty

instance (k : ℕ) : IsProbabilityMeasure (drawMeasure A k) := by
  unfold drawMeasure
  infer_instance

instance (k : ℕ) : IsProbabilityMeasure (listMeasure A k) := by
  unfold listMeasure
  infer_instance

instance : IsProbabilityMeasure (drawsMeasure A) := by
  unfold drawsMeasure
  infer_instance

variable (E : Exponents A) {K K' : Set (∀ q, A q)}

/-- The draws that pass after the answers `u`: the proposed way continues `u`, and the height is below its
weight, relative to the largest possible one. -/
def passing (K : Set (∀ q, A q)) {k : ℕ} (u : Ways A k) : Set (Draw A k) :=
  {d | shorten d.1 = u ∧ (d.2 : ℝ) * E.bound k < weight E K d.1}

omit [∀ q, Nonempty (A q)] in
theorem passing_mono (sub : K' ⊆ K) {k : ℕ} (u : Ways A k) : passing E K' u ⊆ passing E K u :=
  fun d pass => ⟨pass.1, pass.2.trans_le (weight_mono E sub d.1)⟩

omit [∀ q, Nonempty (A q)] in
theorem bound_pos (k : ℕ) : 0 < E.bound k := zero_lt_one.trans_le (E.one_le_bound k)

omit [∀ q, Nonempty (A q)] in
/-- The draws that propose one of the ways in `S` and pass by their height. -/
theorem measurableSet_below (K : Set (∀ q, A q)) {k : ℕ} (S : Set (Ways A (k + 1))) :
    MeasurableSet {d : Draw A k | d.1 ∈ S ∧ (d.2 : ℝ) * E.bound k < weight E K d.1} := by
  have parts : {d : Draw A k | d.1 ∈ S ∧ (d.2 : ℝ) * E.bound k < weight E K d.1} =
      ⋃ v ∈ S, ({v} : Set (Ways A (k + 1))) ×ˢ {h : unitInterval | (h : ℝ) * E.bound k < weight E K v} := by
    ext ⟨v, h⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨member, low⟩ => ⟨v, member, rfl, low⟩, by rintro ⟨_, member, rfl, low⟩; exact ⟨member, low⟩⟩
  rw [parts]
  refine MeasurableSet.biUnion (Set.to_countable S) fun v _ => MeasurableSet.of_discrete.prod ?_
  exact measurableSet_lt (by fun_prop) measurable_const

omit [∀ q, Nonempty (A q)] in
theorem measurableSet_passing (K : Set (∀ q, A q)) {k : ℕ} (u : Ways A k) :
    MeasurableSet (passing E K u) := measurableSet_below E K {v | shorten v = u}

omit [∀ q, Nonempty (A q)] in
/-- The probability that a draw proposes one of the ways in `s` and passes. -/
theorem drawMeasure_below (K : Set (∀ q, A q)) {k : ℕ} (s : Finset (Ways A (k + 1))) :
    drawMeasure A k {d | d.1 ∈ s ∧ (d.2 : ℝ) * E.bound k < weight E K d.1} =
      (Fintype.card (Ways A (k + 1)) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((∑ v ∈ s, weight E K v) / E.bound k) := by
  classical
  let height (v : Ways A (k + 1)) : unitInterval := ⟨weight E K v / E.bound k,
    div_nonneg (weight_nonneg E _) (bound_pos E k).le,
    div_le_one_of_le₀ (weight_le_bound E _) (bound_pos E k).le⟩
  have parts : {d : Draw A k | d.1 ∈ s ∧ (d.2 : ℝ) * E.bound k < weight E K d.1} =
      ⋃ v ∈ s, ({v} : Set (Ways A (k + 1))) ×ˢ Iio (height v) := by
    ext ⟨v, h⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff, exists_prop, mem_Iio]
    have low (v : Ways A (k + 1)) : h < height v ↔ (h : ℝ) * E.bound k < weight E K v :=
      lt_div_iff₀ (bound_pos E k)
    exact ⟨fun ⟨member, small⟩ => ⟨v, member, rfl, (low v).mpr small⟩, by
      rintro ⟨_, member, rfl, small⟩; exact ⟨member, (low _).mp small⟩⟩
  rw [parts, measure_biUnion_finset (fun v _ v' _ different => Set.disjoint_left.mpr fun d here there =>
      different ((mem_singleton_iff.mp (mem_prod.mp here).1).symm.trans
        (mem_singleton_iff.mp (mem_prod.mp there).1))) fun v _ => MeasurableSet.of_discrete.prod measurableSet_Iio,
    Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun v _ => (height v).2.1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [drawMeasure, Measure.prod_prod, unitInterval.volume_Iio, uniformOn_univ, Measure.count_singleton,
    one_div]

omit [∀ q, Nonempty (A q)] in
/-- The probability that a draw passes after the answers `u`. -/
theorem drawMeasure_passing (K : Set (∀ q, A q)) {k : ℕ} (u : Ways A k) :
    drawMeasure A k (passing E K u) =
      (Fintype.card (Ways A (k + 1)) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (mass E K u / E.bound k) := by
  refine Eq.trans (congrArg (drawMeasure A k) ?_) (drawMeasure_below E K (extensions u))
  ext d
  exact and_congr_left' mem_extensions.symm

/-- A quotient in which the number of ways and the largest weight cancel. -/
theorem cancel_card {k : ℕ} {a b : ℝ} (positive : 0 < b) :
    (Fintype.card (Ways A (k + 1)) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (a / E.bound k) /
        ((Fintype.card (Ways A (k + 1)) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (b / E.bound k)) =
      ENNReal.ofReal (a / b) := by
  have large := bound_pos E k
  rw [ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero)),
    ← ENNReal.ofReal_div_of_pos (div_pos positive large), div_div_div_cancel_right₀ large.ne']

/-! ## The held answers -/

/-- The answers that are held: at each level the first draw that passes after the answers held so far. -/
noncomputable def held (K : Set (∀ q, A q)) (draws : Draws A) : ∀ k, Ways A k
  | 0 => fun i => i.elim0
  | k + 1 => (draws k (firstIn (passing E K (held K draws k)) (draws k))).1

omit [∀ q, Nonempty (A q)] in
/-- The first `k` answers depend on the draws of the levels below `k`. -/
theorem held_congr {draws draws' : Draws A} {k : ℕ} (same : ∀ j < k, draws j = draws' j) :
    held E K draws k = held E K draws' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [held, held, ih fun j less => same j (less.trans (Nat.lt_succ_self k)),
      same k (Nat.lt_succ_self k)]

/-- The lists of level `k` whose first passing draw after `u` proposes `v`. -/
def picks (K : Set (∀ q, A q)) {k : ℕ} (u : Ways A k) (v : Ways A (k + 1)) : Set (ℕ → Draw A k) :=
  {list | (list (firstIn (passing E K u) list)).1 = v}

omit [∀ q, Nonempty (A q)] in
theorem measurableSet_picks {k : ℕ} (u : Ways A k) (v : Ways A (k + 1)) :
    MeasurableSet (picks E K u v) := by
  have hS := measurableSet_passing E K u
  have hv : MeasurableSet {d : Draw A k | d.1 = v} := measurable_fst (MeasurableSet.of_discrete (s := {v}))
  have parts : picks E K u v = keeps (passing E K u) (passing E K u ∩ {d | d.1 = v}) ∪
      ((⋂ i : ℕ, (fun list : ℕ → Draw A k => list i) ⁻¹' (passing E K u)ᶜ) ∩
        (fun list : ℕ → Draw A k => list 0) ⁻¹' {d | d.1 = v}) := by
    ext list
    by_cases some_passes : ∃ i, list i ∈ passing E K u
    · have here : list (firstIn (passing E K u) list) ∈ passing E K u := Nat.sInf_mem (s := {i | list i ∈ passing E K u}) some_passes
      have before : ∀ j < firstIn (passing E K u) list, list j ∉ passing E K u :=
        fun j less => Nat.notMem_of_lt_sInf less
      constructor
      · exact fun pick => Or.inl ⟨_, before, here, pick⟩
      · rintro (⟨i, earlier, inside, equal⟩ | ⟨none, _⟩)
        · change (list (firstIn (passing E K u) list)).1 = v
          rw [firstIn_eq inside earlier]
          exact equal
        · obtain ⟨i, passes⟩ := some_passes
          exact absurd passes (mem_iInter.mp none i)
    · have zero : firstIn (passing E K u) list = 0 :=
        Nat.sInf_eq_zero.mpr (Or.inr (eq_empty_of_forall_notMem fun i passes => some_passes ⟨i, passes⟩))
      constructor
      · intro pick
        refine Or.inr ⟨mem_iInter.mpr fun i passes => some_passes ⟨i, passes⟩, ?_⟩
        rwa [picks, mem_ofPred_eq, zero] at pick
      · rintro (⟨i, _, inside, _⟩ | ⟨_, equal⟩)
        · exact absurd ⟨i, inside⟩ some_passes
        · change (list (firstIn (passing E K u) list)).1 = v
          rw [zero]
          exact equal
  rw [parts]
  exact (measurableSet_keeps hS (hS.inter hv)).union
    ((MeasurableSet.iInter fun i => measurable_pi_apply i hS.compl).inter (measurable_pi_apply 0 hv))

open Classical in
/-- After answers that are possible, the next answer is chosen in proportion to its weight. -/
theorem listMeasure_picks {k : ℕ} {u : Ways A k} (begins : Begins K u) (v : Ways A (k + 1)) :
    listMeasure A k (picks E K u v) =
      if shorten v = u then ENNReal.ofReal (weight E K v / mass E K u) else 0 := by
  have positive : 0 < mass E K u := zero_lt_one.trans_le (one_le_mass E begins)
  have hS := measurableSet_passing E K u
  have some_chance : drawMeasure A k (passing E K u) ≠ 0 := by
    rw [drawMeasure_passing]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.ofReal_pos.mpr (div_pos positive (bound_pos E k))).ne'
  -- some draw passes
  have hits : ∀ᵐ list ∂listMeasure A k, list ∈ keeps (passing E K u) (passing E K u) := by
    refine mem_ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_keeps hS hS)).mpr ?_)
    rw [listMeasure, prior_keeps _ hS hS subset_rfl, ENNReal.div_self some_chance (measure_ne_top _ _)]
  have same : picks E K u v =ᵐ[listMeasure A k]
      keeps (passing E K u) (passing E K u ∩ {d | d.1 = v}) := by
    filter_upwards [hits] with list hit
    obtain ⟨i, before, inside⟩ := hit
    constructor
    · intro pick
      have pick : (list (firstIn (passing E K u) list)).1 = v := pick
      rw [firstIn_eq inside before] at pick
      exact ⟨i, before, inside, pick⟩
    · rintro ⟨j, earlier, there, equal⟩
      change (list (firstIn (passing E K u) list)).1 = v
      rw [firstIn_eq there earlier]
      exact equal
  have hv : MeasurableSet {d : Draw A k | d.1 = v} := measurable_fst (MeasurableSet.of_discrete (s := {v}))
  rw [measure_congr same, listMeasure, prior_keeps _ hS (hS.inter hv) inter_subset_left]
  split
  · rename_i continues
    have one : passing E K u ∩ {d | d.1 = v} =
        {d | d.1 ∈ ({v} : Finset (Ways A (k + 1))) ∧ (d.2 : ℝ) * E.bound k < weight E K d.1} := by
      ext d
      simp only [passing, mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, low⟩, equal⟩ => ⟨equal, low⟩, fun ⟨equal, low⟩ => ⟨⟨equal ▸ continues, low⟩, equal⟩⟩
    rw [one, drawMeasure_below, drawMeasure_passing, Finset.sum_singleton, cancel_card E positive]
  · rename_i other
    have none : passing E K u ∩ {d | d.1 = v} = ∅ := by
      ext d
      simp only [passing, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun ⟨⟨continues, _⟩, equal⟩ => other (equal ▸ continues)
    rw [none, measure_empty, ENNReal.zero_div]

/-- The probability that the held draw does not pass any more when `K` shrinks to `K'`. -/
theorem listMeasure_lost (sub : K' ⊆ K) {k : ℕ} {u : Ways A k} (begins : Begins K u) :
    listMeasure A k (keeps (passing E K u) (passing E K' u))ᶜ = ENNReal.ofReal (loss E K K' u) := by
  have positive : 0 < mass E K u := zero_lt_one.trans_le (one_le_mass E begins)
  have hS := measurableSet_passing E K u
  have hT := measurableSet_passing E K' u
  rw [prob_compl_eq_one_sub (measurableSet_keeps hS hT), listMeasure,
    prior_keeps _ hS hT (passing_mono E sub u), drawMeasure_passing, drawMeasure_passing,
    cancel_card E positive]
  change _ = ENNReal.ofReal (1 - mass E K' u / mass E K u)
  rw [ENNReal.ofReal_sub _ (div_nonneg (mass_nonneg E _) positive.le), ENNReal.ofReal_one]

omit [∀ q, Nonempty (A q)] in
theorem held_belowLevel (K : Set (∀ q, A q)) (k : ℕ) (S : Set (Ways A k)) :
    BelowLevel k {draws : Draws A | held E K draws k ∈ S} := fun draws draws' same member => by
  change held E K draws' k ∈ S
  rw [← held_congr E same]
  exact member

omit [∀ q, Nonempty (A q)] in
/-- What is held at level `k + 1`, by what is held at level `k`. -/
theorem held_succ_eq (K : Set (∀ q, A q)) (k : ℕ) (v : Ways A (k + 1)) :
    {draws : Draws A | held E K draws (k + 1) = v} =
      ⋃ u : Ways A k, {draws | held E K draws k = u} ∩ {draws | draws k ∈ picks E K u v} := by
  ext draws
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun equal => ⟨held E K draws k, rfl, equal⟩, by rintro ⟨u, rfl, equal⟩; exact equal⟩

omit [∀ q, Nonempty (A q)] in
theorem measurableSet_held (K : Set (∀ q, A q)) (k : ℕ) (u : Ways A k) :
    MeasurableSet {draws : Draws A | held E K draws k = u} := by
  induction k with
  | zero =>
    have : {draws : Draws A | held E K draws 0 = u} = univ :=
      eq_univ_of_forall fun draws => funext fun i => i.elim0
    rw [this]
    exact MeasurableSet.univ
  | succ k ih =>
    rw [held_succ_eq]
    exact MeasurableSet.iUnion fun before => (ih before).inter
      (measurable_pi_apply k (measurableSet_picks E before u))

/-- The probability that `u` is held and that the list of its level then does something. -/
theorem prob_held_and (K : Set (∀ q, A q)) {k : ℕ} (u : Ways A k) {F : Set (ℕ → Draw A k)}
    (hF : MeasurableSet F) :
    drawsMeasure A ({draws | held E K draws k = u} ∩ {draws | draws k ∈ F}) =
      drawsMeasure A {draws | held E K draws k = u} * listMeasure A k F :=
  (held_belowLevel E K k {u}).independent _ (measurableSet_held E K k u) hF

/-- **The held answers have the probabilities that the weights give them.** -/
theorem prob_held (nonempty : K.Nonempty) (k : ℕ) (u : Ways A k) :
    drawsMeasure A {draws | held E K draws k = u} = ENNReal.ofReal (belief E K u) := by
  classical
  induction k with
  | zero =>
    have : {draws : Draws A | held E K draws 0 = u} = univ :=
      eq_univ_of_forall fun draws => funext fun i => i.elim0
    rw [this, measure_univ, belief, ENNReal.ofReal_one]
  | succ k ih =>
    let v : Ways A (k + 1) := u
    change drawsMeasure A {draws | held E K draws (k + 1) = v} = ENNReal.ofReal (belief E K v)
    have dead {u : Ways A k} (none : ¬ Begins K u) : belief E K u = 0 := by
      cases k with
      | zero => exact absurd (nonempty.imp fun x member => ⟨member, funext fun i => i.elim0⟩) none
      | succ k => exact belief_eq_zero E none
    have each (u : Ways A k) : drawsMeasure A
        ({draws | held E K draws k = u} ∩ {draws | draws k ∈ picks E K u v}) =
          if shorten v = u then ENNReal.ofReal (belief E K v) else 0 := by
      rw [prob_held_and E K u (measurableSet_picks E u v), ih]
      by_cases begins : Begins K u
      · rw [listMeasure_picks E begins]
        split
        · rename_i same
          subst same
          rw [← ENNReal.ofReal_mul (belief_nonneg E _), belief]
        · rw [mul_zero]
      · rw [dead begins, ENNReal.ofReal_zero, zero_mul]
        split
        · rename_i same
          subst same
          rw [belief, dead begins, zero_mul, ENNReal.ofReal_zero]
        · rfl
    have apart : Pairwise (Function.onFun Disjoint fun u : Ways A k =>
        {draws : Draws A | held E K draws k = u} ∩ {draws | draws k ∈ picks E K u v}) :=
      fun u u' different => Set.disjoint_left.mpr fun draws here there =>
        different ((show held E K draws k = u from here.1).symm.trans there.1)
    rw [held_succ_eq, measure_iUnion apart fun u => (measurableSet_held E K k u).inter
      (measurable_pi_apply k (measurableSet_picks E u v)), tsum_congr each, tsum_fintype,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The answers that are held almost surely belong to a view in `K`. -/
theorem ae_begins (nonempty : K.Nonempty) (k : ℕ) :
    ∀ᵐ draws ∂drawsMeasure A, Begins K (held E K draws k) := by
  have none (u : Ways A k) (dead : ¬ Begins K u) : ∀ᵐ draws ∂drawsMeasure A, held E K draws k ≠ u := by
    refine mem_ae_iff.mpr ?_
    have : {draws : Draws A | held E K draws k ≠ u}ᶜ = {draws | held E K draws k = u} := by
      ext draws
      simp
    change drawsMeasure A {draws : Draws A | held E K draws k ≠ u}ᶜ = 0
    rw [this, prob_held E nonempty]
    cases k with
    | zero => exact absurd (nonempty.imp fun x member => ⟨member, funext fun i => i.elim0⟩) dead
    | succ k => rw [belief_eq_zero E dead, ENNReal.ofReal_zero]
  have all : ∀ᵐ draws ∂drawsMeasure A, ∀ u : Ways A k, ¬ Begins K u → held E K draws k ≠ u :=
    ae_all_iff.mpr fun u => by
      by_cases dead : Begins K u
      · exact Eventually.of_forall fun _ other => absurd dead other
      · exact (none u dead).mono fun _ different _ => different
  exact all.mono fun draws no => by_contra fun dead => no _ dead rfl

/-- Almost surely every longer beginning continues the shorter one. -/
theorem ae_shorten (nonempty : K.Nonempty) (k : ℕ) :
    ∀ᵐ draws ∂drawsMeasure A, shorten (held E K draws (k + 1)) = held E K draws k := by
  classical
  have none (u : Ways A k) (v : Ways A (k + 1)) (other : shorten v ≠ u) :
      ∀ᵐ draws ∂drawsMeasure A, ¬ (held E K draws k = u ∧ held E K draws (k + 1) = v) := by
    refine measure_mono_null (t := {draws | held E K draws k = u} ∩ {draws | draws k ∈ picks E K u v})
      (fun draws both => ?_) ?_
    · obtain ⟨here, there⟩ := not_not.mp both
      subst here
      exact ⟨rfl, there⟩
    · rw [prob_held_and E K u (measurableSet_picks E u v), prob_held E nonempty]
      by_cases begins : Begins K u
      · rw [listMeasure_picks E begins, ite_eq_right other, mul_zero]
      · cases k with
        | zero => exact absurd (nonempty.imp fun x member => ⟨member, funext fun i => i.elim0⟩) begins
        | succ k => rw [belief_eq_zero E begins, ENNReal.ofReal_zero, zero_mul]
  have all : ∀ᵐ draws ∂drawsMeasure A, ∀ (u : Ways A k) (v : Ways A (k + 1)), shorten v ≠ u →
      ¬ (held E K draws k = u ∧ held E K draws (k + 1) = v) :=
    ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => by
      by_cases other : shorten v = u
      · exact Eventually.of_forall fun _ different => absurd other different
      · exact (none u v other).mono fun _ no _ => no
  exact all.mono fun draws no => by_contra fun other => no _ _ other ⟨rfl, rfl⟩

/-- **The probability of a change** of the first `k` answers, when `K` shrinks to `K'`, is at most the sum of
the expected losses below level `k`. -/
theorem prob_change_le (sub : K' ⊆ K) (nonempty : K.Nonempty) (k : ℕ) :
    drawsMeasure A {draws | held E K' draws k ≠ held E K draws k} ≤
      ENNReal.ofReal (∑ i ∈ Finset.range k, expectedLoss E K K' i) := by
  classical
  induction k with
  | zero =>
    have : {draws : Draws A | held E K' draws 0 ≠ held E K draws 0} = ∅ :=
      eq_empty_of_forall_notMem fun draws different => different (funext fun i => i.elim0)
    rw [this, measure_empty]
    exact zero_le
  | succ k ih =>
    let lost (u : Ways A k) : Set (Draws A) :=
      {draws | held E K draws k = u} ∩ {draws | draws k ∈ (keeps (passing E K u) (passing E K' u))ᶜ}
    have cover : {draws : Draws A | held E K' draws (k + 1) ≠ held E K draws (k + 1)} ⊆
        {draws | held E K' draws k ≠ held E K draws k} ∪ ⋃ u, lost u := by
      intro draws changed
      by_cases same : held E K' draws k = held E K draws k
      · refine Or.inr (mem_iUnion.mpr ⟨held E K draws k, rfl, fun kept => changed ?_⟩)
        rw [held, held, same, (firstIn_of_keeps (passing_mono E sub _) kept).1]
      · exact Or.inl same
    have each (u : Ways A k) : drawsMeasure A (lost u) = ENNReal.ofReal (belief E K u * loss E K K' u) := by
      rw [prob_held_and E K u (measurableSet_keeps (measurableSet_passing E K u)
        (measurableSet_passing E K' u)).compl, prob_held E nonempty, ENNReal.ofReal_mul (belief_nonneg E u)]
      by_cases begins : Begins K u
      · rw [listMeasure_lost E sub begins]
      · have : belief E K u = 0 := by
          cases k with
          | zero => exact absurd (nonempty.imp fun x member => ⟨member, funext fun i => i.elim0⟩) begins
          | succ k => exact belief_eq_zero E begins
        rw [this, ENNReal.ofReal_zero, zero_mul, zero_mul]
    refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
    rw [Finset.sum_range_succ, ENNReal.ofReal_add
      (Finset.sum_nonneg fun i _ => expectedLoss_nonneg E sub i) (expectedLoss_nonneg E sub k)]
    refine add_le_add ih ((measure_iUnion_le _).trans (le_of_eq ?_))
    rw [tsum_fintype, Finset.sum_congr rfl fun u _ => each u, expectedLoss,
      ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (belief_nonneg E u) (loss_nonneg E sub u)]

/-- What the first `k` answers cost altogether, for given exponents. -/
noncomputable def priceBound (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, Real.log (Fintype.card (A 0) * E.bound 0) * ∏ j ∈ Finset.range i, (E.exponent j)⁻¹

/-- **The average number of changes** of the first `k` answers is bounded by the exponents alone. -/
theorem sum_prob_change_le {K : ℕ → Set (∀ q, A q)} (shrinking : Antitone K)
    (nonempty : ∀ n, (K n).Nonempty) (k : ℕ) :
    ∑' n, drawsMeasure A {draws | held E (K (n + 1)) draws k ≠ held E (K n) draws k} ≤
      ENNReal.ofReal (priceBound E k) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  calc ∑ n ∈ Finset.range N, drawsMeasure A {draws | held E (K (n + 1)) draws k ≠ held E (K n) draws k}
      ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (∑ i ∈ Finset.range k, expectedLoss E (K n) (K (n + 1)) i) :=
        Finset.sum_le_sum fun n _ => prob_change_le E (shrinking (Nat.le_succ n)) (nonempty n) k
    _ = ENNReal.ofReal (∑ n ∈ Finset.range N, ∑ i ∈ Finset.range k, expectedLoss E (K n) (K (n + 1)) i) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ =>
          Finset.sum_nonneg fun i _ => expectedLoss_nonneg E (shrinking (Nat.le_succ n)) i).symm
    _ ≤ _ := by
        rw [Finset.sum_comm]
        exact ENNReal.ofReal_le_ofReal
          (Finset.sum_le_sum fun i _ => sum_expectedLoss_le E shrinking nonempty i N)

/-! ## The agent -/

/-- The view that is held. -/
noncomputable def drawnView (K : Set (∀ q, A q)) (draws : Draws A) (q : ℕ) : A q :=
  held E K draws (q + 1) (Fin.last q)

/-- Almost surely the view begins with what is held at every level. -/
theorem ae_beginning_drawnView (nonempty : K.Nonempty) :
    ∀ᵐ draws ∂drawsMeasure A, ∀ k, beginning k (drawnView E K draws) = held E K draws k := by
  filter_upwards [ae_all_iff.mpr fun k => ae_shorten E nonempty k] with draws longer k
  induction k with
  | zero => exact funext fun i => i.elim0
  | succ k ih =>
    refine funext fun i => Fin.lastCases (motive := fun i => beginning (k + 1) (drawnView E K draws) i =
      held E K draws (k + 1) i) rfl (fun i => ?_) i
    exact (congrFun ih i).trans (congrFun (longer k) i).symm

variable {World : Type uW} {Law : Type uL} (Sat : World → Law → Prop) (ask : World → ∀ q, A q)

/-- **The agent that draws a definite view.** -/
noncomputable def drawnAgent : RandomAgent Law A where
  Outcome := Draws A
  coins := drawsMeasure A
  agent draws laws := drawnView E (ask '' possible Sat laws) draws
  measurable laws q y := by
    have parts : {draws : Draws A | drawnView E (ask '' possible Sat laws) draws q = y} =
        ⋃ v ∈ {v : Ways A (q + 1) | v (Fin.last q) = y},
          {draws | held E (ask '' possible Sat laws) draws (q + 1) = v} := by
      ext draws
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      exact ⟨fun same => ⟨_, same, rfl⟩, by rintro ⟨v, same, equal⟩; rw [drawnView, equal]; exact same⟩
    rw [parts]
    exact MeasurableSet.biUnion (Set.to_countable _) fun v _ => measurableSet_held E _ _ v

variable {Sat ask} {L : ℕ → Law}

/-- **Its average price** for the answer to question `q`, on every source that is satisfiable so far. -/
theorem averagePrice_drawnAgent_le (soFar : SatisfiableSoFar Sat L) (q : ℕ) :
    averagePrice (drawnAgent E Sat ask) q L ≤ ENNReal.ofReal (priceBound E (q + 1)) := by
  let K (n : ℕ) : Set (∀ q, A q) := ask '' possible Sat (history L n)
  have shrinking : Antitone K := fun _ _ le => image_mono (possible_anti L le)
  have nonempty (n : ℕ) : (K n).Nonempty := (soFar n).image ask
  have measurable (n : ℕ) :
      MeasurableSet {draws : Draws A | held E (K (n + 1)) draws (q + 1) ≠ held E (K n) draws (q + 1)} := by
    have parts : {draws : Draws A | held E (K (n + 1)) draws (q + 1) = held E (K n) draws (q + 1)} =
        ⋃ v : Ways A (q + 1), {draws | held E (K (n + 1)) draws (q + 1) = v} ∩
          {draws | held E (K n) draws (q + 1) = v} := by
      ext draws
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun same => ⟨_, same, rfl⟩, fun ⟨v, here, there⟩ => here.trans there.symm⟩
    refine MeasurableSet.compl (s := {draws : Draws A | held E (K (n + 1)) draws (q + 1) =
      held E (K n) draws (q + 1)}) ?_
    rw [parts]
    exact MeasurableSet.iUnion fun v => (measurableSet_held E _ _ v).inter (measurableSet_held E _ _ v)
  refine (lintegral_encard_le _ measurable fun draws n changed same => ?_).trans
    (sum_prob_change_le E shrinking nonempty (q + 1))
  exact changed (congrFun same (Fin.last q))

/-- **Almost surely it settles**, on a view that is coherent so far. -/
theorem settles_drawnAgent (soFar : SatisfiableSoFar Sat L) :
    ∀ᵐ draws ∂(drawnAgent E Sat ask).coins,
      ∃ v, Settles (run ((drawnAgent E Sat ask).agent draws) L) v ∧ CoherentSoFar Sat ask L v := by
  let K (n : ℕ) : Set (∀ q, A q) := ask '' possible Sat (history L n)
  have nonempty (n : ℕ) : (K n).Nonempty := (soFar n).image ask
  have finite : ∀ᵐ draws ∂drawsMeasure A, ∀ q,
      price (run ((drawnAgent E Sat ask).agent draws) L) q ≠ ⊤ := by
    refine ae_all_iff.mpr fun q => ?_
    have few := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sum_prob_change_le E
      (K := K) (fun _ _ le => image_mono (possible_anti L le)) nonempty (q + 1))
    filter_upwards [ae_eventually_notMem few] with draws rests
    obtain ⟨start, still⟩ := eventually_atTop.mp rests
    refine Set.encard_ne_top_iff.mpr ((Set.finite_Iio start).subset fun n changed => ?_)
    by_contra late
    exact still n (not_lt.mp late) fun same => changed (congrFun same (Fin.last q))
  have begins : ∀ᵐ draws ∂drawsMeasure A, ∀ n k, Begins (K n) (held E (K n) draws k) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ae_begins E (nonempty n) k
  have view : ∀ᵐ draws ∂drawsMeasure A, ∀ n k,
      beginning k (drawnView E (K n) draws) = held E (K n) draws k :=
    ae_all_iff.mpr fun n => ae_beginning_drawnView E (nonempty n)
  filter_upwards [finite, begins, view] with draws cheap possible_ view
  obtain ⟨v, settles⟩ := exists_settles_of_price_ne_top cheap
  refine ⟨v, settles, fun n k => ?_⟩
  have all : ∀ᶠ m in atTop, ∀ q ∈ Finset.range k, drawnView E (K m) draws q = v q :=
    (Filter.eventually_all_finset _).mpr fun q _ => settles q
  obtain ⟨m, later, agrees⟩ := ((eventually_ge_atTop n).and all).exists
  obtain ⟨_, ⟨w, member, rfl⟩, same⟩ := possible_ m k
  refine ⟨w, possible_anti L later member, fun q less => ?_⟩
  exact (congrFun (same.trans (view m k).symm) ⟨q, less⟩).trans (agrees q (Finset.mem_range.mpr less))

/-- Almost surely it never contradicts what it was told. -/
theorem neverContradicts_drawnAgent (m : ℕ) : NeverContradicts Sat ask m (drawnAgent E Sat ask) := by
  intro laws nonempty
  have some_view := nonempty.image ask
  have both : ∀ᵐ draws ∂drawsMeasure A, ∃ w ∈ possible Sat laws,
      beginning m (ask w) = beginning m (drawnView E (ask '' possible Sat laws) draws) := by
    filter_upwards [ae_begins E some_view m, ae_beginning_drawnView E some_view] with draws begins view
    obtain ⟨_, ⟨w, member, rfl⟩, same⟩ := begins
    exact ⟨w, member, same.trans (view m).symm⟩
  exact both

end Draws

end Mettapedia.Logic.WorldModel.DefiniteViews
