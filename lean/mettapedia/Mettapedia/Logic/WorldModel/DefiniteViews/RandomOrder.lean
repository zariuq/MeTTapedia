module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Coins
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Trying the possible answers in a random order

Let every question have finitely many possible answers.  This agent orders, for every way of answering
the questions before question `k`, the possible answers to question `k` at random, once and for all, and
always gives the first view that is still possible, question by question.  The source is fixed before
the orders are drawn.

* `probability_first`: in a uniformly random order each member of a finite set is its first member with
  the same probability.
* `sum_probability_first_le`: when a finite set shrinks, the average number of members that are first at
  some time is at most the harmonic number `H` of its size.
* `average_changes_le`: the first `m` answers together change at most `∏ i < m, H (a i) - 1` times on
  average, where question `i` has `a i` possible answers.  Without coins the exact number is
  `∏ i < m, a i - 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uW uL uA uV

/-- The harmonic numbers `1 + 1/2 + … + 1/n`, as extended nonnegative reals. -/
noncomputable def harmonicSum (n : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ≥0∞)⁻¹

theorem harmonicSum_succ (n : ℕ) : harmonicSum (n + 1) = harmonicSum n + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
  Finset.sum_range_succ _ _

theorem harmonicSum_mono : Monotone harmonicSum := fun _ _ le =>
  Finset.sum_le_sum_of_subset (Finset.range_mono le)

theorem harmonicSum_ne_top (n : ℕ) : harmonicSum n ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun i _ => ENNReal.inv_ne_top.mpr (by positivity)

/-! ## One finite set in a random order -/

section OneSet

variable {V : Type uV} [Fintype V]

/-- An order of a finite type: a numbering of all its elements. -/
abbrev Numberings (V : Type uV) [Fintype V] : Type uV := V ≃ Fin (Fintype.card V)

instance : MeasurableSpace (Numberings V) := ⊤

instance : DiscreteMeasurableSpace (Numberings V) := ⟨fun _ => trivial⟩

/-- All orders are equally likely. -/
noncomputable def uniformOrder (V : Type uV) [Fintype V] : Measure (Numberings V) :=
  uniformOn univ

instance : IsProbabilityMeasure (uniformOrder V) := by
  have : Nonempty (Numberings V) := ⟨Fintype.equivFin V⟩
  exact isProbabilityMeasure_uniformOn finite_univ univ_nonempty

/-- `v` comes first in `S`. -/
def IsFirst (order : Numberings V) (S : Finset V) (v : V) : Prop := ∀ w ∈ S, order v ≤ order w

/-- **Each member of a set is equally likely to come first.** -/
theorem probability_first {S : Finset V} {v : V} (member : v ∈ S) :
    uniformOrder V {order | IsFirst order S v} = (S.card : ℝ≥0∞)⁻¹ := by
  classical
  -- exchanging two members of `S` exchanges the orders in which they come first
  have same (w : V) (member' : w ∈ S) :
      uniformOrder V {order | IsFirst order S w} = uniformOrder V {order | IsFirst order S v} := by
    rw [uniformOrder, uniformOn_univ, uniformOn_univ]
    congr 1
    have stays (u : V) (inside : u ∈ S) : Equiv.swap v w u ∈ S := by
      by_cases hv : u = v
      · rw [hv, Equiv.swap_apply_left]; exact member'
      · by_cases hw : u = w
        · rw [hw, Equiv.swap_apply_right]; exact member
        · rwa [Equiv.swap_apply_of_ne_of_ne hv hw]
    have image : (fun order : Numberings V => (Equiv.swap v w).trans order) ''
        {order | IsFirst order S w} = {order | IsFirst order S v} := by
      ext order
      constructor
      · rintro ⟨order', first, rfl⟩ u inside
        simp only [Equiv.trans_apply, Equiv.swap_apply_left]
        exact first _ (stays u inside)
      · intro first
        refine ⟨(Equiv.swap v w).trans order, fun u inside => ?_, ?_⟩
        · simp only [Equiv.trans_apply, Equiv.swap_apply_right]
          exact first _ (stays u inside)
        · ext u
          simp
    have injective : Function.Injective fun order : Numberings V => (Equiv.swap v w).trans order :=
      fun first second equal => by
        ext u
        have := congrArg (fun e : Numberings V => (e (Equiv.swap v w u) : ℕ)) equal
        simpa using this
    rw [← image, Measure.count_injective_image injective]
  have cover : (⋃ w ∈ S, {order : Numberings V | IsFirst order S w}) = univ := by
    refine eq_univ_of_forall fun order => ?_
    obtain ⟨w, inside, first⟩ := S.exists_min_image order ⟨v, member⟩
    exact mem_biUnion inside first
  have disjoint : (S : Set V).PairwiseDisjoint fun w => {order : Numberings V | IsFirst order S w} := by
    intro w inside w' inside' different
    refine Set.disjoint_left.mpr fun order first first' => different ?_
    exact order.injective (le_antisymm (first w' inside') (first' w inside))
  have total : (S.card : ℝ≥0∞) * uniformOrder V {order | IsFirst order S v} = 1 := by
    rw [← measure_univ (μ := uniformOrder V), ← cover,
      measure_biUnion_finset disjoint fun _ _ => MeasurableSet.of_discrete, Finset.sum_congr rfl same,
      Finset.sum_const, nsmul_eq_mul]
  exact (ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at total))

/-- If at most `k` elements have weight at most `k`, for all `k`, then the sum of the reciprocal weights
is at most the harmonic number of the size. -/
theorem sum_inv_le_harmonicSum {X : Type uV} (weight : X → ℕ) (S : Finset X)
    (few : ∀ k, (S.filter fun x => weight x ≤ k).card ≤ k) :
    ∑ x ∈ S, (weight x : ℝ≥0∞)⁻¹ ≤ harmonicSum S.card := by
  classical
  induction size : S.card generalizing S with
  | zero => simp [Finset.card_eq_zero.mp size]
  | succ n ih =>
    obtain ⟨x, member, heavy⟩ : ∃ x ∈ S, n + 1 ≤ weight x := by
      by_contra light
      push Not at light
      have all : S.filter (fun x => weight x ≤ n) = S :=
        Finset.filter_true_of_mem fun x member => Nat.le_of_lt_succ (light x member)
      have := few n
      rw [all, size] at this
      omega
    rw [← Finset.sum_erase_add _ _ member, harmonicSum_succ]
    refine add_le_add (ih (S.erase x) (fun k => ?_) (by rw [Finset.card_erase_of_mem member, size]; rfl)) ?_
    · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (few k)
    · exact ENNReal.inv_le_inv.mpr (by exact_mod_cast heavy)

/-- **When a set shrinks, few of its members are ever first**: on average no more than the harmonic number
of its size. -/
theorem sum_probability_first_le {T : ℕ → Finset V} (shrinking : Antitone T) :
    ∑ v ∈ T 0, uniformOrder V {order | ∃ n, v ∈ T n ∧ IsFirst order (T n) v} ≤
      harmonicSum (T 0).card := by
  classical
  -- the size of the smallest of the sets that contain `v`
  let sizes (v : V) : Set ℕ := {k | ∃ n, v ∈ T n ∧ (T n).card = k}
  let weight (v : V) : ℕ := sInf (sizes v)
  have attained (v : V) (member : v ∈ T 0) : ∃ n, v ∈ T n ∧ (T n).card = weight v :=
    Nat.sInf_mem (s := sizes v) ⟨_, 0, member, rfl⟩
  refine (Finset.sum_le_sum fun v member => ?_).trans (sum_inv_le_harmonicSum weight (T 0) fun k => ?_)
  · obtain ⟨n, inside, size⟩ := attained v member
    rw [← size, ← probability_first inside]
    refine measure_mono ?_
    rintro order ⟨i, inside', first⟩
    rcases le_total i n with le | le
    · exact fun w there => first w (shrinking le there)
    · have small : weight v ≤ (T i).card := Nat.sInf_le ⟨i, inside', rfl⟩
      have same : T i = T n := Finset.eq_of_subset_of_card_le (shrinking le) (size.trans_le small)
      exact same ▸ first
  · by_cases some_small : ∃ n, (T n).card ≤ k
    · refine (Finset.card_le_card fun v member => ?_).trans (Nat.find_spec some_small)
      obtain ⟨member, light⟩ := Finset.mem_filter.mp member
      obtain ⟨n, inside, size⟩ := attained v member
      exact shrinking (Nat.find_min' some_small (size.trans_le light)) inside
    · rw [Finset.card_eq_zero.mpr]
      · exact Nat.zero_le k
      · refine Finset.filter_eq_empty_iff.mpr fun v member light => ?_
        obtain ⟨n, _, size⟩ := attained v member
        exact some_small ⟨n, size.trans_le light⟩

end OneSet

/-! ## Independent levels -/

section Levels

variable {Ω : ℕ → Type uV}

/-- An event that the outcomes of the levels below `k` determine. -/
def BelowLevel (k : ℕ) (F : Set (∀ j, Ω j)) : Prop :=
  ∀ o o' : ∀ j, Ω j, (∀ j < k, o j = o' j) → o ∈ F → o' ∈ F

theorem BelowLevel.eq_preimage {k : ℕ} {F : Set (∀ j, Ω j)} (below : BelowLevel k F) :
    F = (fun (o : ∀ j, Ω j) (i : Finset.range k) => o i) ⁻¹'
      {g | ∃ o ∈ F, ∀ i : Finset.range k, g i = o i} := by
  ext o
  constructor
  · exact fun member => ⟨o, member, fun _ => rfl⟩
  · rintro ⟨o', member, same⟩
    exact below o' o (fun j less => (same ⟨j, Finset.mem_range.mpr less⟩).symm) member

/-- **Independent levels**: when the levels are drawn independently, what happens at level `k` is
independent of every event that the levels below determine. -/
theorem BelowLevel.independent [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
    [∀ j, IsProbabilityMeasure (μ j)] {k : ℕ} {F : Set (∀ j, Ω j)} (below : BelowLevel k F)
    (hF : MeasurableSet F) {E : Set (Ω k)} (hE : MeasurableSet E) :
    Measure.infinitePi μ (F ∩ {o | o k ∈ E}) = Measure.infinitePi μ F * μ k E := by
  classical
  have all : iIndepFun (fun (j : ℕ) (o : ∀ j, Ω j) => o j) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ x => x) fun _ => measurable_id
  have two := all.indepFun_finset (Finset.range k) {k} (by simp) fun j => measurable_pi_apply j
  obtain ⟨some⟩ : Nonempty (∀ j, Ω j) :=
    ⟨fun j => (Measure.nonempty_of_neZero (μ j)).some⟩
  -- fill the levels from `k` on with one fixed outcome
  let fill (g : ∀ i : Finset.range k, Ω i) (j : ℕ) : Ω j :=
    if less : j ∈ Finset.range k then g ⟨j, less⟩ else some j
  have measurable_fill : Measurable fill := Measurable.of_eval fun j => by
    by_cases less : j ∈ Finset.range k
    · simpa only [fill, dite_eq_left less] using measurable_pi_apply (⟨j, less⟩ : Finset.range k)
    · simpa only [fill, dite_eq_right less] using measurable_const
  have below_eq : F = (fun (o : ∀ j, Ω j) (i : Finset.range k) => o i) ⁻¹' (fill ⁻¹' F) := by
    have same (o : ∀ j, Ω j) (j : ℕ) (less : j < k) : fill (fun i => o i) j = o j := by
      simp only [fill, dite_eq_left (Finset.mem_range.mpr less)]
    ext o
    exact ⟨below _ _ fun j less => (same o j less).symm, below _ _ fun j less => same o j less⟩
  have level : {o : ∀ j, Ω j | o k ∈ E} = (fun (o : ∀ j, Ω j) (i : ({k} : Finset ℕ)) => o i) ⁻¹'
      {g | g ⟨k, Finset.mem_singleton_self k⟩ ∈ E} := rfl
  have one : Measure.infinitePi μ {o | o k ∈ E} = μ k E :=
    (measurePreserving_eval_infinitePi μ k).measure_preimage hE.nullMeasurableSet
  rw [← one]
  conv_lhs => rw [below_eq, level]
  have hLevel : MeasurableSet {g : ∀ i : ({k} : Finset ℕ), Ω i | g ⟨k, Finset.mem_singleton_self k⟩ ∈ E} :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ)) hE
  rw [two.measure_inter_preimage_eq_mul _ _ (measurable_fill hF) hLevel, ← below_eq, ← level]

end Levels

/-! ## All questions, one after the other -/

section Views

variable {A : ℕ → Type uA}

/-- The first `m` answers determine all shorter beginnings. -/
theorem beginning_eq_of_le {x y : ∀ q, A q} {j k : ℕ} (le : j ≤ k)
    (same : beginning k x = beginning k y) : beginning j x = beginning j y :=
  funext fun i => congrFun same ⟨i, i.isLt.trans_le le⟩

/-- Forget the last answer. -/
def shorten {k : ℕ} (v : ∀ i : Fin (k + 1), A i) : ∀ i : Fin k, A i := fun i => v i.castSucc

variable [∀ q, Fintype (A q)]

/-- The coins: for every `k` an order of the ways to answer the first `k + 1` questions. -/
abbrev Orders (A : ℕ → Type uA) [∀ q, Fintype (A q)] : Type uA :=
  ∀ k, Numberings (∀ i : Fin (k + 1), A i)

/-- All these orders are drawn uniformly and independently. -/
noncomputable def randomOrders (A : ℕ → Type uA) [∀ q, Fintype (A q)] : Measure (Orders A) :=
  Measure.infinitePi fun k => uniformOrder (∀ i : Fin (k + 1), A i)

instance : IsProbabilityMeasure (randomOrders A) := by
  unfold randomOrders
  infer_instance

/-- The first `k` answers of `x` come first in `K`, question by question. -/
def Leads (orders : Orders A) (K : Set (∀ q, A q)) (k : ℕ) (x : ∀ q, A q) : Prop :=
  x ∈ K ∧ ∀ j < k, ∀ y ∈ K, beginning j y = beginning j x →
    orders j (beginning (j + 1) x) ≤ orders j (beginning (j + 1) y)

variable {orders : Orders A} {K : Set (∀ q, A q)}

theorem Leads.of_beginning_eq {k : ℕ} {x y : ∀ q, A q} (leads : Leads orders K k x) (member : y ∈ K)
    (same : beginning k y = beginning k x) : Leads orders K k y := by
  refine ⟨member, fun j less z inside near => ?_⟩
  rw [beginning_eq_of_le (Nat.succ_le_of_lt less) same]
  exact leads.2 j less z inside (near.trans (beginning_eq_of_le less.le same))

theorem Leads.mono {k : ℕ} {x : ∀ q, A q} {K' : Set (∀ q, A q)} (leads : Leads orders K k x)
    (sub : K' ⊆ K) (member : x ∈ K') : Leads orders K' k x :=
  ⟨member, fun j less y inside => leads.2 j less y (sub inside)⟩

theorem Leads.of_le {k m : ℕ} {x : ∀ q, A q} (leads : Leads orders K m x) (le : k ≤ m) :
    Leads orders K k x := ⟨leads.1, fun j less => leads.2 j (less.trans_le le)⟩

theorem Leads.beginning_eq {k : ℕ} {x y : ∀ q, A q} (leads : Leads orders K k x)
    (leads' : Leads orders K k y) : beginning k x = beginning k y := by
  induction k with
  | zero => exact funext fun i => i.elim0
  | succ k ih =>
    have before := ih (leads.of_le (Nat.le_succ k)) (leads'.of_le (Nat.le_succ k))
    exact (orders k).injective (le_antisymm (leads.2 k (Nat.lt_succ_self k) y leads'.1 before.symm)
      (leads'.2 k (Nat.lt_succ_self k) x leads.1 before))

theorem exists_leads (orders : Orders A) (nonempty : K.Nonempty) (k : ℕ) : ∃ x, Leads orders K k x := by
  induction k with
  | zero => exact nonempty.imp fun x member => ⟨member, fun j less => absurd less (Nat.not_lt_zero j)⟩
  | succ k ih =>
    obtain ⟨x, leads⟩ := ih
    obtain ⟨_, ⟨y, ⟨member, same⟩, rfl⟩, first⟩ := Set.exists_min_image
      (beginning (k + 1) '' {y | y ∈ K ∧ beginning k y = beginning k x}) (orders k) (Set.toFinite _)
      ⟨_, x, ⟨leads.1, rfl⟩, rfl⟩
    refine ⟨y, member, fun j less z inside near => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
    · exact (leads.of_beginning_eq member same).2 j earlier z inside near
    · exact first _ ⟨z, ⟨inside, near.trans same⟩, rfl⟩

variable [∀ q, Nonempty (A q)]

open Classical in
/-- The first view of `K` in the drawn orders, question by question. -/
noncomputable def firstDrawn (orders : Orders A) (K : Set (∀ q, A q)) (q : ℕ) : A q :=
  if nonempty : K.Nonempty then (exists_leads orders nonempty (q + 1)).choose q
  else Classical.arbitrary _

theorem Leads.beginning_firstDrawn {k : ℕ} {x : ∀ q, A q} (leads : Leads orders K k x) :
    beginning k (firstDrawn orders K) = beginning k x := by
  refine funext fun i => ?_
  have nonempty : K.Nonempty := ⟨x, leads.1⟩
  change firstDrawn orders K i = x i
  rw [firstDrawn, dite_eq_left nonempty]
  exact congrFun ((exists_leads orders nonempty (i + 1)).choose_spec.beginning_eq
    (leads.of_le (Nat.succ_le_of_lt i.isLt))) ⟨i, Nat.lt_succ_self i⟩

omit [∀ q, Nonempty (A q)] in
theorem BelowLevel.measurableSet {k : ℕ} {F : Set (Orders A)} (below : BelowLevel k F) :
    MeasurableSet F := by
  rw [below.eq_preimage]
  have restricts : Measurable fun (o : Orders A) (i : Finset.range k) => o i :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  exact restricts MeasurableSet.of_discrete

/-- The orders for which the agent gives at some stage the answers `v` to the first `k` questions. -/
def visits (K : ℕ → Set (∀ q, A q)) (k : ℕ) (v : ∀ i : Fin k, A i) : Set (Orders A) :=
  {orders | ∃ n x, Leads orders (K n) k x ∧ beginning k x = v}

omit [∀ q, Nonempty (A q)] in
theorem visits_belowLevel (K : ℕ → Set (∀ q, A q)) (k : ℕ) (v : ∀ i : Fin k, A i) :
    BelowLevel k (visits K k v) := by
  rintro o o' same ⟨n, x, leads, begins⟩
  refine ⟨n, x, ⟨leads.1, fun j less y inside near => ?_⟩, begins⟩
  rw [← same j less]
  exact leads.2 j less y inside near

open Classical in
/-- The ways to continue the answers `u` by one answer that are possible at stage `n`. -/
noncomputable def continuations (K : ℕ → Set (∀ q, A q)) {k : ℕ} (u : ∀ i : Fin k, A i) (n : ℕ) :
    Finset (∀ i : Fin (k + 1), A i) :=
  Finset.univ.filter fun w => shorten w = u ∧ ∃ y ∈ K n, beginning (k + 1) y = w

omit [∀ q, Nonempty (A q)] in
theorem card_continuations_le (K : ℕ → Set (∀ q, A q)) {k : ℕ} (u : ∀ i : Fin k, A i) (n : ℕ) :
    (continuations K u n).card ≤ Fintype.card (A k) := by
  classical
  refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (A k)))
    (fun w => w (Fin.last k)) (fun _ _ => Finset.mem_univ _) fun w member w' member' same => ?_
  have before := (Finset.mem_filter.mp member).2.1.trans (Finset.mem_filter.mp member').2.1.symm
  refine funext fun i => ?_
  refine Fin.lastCases (motive := fun i => w i = w' i) same (fun i => congrFun before i) i

omit [∀ q, Nonempty (A q)] in
/-- **The average number of beginnings that the agent ever holds** is at most the product of the harmonic
numbers of the numbers of possible answers. -/
theorem sum_visits_le {K : ℕ → Set (∀ q, A q)} (shrinking : Antitone K) (k : ℕ) :
    ∑ v, randomOrders A (visits K k v) ≤ ∏ i ∈ Finset.range k, harmonicSum (Fintype.card (A i)) := by
  classical
  induction k with
  | zero =>
    rw [Finset.prod_range_zero, Fintype.sum_unique]
    exact prob_le_one
  | succ k ih =>
    have anti (u : ∀ i : Fin k, A i) : Antitone (continuations K u) := fun n m le w member => by
      obtain ⟨_, begins, y, inside, same⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, begins, y, shrinking le inside, same⟩
    let first (v : ∀ i : Fin (k + 1), A i) : Set (Numberings (∀ i : Fin (k + 1), A i)) :=
      {order | ∃ n, v ∈ continuations K (shorten v) n ∧ IsFirst order (continuations K (shorten v) n) v}
    -- a longer beginning is held only if the shorter one is, and if it comes first among its rivals
    have step (v : ∀ i : Fin (k + 1), A i) : randomOrders A (visits K (k + 1) v) ≤
        randomOrders A (visits K k (shorten v)) * uniformOrder _ (first v) := by
      rw [randomOrders, ← (visits_belowLevel K k (shorten v)).independent _
        (visits_belowLevel K k (shorten v)).measurableSet MeasurableSet.of_discrete]
      refine measure_mono ?_
      rintro o ⟨n, x, leads, rfl⟩
      refine ⟨⟨n, x, leads.of_le (Nat.le_succ k), rfl⟩, n, ?_, fun w member => ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, x, leads.1, rfl⟩
      · obtain ⟨_, begins, y, inside, rfl⟩ := Finset.mem_filter.mp member
        exact leads.2 k (Nat.lt_succ_self k) y inside begins
    have rivals (u : ∀ i : Fin k, A i) :
        ∑ v ∈ Finset.univ.filter (fun v : ∀ i : Fin (k + 1), A i => shorten v = u),
          uniformOrder _ (first v) ≤ harmonicSum (Fintype.card (A k)) := by
      refine le_trans ?_ ((sum_probability_first_le (anti u)).trans
        (harmonicSum_mono (card_continuations_le K u 0)))
      refine le_trans (le_of_eq (Finset.sum_subset_zero_on_sdiff (fun v member => ?_) (fun v member => ?_)
        fun v member => rfl).symm) (Finset.sum_le_sum fun v member => measure_mono ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2.1⟩
      · obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp member
        have begins := (Finset.mem_filter.mp inside).2
        have : first v = ∅ := by
          refine eq_empty_of_forall_notMem fun order => ?_
          rintro ⟨n, there, _⟩
          rw [begins] at there
          exact outside (anti u (Nat.zero_le n) there)
        rw [this, measure_empty]
      · have begins := (Finset.mem_filter.mp member).2.1
        rintro order ⟨n, there, comes⟩
        rw [begins] at there comes
        exact ⟨n, there, comes⟩
    calc ∑ v, randomOrders A (visits K (k + 1) v)
        ≤ ∑ v, randomOrders A (visits K k (shorten v)) * uniformOrder _ (first v) :=
          Finset.sum_le_sum fun v _ => step v
      _ = ∑ u, ∑ v ∈ Finset.univ.filter (fun v : ∀ i : Fin (k + 1), A i => shorten v = u),
            randomOrders A (visits K k (shorten v)) * uniformOrder _ (first v) :=
          (Finset.sum_fiberwise _ _ _).symm
      _ = ∑ u, randomOrders A (visits K k u) *
            ∑ v ∈ Finset.univ.filter (fun v : ∀ i : Fin (k + 1), A i => shorten v = u),
              uniformOrder _ (first v) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v member => by rw [(Finset.mem_filter.mp member).2]
      _ ≤ ∑ u, randomOrders A (visits K k u) * harmonicSum (Fintype.card (A k)) :=
          Finset.sum_le_sum fun u _ => by gcongr; exact rivals u
      _ = (∑ u, randomOrders A (visits K k u)) * harmonicSum (Fintype.card (A k)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∏ i ∈ Finset.range k, harmonicSum (Fintype.card (A i))) * harmonicSum (Fintype.card (A k)) := by
          gcongr
      _ = _ := (Finset.prod_range_succ _ _).symm

/-- A beginning that was given up never returns, so there is one change less than there are beginnings
held. -/
theorem encard_changes_add_one_le {K : ℕ → Set (∀ q, A q)} (shrinking : Antitone K)
    (nonempty : ∀ n, (K n).Nonempty) (orders : Orders A) (k : ℕ) :
    {n | beginning k (firstDrawn orders (K (n + 1))) ≠ beginning k (firstDrawn orders (K n))}.encard + 1 ≤
      {v | orders ∈ visits K k v}.encard := by
  let held (n : ℕ) : ∀ i : Fin k, A i := beginning k (firstDrawn orders (K n))
  have leader (n : ℕ) : ∃ x, Leads orders (K n) k x ∧ beginning k x = held n := by
    obtain ⟨x, leads⟩ := exists_leads orders (nonempty n) k
    exact ⟨x, leads, leads.beginning_firstDrawn.symm⟩
  have gone {n m : ℕ} (changed : held (n + 1) ≠ held n) (later : n < m) : held m ≠ held n := by
    intro same
    obtain ⟨x, leads, begins⟩ := leader n
    obtain ⟨y, leads', begins'⟩ := leader m
    have inside : y ∈ K (n + 1) := shrinking (Nat.succ_le_of_lt later) leads'.1
    have still : Leads orders (K (n + 1)) k y :=
      (leads.of_beginning_eq (shrinking (Nat.le_succ n) inside) (begins'.trans (same.trans begins.symm))).mono
        (shrinking (Nat.le_succ n)) inside
    exact changed (still.beginning_firstDrawn.trans (begins'.trans same))
  let C : Set ℕ := {n | held (n + 1) ≠ held n}
  have injective : InjOn held C := by
    intro n changed m changed' same
    rcases lt_trichotomy n m with less | equal | less
    · exact absurd same.symm (gone changed less)
    · exact equal
    · exact absurd same (gone changed' less)
  have finite : C.Finite := Set.Finite.of_finite_image (Set.toFinite _) injective
  obtain ⟨last, isLast⟩ := finite.bddAbove
  have new : held (last + 1) ∉ held '' C := by
    rintro ⟨n, changed, same⟩
    exact gone changed (Nat.lt_succ_of_le (isLast changed)) same.symm
  calc C.encard + 1 = (held '' C).encard + 1 := by rw [injective.encard_image]
    _ = (insert (held (last + 1)) (held '' C)).encard := (encard_insert_of_notMem new).symm
    _ ≤ {v | orders ∈ visits K k v}.encard := by
      refine encard_le_encard (insert_subset ?_ ?_)
      · obtain ⟨x, leads, begins⟩ := leader (last + 1)
        exact ⟨last + 1, x, leads, begins⟩
      · rintro _ ⟨n, _, rfl⟩
        obtain ⟨x, leads, begins⟩ := leader n
        exact ⟨n, x, leads, begins⟩

/-- **The price with coins.**  When the possible answers are tried in random orders, the first `m` answers
together change at most `∏ i < m, H (a i) - 1` times on average, where question `i` has `a i` possible
answers and `H` is the harmonic number. -/
theorem average_changes_le {K : ℕ → Set (∀ q, A q)} (shrinking : Antitone K)
    (nonempty : ∀ n, (K n).Nonempty) (m : ℕ) :
    ∫⁻ orders, ({n | beginning m (firstDrawn orders (K (n + 1))) ≠
        beginning m (firstDrawn orders (K n))}.encard : ℝ≥0∞) ∂randomOrders A ≤
      ∏ i ∈ Finset.range m, harmonicSum (Fintype.card (A i)) - 1 := by
  classical
  refine ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top ?_
  calc _ = ∫⁻ orders, (({n | beginning m (firstDrawn orders (K (n + 1))) ≠
          beginning m (firstDrawn orders (K n))}.encard : ℝ≥0∞) + 1) ∂randomOrders A := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ orders, ∑ v, (visits K m v).indicator 1 orders ∂randomOrders A := by
        refine lintegral_mono fun orders => ?_
        have count : (({v | orders ∈ visits K m v} : Set _).encard : ℝ≥0∞) =
            ∑ v, (visits K m v).indicator 1 orders := by
          rw [← ENNReal.tsum_set_one, tsum_subtype {v | orders ∈ visits K m v} fun _ => (1 : ℝ≥0∞),
            tsum_fintype]
          rfl
        rw [← count]
        have := ENat.toENNReal_le.mpr (encard_changes_add_one_le shrinking nonempty orders m)
        rwa [ENat.toENNReal_add, ENat.toENNReal_one] at this
    _ = ∑ v, randomOrders A (visits K m v) := by
        rw [lintegral_finsetSum _ fun v _ =>
          measurable_one.indicator (visits_belowLevel K m v).measurableSet]
        exact Finset.sum_congr rfl fun v _ =>
          lintegral_indicator_one (visits_belowLevel K m v).measurableSet
    _ ≤ _ := sum_visits_le shrinking m

end Views

end Mettapedia.Logic.WorldModel.DefiniteViews
