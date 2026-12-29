module

public import Mettapedia.Logic.WorldModel.DefiniteViews.RandomOrder
public import Mathlib.MeasureTheory.Integral.Average

/-!
# The exact price with coins

* `randomOrderAgent`: the agent of `RandomOrder` as an agent with coins.  For every outcome it settles on
  a view that is coherent so far (`settles_randomOrder`).
* `RandomAgent.single`: read single answers off an agent that answers questions in groups.
* `exists_source_for_coins`: every agent with coins that never contradicts what it was told meets a source,
  fixed in advance, that makes it change its answers to the first `m` questions at least `H N - 1` times on
  average, where `N` is the number of ways to answer them that the first laws leave.
* `exact_price_with_coins` (W. Maass 1991): this is exact.  For `m` yes/no questions the price drops from `2 ^ m - 1` to
  `H (2 ^ m) - 1`, less than `m`.  The agent that attains it has to know `m`; what one agent can do for all
  numbers of questions at once is the subject of `LinearPrice`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uW uL uA uV uO

variable {World : Type uW} {Law : Type uL}

/-- How often an agent with coins changes its answers to the first `m` questions, on average. -/
noncomputable def averageChanges {A : ℕ → Type uA} (R : RandomAgent.{uL, uA, uO} Law A) (m : ℕ)
    (L : ℕ → Law) : ℝ≥0∞ :=
  ∫⁻ outcome, ({n | beginning m (run (R.agent outcome) L (n + 1)) ≠
    beginning m (run (R.agent outcome) L n)}.encard : ℝ≥0∞) ∂R.coins

/-- How often an agent with coins changes its answer to question `q`, on average. -/
noncomputable def averagePrice {A : ℕ → Type uA} (R : RandomAgent.{uL, uA, uO} Law A) (q : ℕ)
    (L : ℕ → Law) : ℝ≥0∞ :=
  ∫⁻ outcome, (price (run (R.agent outcome) L) q : ℝ≥0∞) ∂R.coins

/-- An event about two answers given after two histories. -/
theorem RandomAgent.measurableSet_ne {A : ℕ → Type uA} (R : RandomAgent.{uL, uA, uO} Law A) (laws laws' : List Law)
    (q : ℕ) [Countable (A q)] : MeasurableSet {outcome | R.agent outcome laws q ≠ R.agent outcome laws' q} := by
  have parts : {outcome | R.agent outcome laws q = R.agent outcome laws' q} =
      ⋃ y, {outcome | R.agent outcome laws q = y} ∩ {outcome | R.agent outcome laws' q = y} := by
    ext outcome
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun same => ⟨_, same, rfl⟩, fun ⟨_, here, there⟩ => here.trans there.symm⟩
  refine MeasurableSet.compl (s := {outcome | R.agent outcome laws q = R.agent outcome laws' q}) ?_
  rw [parts]
  exact MeasurableSet.iUnion fun y => (R.measurable _ _ _).inter (R.measurable _ _ _)

/-- The price of one answer, counted stage by stage. -/
theorem price_eq_tsum {A : ℕ → Type uA} (r : ℕ → ∀ q, A q) (q : ℕ) :
    (price r q : ℝ≥0∞) = ∑' n, {n | r (n + 1) q ≠ r n q}.indicator 1 n := by
  rw [price, ← ENNReal.tsum_set_one, tsum_subtype {n | r (n + 1) q ≠ r n q} fun _ => (1 : ℝ≥0∞)]
  rfl

theorem RandomAgent.measurable_price {A : ℕ → Type uA} (R : RandomAgent.{uL, uA, uO} Law A) (L : ℕ → Law) (q : ℕ)
    [Countable (A q)] : Measurable fun outcome => (price (run (R.agent outcome) L) q : ℝ≥0∞) := by
  simp only [price_eq_tsum]
  exact Measurable.tsum fun n =>
    measurable_one.indicator (R.measurableSet_ne (history L (n + 1)) (history L n) q)

/-- The average price is the sum of the probabilities of a change. -/
theorem averagePrice_eq_tsum {A : ℕ → Type uA} (R : RandomAgent.{uL, uA, uO} Law A) (q : ℕ) (L : ℕ → Law)
    [Countable (A q)] : averagePrice R q L =
      ∑' n, R.coins {outcome | run (R.agent outcome) L (n + 1) q ≠ run (R.agent outcome) L n q} := by
  have measurable (n : ℕ) := R.measurableSet_ne (history L (n + 1)) (history L n) q
  calc averagePrice R q L
      = ∫⁻ outcome, ∑' n, {outcome | run (R.agent outcome) L (n + 1) q ≠
          run (R.agent outcome) L n q}.indicator 1 outcome ∂R.coins :=
        lintegral_congr fun outcome => price_eq_tsum _ q
    _ = ∑' n, ∫⁻ outcome, {outcome | run (R.agent outcome) L (n + 1) q ≠
          run (R.agent outcome) L n q}.indicator 1 outcome ∂R.coins :=
        lintegral_tsum fun n => (measurable_one.indicator (measurable n)).aemeasurable
    _ = _ := tsum_congr fun n => lintegral_indicator_one (measurable n)

section Agent

variable {A : ℕ → Type uA} [∀ q, Fintype (A q)] [∀ q, Nonempty (A q)]
  (Sat : World → Law → Prop) (ask : World → ∀ q, A q)

/-- What the agent answers to question `q` depends on the orders of the levels up to `q`. -/
theorem firstDrawn_belowLevel (K : Set (∀ q, A q)) (q : ℕ) (y : A q) :
    BelowLevel (q + 1) {orders : Orders A | firstDrawn orders K q = y} := by
  intro o o' same member
  by_cases nonempty : K.Nonempty
  · obtain ⟨x, leads⟩ := exists_leads o nonempty (q + 1)
    have leads' : Leads o' K (q + 1) x := ⟨leads.1, fun j less z inside near => by
      rw [← same j less]
      exact leads.2 j less z inside near⟩
    have here := congrFun leads.beginning_firstDrawn ⟨q, Nat.lt_succ_self q⟩
    have there := congrFun leads'.beginning_firstDrawn ⟨q, Nat.lt_succ_self q⟩
    exact (there.trans here.symm).trans member
  · change firstDrawn o' K q = y
    rw [← show firstDrawn o K q = y from member, firstDrawn, firstDrawn, dite_eq_right nonempty,
      dite_eq_right nonempty]

/-- **The agent that tries the possible answers in random orders.** -/
noncomputable def randomOrderAgent : RandomAgent Law A where
  Outcome := Orders A
  coins := randomOrders A
  agent orders laws := firstDrawn orders (ask '' possible Sat laws)
  measurable _ q y := (firstDrawn_belowLevel _ q y).measurableSet

variable {Sat ask} {L : ℕ → Law}

/-- For every outcome the agent settles, on a view that is coherent so far. -/
theorem settles_randomOrder (soFar : SatisfiableSoFar Sat L) (orders : Orders A) :
    ∃ v, Settles (run ((randomOrderAgent Sat ask).agent orders) L) v ∧ CoherentSoFar Sat ask L v := by
  let K (n : ℕ) : Set (∀ q, A q) := ask '' possible Sat (history L n)
  have shrinking : Antitone K := fun _ _ le => image_mono (possible_anti L le)
  have nonempty (n : ℕ) : (K n).Nonempty := (soFar n).image ask
  have finite (q : ℕ) : price (fun n => firstDrawn orders (K n)) q ≠ ⊤ := by
    have few := encard_changes_add_one_le shrinking nonempty orders (q + 1)
    refine ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr (Set.toFinite {v | orders ∈ visits K (q + 1) v}))
      (le_trans (encard_le_encard ?_) (le_self_add.trans few))
    intro n changed same
    exact changed (congrFun same ⟨q, Nat.lt_succ_self q⟩)
  obtain ⟨v, settles⟩ := exists_settles_of_price_ne_top finite
  refine ⟨v, settles, fun n k => ?_⟩
  have all : ∀ᶠ m in atTop, ∀ q ∈ Finset.range k, firstDrawn orders (K m) q = v q :=
    (Filter.eventually_all_finset _).mpr fun q _ => settles q
  obtain ⟨m, later, agrees⟩ := ((eventually_ge_atTop n).and all).exists
  obtain ⟨_, ⟨⟨w, member, rfl⟩, leads⟩⟩ := exists_leads orders (nonempty m) k
  refine ⟨w, possible_anti L later member, fun q less => ?_⟩
  have lead : Leads orders (K m) k (ask w) := ⟨⟨w, member, rfl⟩, leads⟩
  have here := congrFun lead.beginning_firstDrawn ⟨q, less⟩
  exact here.symm.trans (agrees q (Finset.mem_range.mpr less))

/-- Its average price for the first `m` questions. -/
theorem averageChanges_randomOrder_le (soFar : SatisfiableSoFar Sat L) (m : ℕ) :
    averageChanges (randomOrderAgent Sat ask) m L ≤
      ∏ i ∈ Finset.range m, harmonicSum (Fintype.card (A i)) - 1 :=
  average_changes_le (K := fun n => ask '' possible Sat (history L n))
    (fun _ _ le => image_mono (possible_anti L le)) (fun n => (soFar n).image ask) m

end Agent

/-! ## Questions in groups -/

section Groups

variable (size : ℕ → ℕ)

/-- The first question of group `j`, when the groups have the given sizes. -/
def firstOf (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, size i

theorem firstOf_succ (j : ℕ) : firstOf size (j + 1) = firstOf size j + size j :=
  Finset.sum_range_succ _ _

variable {size} (positive : ∀ j, 0 < size j)

include positive in
theorem le_firstOf (j : ℕ) : j ≤ firstOf size j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have := positive j
    rw [firstOf_succ]
    omega

include positive in
theorem exists_group (q : ℕ) : ∃ j, q < firstOf size (j + 1) := ⟨q, le_firstOf positive (q + 1)⟩

/-- The group of question `q`. -/
def groupOf (q : ℕ) : ℕ := Nat.find (exists_group positive q)

theorem firstOf_groupOf_le (q : ℕ) : firstOf size (groupOf positive q) ≤ q := by
  cases group : groupOf positive q with
  | zero => exact Nat.zero_le _
  | succ j =>
    have := Nat.find_min (exists_group positive q) (show j < groupOf positive q by omega)
    omega

theorem lt_firstOf_groupOf (q : ℕ) : q < firstOf size (groupOf positive q + 1) :=
  Nat.find_spec (exists_group positive q)

theorem groupOf_le (q : ℕ) : groupOf positive q ≤ q :=
  Nat.find_min' _ (le_firstOf positive (q + 1))

/-- The position of question `q` in its group. -/
def positionOf (q : ℕ) : Fin (size (groupOf positive q)) :=
  ⟨q - firstOf size (groupOf positive q), by
    have := firstOf_groupOf_le positive q
    have := lt_firstOf_groupOf positive q
    rw [firstOf_succ] at this
    omega⟩

variable {B : Type uA}

/-- Ask all questions of a group at once. -/
def askGroups (size : ℕ → ℕ) (ask : World → ℕ → B) (w : World) (j : ℕ) : Fin (size j) → B :=
  fun i => ask w (firstOf size j + i)

/-- Read single answers off the answers to groups. -/
def single (v : ∀ j, Fin (size j) → B) (q : ℕ) : B := v (groupOf positive q) (positionOf positive q)

theorem single_askGroups (ask : World → ℕ → B) (w : World) :
    single positive (askGroups size ask w) = ask w := by
  funext q
  have := firstOf_groupOf_le positive q
  simp only [single, askGroups, positionOf]
  congr 1
  omega

/-- A view of the groups that is coherent so far gives a view of the single questions that is. -/
theorem CoherentSoFar.single {Sat : World → Law → Prop} {ask : World → ℕ → B} {L : ℕ → Law}
    {v : ∀ j, Fin (size j) → B} (coherent : CoherentSoFar Sat (askGroups size ask) L v) :
    CoherentSoFar Sat ask L (single positive v) := fun n k => by
  obtain ⟨w, member, agrees⟩ := coherent n k
  refine ⟨w, member, fun q less => ?_⟩
  rw [← single_askGroups positive ask w]
  exact congrFun (agrees _ ((groupOf_le positive q).trans_lt less)) _

theorem Settles.single {r : ℕ → ∀ j, Fin (size j) → B} {v : ∀ j, Fin (size j) → B} (settles : Settles r v) :
    Settles (fun n => single positive (r n)) (single positive v) := fun q =>
  (settles (groupOf positive q)).mono fun _ same => congrFun same (positionOf positive q)

variable [Finite B]

/-- **Read single answers off an agent that answers group by group.** -/
noncomputable def RandomAgent.single (R : RandomAgent.{uL, uA, uO} Law fun j => Fin (size j) → B) :
    RandomAgent.{uL, uA, uO} Law fun _ => B where
  Outcome := R.Outcome
  coins := R.coins
  agent outcome laws := DefiniteViews.single positive (R.agent outcome laws)
  measurable laws q y := by
    have parts : {outcome | DefiniteViews.single positive (R.agent outcome laws) q = y} =
        ⋃ g ∈ {g : Fin (size (groupOf positive q)) → B | g (positionOf positive q) = y},
          {outcome | R.agent outcome laws (groupOf positive q) = g} := by
      ext outcome
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop, DefiniteViews.single]
      exact ⟨fun same => ⟨_, same, rfl⟩, by rintro ⟨g, same, equal⟩; rw [equal]; exact same⟩
    rw [parts]
    exact MeasurableSet.biUnion (Set.to_countable _) fun g _ => R.measurable laws _ g

/-- A single answer changes only when the answers to its group change. -/
theorem averagePrice_single_le (R : RandomAgent.{uL, uA, uO} Law fun j => Fin (size j) → B) (q : ℕ)
    (L : ℕ → Law) : averagePrice (R.single positive) q L ≤ averagePrice R (groupOf positive q) L :=
  lintegral_mono fun _ => ENat.toENNReal_le.mpr
    (encard_le_encard fun _ changed same => changed (congrFun same (positionOf positive q)))

theorem groupOf_lt {q j : ℕ} (less : q < firstOf size j) : groupOf positive q < j := by
  cases j with
  | zero => exact absurd less (Nat.not_lt_zero q)
  | succ j => exact Nat.lt_succ_of_le (Nat.find_min' _ less)

/-- The answers to the first groups change when one of the single answers in them changes. -/
theorem averageChanges_single_le (R : RandomAgent.{uL, uA, uO} Law fun j => Fin (size j) → B) (j : ℕ)
    (L : ℕ → Law) : averageChanges (R.single positive) (firstOf size j) L ≤ averageChanges R j L := by
  refine lintegral_mono fun outcome => ENat.toENNReal_le.mpr (encard_le_encard fun n changed same => ?_)
  exact changed (funext fun q => congrFun (congrFun same ⟨groupOf positive q, groupOf_lt positive q.isLt⟩)
    (positionOf positive q))

end Groups

/-! ## The price with coins cannot be lowered -/

section Guess

variable {V : Type uV} [Fintype V]

/-- **A guess at the next element of a random order.**  Let a guess depend only on the first `n` elements of
the order and never name one of them.  Then it names the next element with probability `1 / (N - n)`. -/
theorem probability_guess {n : ℕ} (less : n < Fintype.card V) (guess : Numberings V → V)
    (depends : ∀ o o' : Numberings V, (∀ i : Fin (Fintype.card V), (i : ℕ) < n → o.symm i = o'.symm i) →
      guess o = guess o')
    (fresh : ∀ (o : Numberings V) (i : Fin (Fintype.card V)), (i : ℕ) < n → guess o ≠ o.symm i) :
    uniformOrder V {o | guess o = o.symm ⟨n, less⟩} = ((Fintype.card V - n : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let next : Fin (Fintype.card V) := ⟨n, less⟩
  -- every later place is as likely to be the guessed one
  have same (j : Fin (Fintype.card V)) (late : next ≤ j) :
      uniformOrder V {o | guess o = o.symm j} = uniformOrder V {o | guess o = o.symm next} := by
    rw [uniformOrder, uniformOn_univ, uniformOn_univ]
    congr 1
    have image : (fun o : Numberings V => o.trans (Equiv.swap next j)) '' {o | guess o = o.symm j} =
        {o | guess o = o.symm next} := by
      have keep (o : Numberings V) : guess (o.trans (Equiv.swap next j)) = guess o :=
        depends _ _ fun i early => by
          have here : i ≠ next := fun equal => by simp [equal, next] at early
          have there : i ≠ j := fun equal => by
            have : n ≤ (j : ℕ) := late
            rw [equal] at early
            omega
          simp [Equiv.swap_apply_of_ne_of_ne here there]
      ext o
      constructor
      · rintro ⟨o', hit, rfl⟩
        change guess (o'.trans (Equiv.swap next j)) = _
        rw [keep, show guess o' = o'.symm j from hit]
        simp
      · intro hit
        refine ⟨o.trans (Equiv.swap next j), ?_, ?_⟩
        · change guess (o.trans (Equiv.swap next j)) = _
          rw [keep, show guess o = o.symm next from hit]
          simp
        · ext v
          simp
    have injective : Function.Injective fun o : Numberings V => o.trans (Equiv.swap next j) :=
      fun first second equal => by
        ext v
        have := congrArg (fun e : Numberings V => Equiv.swap next j (e v)) equal
        simpa using congrArg Fin.val this
    rw [← image, Measure.count_injective_image injective]
  have cover : (⋃ j ∈ Finset.Ici next, {o : Numberings V | guess o = o.symm j}) = univ := by
    refine eq_univ_of_forall fun o => ?_
    refine mem_biUnion (x := o (guess o)) (Finset.mem_coe.mpr (Finset.mem_Ici.mpr ?_)) (o.symm_apply_apply _).symm
    by_contra early
    exact fresh o (o (guess o)) (not_le.mp early) (o.symm_apply_apply _).symm
  have disjoint : ((Finset.Ici next : Finset _) : Set (Fin (Fintype.card V))).PairwiseDisjoint
      fun j => {o : Numberings V | guess o = o.symm j} := by
    intro j _ j' _ different
    exact Set.disjoint_left.mpr fun o hit hit' =>
      different (o.symm.injective ((show guess o = o.symm j from hit).symm.trans hit'))
  have total : ((Fintype.card V - n : ℕ) : ℝ≥0∞) * uniformOrder V {o | guess o = o.symm next} = 1 := by
    rw [← measure_univ (μ := uniformOrder V), ← cover,
      measure_biUnion_finset disjoint fun _ _ => MeasurableSet.of_discrete,
      Finset.sum_congr rfl fun j member => same j (Finset.mem_Ici.mp member), Finset.sum_const,
      nsmul_eq_mul, Fin.card_Ici]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at total)

/-- `1/N + 1/(N-1) + … + 1/2 = H N - 1`. -/
theorem sum_inv_add_one (N : ℕ) (positive : 0 < N) :
    ∑ n ∈ Finset.range (N - 1), ((N - n : ℕ) : ℝ≥0∞)⁻¹ + 1 = harmonicSum N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  rw [harmonicSum, Finset.sum_range_succ', Nat.succ_sub_one, ← Finset.sum_range_reflect]
  congr 1
  · refine Finset.sum_congr rfl fun i member => ?_
    have := Finset.mem_range.mp member
    congr 2
    omega
  · simp

end Guess

section LowerBound

variable {A : ℕ → Type uA} {Sat : World → Law → Prop} {ask : World → ∀ q, A q} {m : ℕ}

/-- Almost surely the answers of the agent to the first `m` questions do not contradict what it was
told. -/
def NeverContradicts (Sat : World → Law → Prop) (ask : World → ∀ q, A q) (m : ℕ)
    (R : RandomAgent.{uL, uA, uO} Law A) : Prop :=
  ∀ laws, (possible Sat laws).Nonempty → ∀ᵐ outcome ∂R.coins,
    ∃ w ∈ possible Sat laws, beginning m (ask w) = beginning m (R.agent outcome laws)

variable {V : Type uV} [Fintype V]

/-- First tell some laws; then exclude the members of a finite set one after the other, all but the
last. -/
def eliminate (before : List Law) (exclude : V → Law) (nothing : Law) (order : Numberings V) (n : ℕ) : Law :=
  if early : n < before.length then before[n] else
    if less : n - before.length + 1 < Fintype.card V then
      exclude (order.symm ⟨n - before.length, Nat.lt_of_succ_lt less⟩) else nothing

/-- The stages from `start` on at which the first `m` answers change. -/
def laterChanges (r : ℕ → ∀ q, A q) (m start : ℕ) : Set ℕ :=
  {n | start ≤ n ∧ beginning m (r (n + 1)) ≠ beginning m (r n)}

/-- **With coins there is still a price.**  Let the laws told first leave just the ways in a finite set to
answer the first `m` questions, and let the laws be able to exclude each of them.  Then every agent with
coins that never contradicts what it was told meets a satisfiable source, fixed in advance, which begins
with these laws and makes the agent change its answers to the first `m` questions at least `H N - 1` times
on average afterwards, where `N` is the number of ways left. -/
theorem exists_source_for_coins (R : RandomAgent.{uL, uA, uO} Law A) (honest : NeverContradicts Sat ask m R)
    [Nonempty V] (way : V → ∀ i : Fin m, A i) (injective : Function.Injective way) (before : List Law)
    (occurs : ∀ p, ∃ w ∈ possible Sat before, beginning m (ask w) = way p)
    (only : ∀ w ∈ possible Sat before, ∃ p, beginning m (ask w) = way p)
    (exclude : V → Law) (excludes : ∀ w p, Sat w (exclude p) ↔ beginning m (ask w) ≠ way p)
    (nothing : Law) (idle : ∀ w, Sat w nothing) :
    ∃ L : ℕ → Law, Satisfiable Sat L ∧ history L before.length = before ∧
      harmonicSum (Fintype.card V) ≤
        ∫⁻ outcome, ((laterChanges (run (R.agent outcome) L) m before.length).encard : ℝ≥0∞) ∂R.coins + 1 := by
  classical
  let N : ℕ := Fintype.card V
  let b : ℕ := before.length
  have positive : 0 < N := Fintype.card_pos
  let source (order : Numberings V) : ℕ → Law := eliminate before exclude nothing order
  have begins (order : Numberings V) : history (source order) b = before := by
    refine List.ext_getElem (by simp [b]) fun i here there => ?_
    simp only [history, List.getElem_map, List.getElem_range]
    exact dite_eq_left there
  have tells (order : Numberings V) (n : ℕ) (less : n + 1 < N) :
      source order (b + n) = exclude (order.symm ⟨n, Nat.lt_of_succ_lt less⟩) := by
    have shift : b + n - before.length = n := Nat.add_sub_cancel_left _ _
    simp only [source, eliminate, shift]
    rw [dite_eq_right (show ¬ b + n < before.length from Nat.not_lt.mpr (Nat.le_add_right _ _)), dite_eq_left less]
  have satisfiable (order : Numberings V) : Satisfiable Sat (source order) := by
    obtain ⟨w, member, same⟩ := occurs (order.symm ⟨N - 1, by omega⟩)
    refine ⟨w, fun n => ?_⟩
    rcases Nat.lt_or_ge n b with early | late
    · rw [← begins order] at member
      exact mem_possible_history.mp member n early
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le late
      by_cases less : n + 1 < N
      · rw [tells order n less, excludes, same]
        intro equal
        have := congrArg Fin.val (order.symm.injective (injective equal))
        simp only at this
        omega
      · have shift : b + n - before.length = n := Nat.add_sub_cancel_left _ _
        change Sat w (eliminate before exclude nothing order (b + n))
        rw [eliminate, dite_eq_right (show ¬ b + n < before.length from
          Nat.not_lt.mpr (Nat.le_add_right _ _)), dite_eq_right (by rw [shift]; exact less)]
        exact idle w
  let held (outcome : R.Outcome) (order : Numberings V) (n : ℕ) : ∀ i : Fin m, A i :=
    beginning m (run (R.agent outcome) (source order) (b + n))
  let Honest (outcome : R.Outcome) : Prop := ∀ order n, ∃ w ∈ possible Sat (history (source order) (b + n)),
    beginning m (ask w) = held outcome order n
  have honestly : ∀ᵐ outcome ∂R.coins, Honest outcome :=
    ae_all_iff.mpr fun order => ae_all_iff.mpr fun n => honest _ ((satisfiable order).soFar _)
  have fresh {outcome : R.Outcome} (good : Honest outcome) (order : Numberings V) (n i : ℕ) (early : i < n)
      (less : i + 1 < N) : held outcome order n ≠ way (order.symm ⟨i, Nat.lt_of_succ_lt less⟩) := by
    obtain ⟨w, member, same⟩ := good order n
    have := mem_possible_history.mp member (b + i) (by omega)
    rw [tells order i less, excludes] at this
    exact fun equal => this (same.trans equal)
  -- the held answers are one of the ways
  let decode : (∀ i : Fin m, A i) → V := Function.invFun way
  have decoded {outcome : R.Outcome} (good : Honest outcome) (order : Numberings V) (n : ℕ) :
      way (decode (held outcome order n)) = held outcome order n := by
    obtain ⟨w, member, same⟩ := good order n
    have told : w ∈ possible Sat (history (source order) b) :=
      possible_anti (source order) (Nat.le_add_right b n) member
    obtain ⟨p, equal⟩ := only w (by rwa [begins order] at told)
    exact Function.invFun_eq (f := way) ⟨p, equal.symm.trans same⟩
  let hit (n : ℕ) (order : Numberings V) : Set R.Outcome :=
    {outcome | ∃ less : n + 1 < N, held outcome order n = way (order.symm ⟨n, Nat.lt_of_succ_lt less⟩)}
  have measurable (n : ℕ) (order : Numberings V) : MeasurableSet (hit n order) := by
    by_cases less : n + 1 < N
    · have : hit n order = ⋂ i : Fin m, {outcome | R.agent outcome (history (source order) (b + n)) i =
          way (order.symm ⟨n, Nat.lt_of_succ_lt less⟩) i} := by
        ext outcome
        simp only [mem_iInter]
        exact ⟨fun ⟨_, equal⟩ => funext_iff.mp equal, fun equal => ⟨less, funext_iff.mpr equal⟩⟩
      rw [this]
      exact MeasurableSet.iInter fun i => R.measurable _ _ _
    · rw [show hit n order = ∅ from eq_empty_of_forall_notMem fun _ ⟨there, _⟩ => less there]
      exact MeasurableSet.empty
  -- on average over the orders each stage hits the present answers with probability `1 / (N - n)`
  have chance (n : ℕ) (less : n + 1 < N) :
      ∫⁻ order, R.coins (hit n order) ∂uniformOrder V = ((N - n : ℕ) : ℝ≥0∞)⁻¹ := by
    calc ∫⁻ order, R.coins (hit n order) ∂uniformOrder V
        = ∑ order, R.coins (hit n order) * uniformOrder V {order} := lintegral_fintype _
      _ = ∑ order, ∫⁻ outcome, (hit n order).indicator 1 outcome * uniformOrder V {order} ∂R.coins := by
          refine Finset.sum_congr rfl fun order _ => ?_
          rw [lintegral_mul_const _ (measurable_one.indicator (measurable n order)),
            lintegral_indicator_one (measurable n order)]
      _ = ∫⁻ outcome, ∑ order, (hit n order).indicator 1 outcome * uniformOrder V {order} ∂R.coins :=
          (lintegral_finsetSum _ fun order _ =>
            (measurable_one.indicator (measurable n order)).mul_const _).symm
      _ = ∫⁻ _outcome, ((N - n : ℕ) : ℝ≥0∞)⁻¹ ∂R.coins := by
          refine lintegral_congr_ae (honestly.mono fun outcome good => ?_)
          have guess := probability_guess (V := V) (n := n) (Nat.lt_of_succ_lt less)
            (fun order => decode (held outcome order n))
            (fun o o' same => by
              have : history (source o) (b + n) = history (source o') (b + n) :=
                history_congr fun i early => by
                  rcases Nat.lt_or_ge i b with first | late
                  · exact (dite_eq_left first).trans (dite_eq_left first).symm
                  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le late
                    rw [tells o i (by omega), tells o' i (by omega)]
                    exact congrArg exclude (same ⟨i, by omega⟩ (by simp only; omega))
              change decode (beginning m (R.agent outcome (history (source o) (b + n)))) = _
              rw [this]
              rfl)
            (fun o i early equal => fresh good o n i early (by omega) (by
              rw [← decoded good o n, equal]))
          rw [← guess, ← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_fintype]
          refine Finset.sum_congr rfl fun order _ => ?_
          congr 1
          let hits : Set (Numberings V) := {o | decode (held outcome o n) = o.symm ⟨n, Nat.lt_of_succ_lt less⟩}
          change (hit n order).indicator 1 outcome = hits.indicator 1 order
          by_cases equal : decode (held outcome order n) = order.symm ⟨n, Nat.lt_of_succ_lt less⟩
          · rw [Set.indicator_of_mem (show outcome ∈ hit n order from ⟨less, by
                rw [← decoded good order n, equal]⟩),
              Set.indicator_of_mem (show order ∈ hits from equal)]
            rfl
          · rw [Set.indicator_of_notMem (show outcome ∉ hit n order from fun ⟨_, there⟩ => equal (by
                rw [there]
                exact Function.leftInverse_invFun injective _)),
              Set.indicator_of_notMem (show order ∉ hits from equal)]
      _ = ((N - n : ℕ) : ℝ≥0∞)⁻¹ := by rw [lintegral_const, measure_univ, mul_one]
  let total (order : Numberings V) : ℝ≥0∞ := ∑ n ∈ Finset.range (N - 1), R.coins (hit n order)
  -- each hit forces a change
  have forced (order : Numberings V) : total order ≤
      ∫⁻ outcome, ((laterChanges (run (R.agent outcome) (source order)) m b).encard : ℝ≥0∞) ∂R.coins := by
    have expand : total order =
        ∫⁻ outcome, ∑ n ∈ Finset.range (N - 1), (hit n order).indicator 1 outcome ∂R.coins := by
      rw [lintegral_finsetSum _ fun n _ => measurable_one.indicator (measurable n order)]
      exact Finset.sum_congr rfl fun n _ => (lintegral_indicator_one (measurable n order)).symm
    rw [expand]
    refine lintegral_mono_ae (honestly.mono fun outcome good => ?_)
    let hits : Finset ℕ := (Finset.range (N - 1)).filter fun n => outcome ∈ hit n order
    have count : ∑ n ∈ Finset.range (N - 1), (hit n order).indicator (1 : R.Outcome → ℝ≥0∞) outcome =
        ((((b + ·) '' (hits : Set ℕ)).encard : ℕ∞) : ℝ≥0∞) := by
      rw [(add_right_injective b).encard_image, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases inside : outcome ∈ hit n order
      · simp [inside]
      · simp [inside]
    rw [count]
    refine ENat.toENNReal_le.mpr (encard_le_encard ?_)
    rintro _ ⟨n, member, rfl⟩
    obtain ⟨_, less, equal⟩ := Finset.mem_filter.mp member
    exact ⟨Nat.le_add_right b n,
      fun same => fresh good order (n + 1) n (Nat.lt_succ_self n) less (same.trans equal)⟩
  -- so some order costs at least the average
  have average : ∫⁻ order, total order ∂uniformOrder V + 1 = harmonicSum N := by
    rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete, ← sum_inv_add_one N positive]
    congr 1
    refine Finset.sum_congr rfl fun n member => chance n ?_
    have := Finset.mem_range.mp member
    omega
  have finite : ∫⁻ order, total order ∂uniformOrder V ≠ ∞ := fun infinite => by
    rw [infinite, top_add] at average
    exact harmonicSum_ne_top N average.symm
  obtain ⟨order, large⟩ := exists_lintegral_le (μ := uniformOrder V) finite
  refine ⟨source order, satisfiable order, begins order, ?_⟩
  calc harmonicSum N = ∫⁻ order, total order ∂uniformOrder V + 1 := average.symm
    _ ≤ _ := by
        gcongr
        exact large.trans (forced order)

end LowerBound

/-! ## The exact price of yes/no questions with coins -/

section Exact

/-- `H (2 ^ b) ≤ 1 + b`. -/
theorem harmonicSum_two_pow_le (b : ℕ) : harmonicSum (2 ^ b) ≤ (b + 1 : ℕ) := by
  induction b with
  | zero => simp [harmonicSum]
  | succ b ih =>
    have double : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    rw [harmonicSum, double, Finset.sum_range_add, ← harmonicSum]
    have later : ∑ i ∈ Finset.range (2 ^ b), ((2 ^ b + i + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 := by
      calc ∑ i ∈ Finset.range (2 ^ b), ((2 ^ b + i + 1 : ℕ) : ℝ≥0∞)⁻¹
          ≤ ∑ _i ∈ Finset.range (2 ^ b), ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ :=
            Finset.sum_le_sum fun i _ => ENNReal.inv_le_inv.mpr (by exact_mod_cast (by omega))
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact ENNReal.mul_inv_cancel (by exact_mod_cast (pow_pos two_pos b).ne') (ENNReal.natCast_ne_top _)
    calc harmonicSum (2 ^ b) + ∑ i ∈ Finset.range (2 ^ b), ((2 ^ b + i + 1 : ℕ) : ℝ≥0∞)⁻¹
        ≤ (b + 1 : ℕ) + 1 := add_le_add ih later
      _ = (b + 1 + 1 : ℕ) := by push_cast; ring

variable {A : ℕ → Type uA} [∀ q, Fintype (A q)] [∀ q, Nonempty (A q)]
  {Sat : World → Law → Prop} {ask : World → ∀ q, A q}

/-- The agent with random orders never contradicts what it was told. -/
theorem neverContradicts_randomOrder (m : ℕ) : NeverContradicts Sat ask m (randomOrderAgent Sat ask) := by
  refine fun laws nonempty => Eventually.of_forall fun orders => ?_
  obtain ⟨_, ⟨⟨w, member, rfl⟩, leads⟩⟩ := exists_leads orders (nonempty.image ask) m
  have lead : Leads orders (ask '' possible Sat laws) m (ask w) := ⟨⟨w, member, rfl⟩, leads⟩
  exact ⟨w, member, lead.beginning_firstDrawn.symm⟩

omit [∀ q, Fintype (A q)] [∀ q, Nonempty (A q)] in
/-- What holds for the answers to groups of questions holds for the single answers. -/
theorem NeverContradicts.single {size : ℕ → ℕ} (positive : ∀ j, 0 < size j) {B : Type uA} [Finite B]
    {ask : World → ℕ → B} {R : RandomAgent.{uL, uA, uO} Law fun j => Fin (size j) → B}
    (honest : ∀ m, NeverContradicts Sat (askGroups size ask) m R) (m : ℕ) :
    NeverContradicts Sat ask m (R.single positive) := fun laws nonempty => by
  refine (honest m laws nonempty).mono fun outcome ⟨w, member, same⟩ => ⟨w, member, funext fun q => ?_⟩
  have group := congrFun same ⟨groupOf positive q, (groupOf_le positive q).trans_lt q.isLt⟩
  change ask w q = DefiniteViews.single positive (R.agent outcome laws) q
  rw [← single_askGroups positive ask w]
  exact congrFun group (positionOf positive q)

/-- **The exact price of `m` yes/no questions with coins is `H (2 ^ m) - 1`.**  One agent with coins, which
never contradicts what it was told, changes its answers to the first `m` questions at most that often on
average, on every source; and every such agent meets a satisfiable source on which it changes them at
least that often.  Without coins the number is `2 ^ m - 1` (`exact_price_yes_no`). -/
theorem exact_price_with_coins {m : ℕ} (some_question : 0 < m) :
    (∃ R : RandomAgent.{0, 0, 0} (Exclusion fun _ => Bool) fun _ => Bool,
      NeverContradicts Exclusion.Holds id m R ∧ ∀ L, SatisfiableSoFar Exclusion.Holds L →
        averageChanges R m L ≤ harmonicSum (2 ^ m) - 1) ∧
    ∀ R : RandomAgent.{0, 0, uO} (Exclusion fun _ => Bool) fun _ => Bool,
      NeverContradicts Exclusion.Holds id m R →
        ∃ L, Satisfiable Exclusion.Holds L ∧ harmonicSum (2 ^ m) - 1 ≤ averageChanges R m L := by
  constructor
  · -- the first `m` questions form one group
    let size (j : ℕ) : ℕ := if j = 0 then m else 1
    have positive (j : ℕ) : 0 < size j := by
      by_cases zero : j = 0
      · simp only [size, zero, ite_true]
        exact some_question
      · simp [size, zero]
    refine ⟨(randomOrderAgent Exclusion.Holds (askGroups size id)).single positive,
      NeverContradicts.single positive (ask := id) neverContradicts_randomOrder m, fun L soFar => ?_⟩
    have bound := (averageChanges_single_le positive _ 1 L).trans
      (averageChanges_randomOrder_le (ask := askGroups size (id : (ℕ → Bool) → ℕ → Bool)) soFar 1)
    simpa [firstOf, size] using bound
  · intro R honest
    obtain ⟨L, satisfiable, _, forced⟩ := exists_source_for_coins (ask := id) R honest
      (id : (Fin m → Bool) → Fin m → Bool) Function.injective_id []
      (fun p => ⟨fun q => if less : q < m then p ⟨q, less⟩ else false, by simp [mem_possible],
        funext fun i => by simp [beginning]⟩)
      (fun w _ => ⟨_, rfl⟩) (fun p => Exclusion.first p) (fun _ _ => Iff.rfl) Exclusion.nothing fun _ => trivial
    refine ⟨L, satisfiable, tsub_le_iff_right.mpr ?_⟩
    have fewer (outcome : R.Outcome) : laterChanges (run (R.agent outcome) L) m 0 ⊆
        {n | beginning m (run (R.agent outcome) L (n + 1)) ≠ beginning m (run (R.agent outcome) L n)} :=
      fun _ changed => changed.2
    refine le_trans (by simpa using forced) (add_le_add_left (lintegral_mono fun outcome =>
      ENat.toENNReal_le.mpr (encard_le_encard (fewer outcome))) 1)

/-- It is less than the number of questions: `H (2 ^ m) - 1 ≤ m`. -/
theorem price_with_coins_le (m : ℕ) : harmonicSum (2 ^ m) - 1 ≤ m := by
  rw [tsub_le_iff_right]
  exact_mod_cast harmonicSum_two_pow_le m

end Exact

end Mettapedia.Logic.WorldModel.DefiniteViews
