module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Opponents
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Agents with coins, and the price of a surprise

An agent with coins is a probability space of agents (`RandomAgent`).  The source is fixed before the
coins are tossed: the world does not look at them.  (Against an opponent who sees the answers coins gain
nothing, because the opponent of `Opponents` serves for all agents at once.)

* `priorAgent`: draw worlds independently from a prior and always hold the first one that is still
  possible.
* `prior_settles`, `prior_price` (K. Podnieks 1975, for lists of functions): let the prior give positive
  probability to the worlds that satisfy all laws of the source.  Then the agent settles almost surely on one of these worlds, and it changes its
  view, as a whole, at most `log (1 / probability of the lawful worlds)` times on average.  The price is
  the logarithm of how surprising the truth is.  Nothing is assumed about the kind of laws or about the
  number of possible answers: a recurrence law is as good as any other.
* `exists_agent_of_enumeration`: without coins, holding the first possible world of a list costs at most
  its position in the list (identification by enumeration, Gold 1967).

This does not contradict `no_agent_for_recurrence`: there the source is chosen after the agent, and a
prior gives probability zero to the lawful worlds of all but few of these sources.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory
open scoped ENNReal

universe uW uL uA uO

variable {World : Type uW} {Law : Type uL} {A : ℕ → Type uA}

/-- **An agent with coins**: a probability space of agents.  What it answers after a given history is a
random variable.  A source for it is fixed before the outcome is drawn. -/
structure RandomAgent (Law : Type uL) (A : ℕ → Type uA) where
  Outcome : Type uO
  [space : MeasurableSpace Outcome]
  coins : Measure Outcome
  [probability : IsProbabilityMeasure coins]
  agent : Outcome → Agent Law A
  measurable : ∀ laws q y, MeasurableSet {outcome | agent outcome laws q = y}

attribute [instance] RandomAgent.space RandomAgent.probability

/-- The stages at which some answer changes. -/
def changes (r : ℕ → ∀ q, A q) : Set ℕ := {n | r (n + 1) ≠ r n}

/-- A question changes its answer no more often than the whole view changes. -/
theorem price_le_encard_changes (r : ℕ → ∀ q, A q) (q : ℕ) : price r q ≤ (changes r).encard :=
  encard_le_encard fun _ changed same => changed (congrFun same q)

/-- The average number of elements of a random set of stages is the sum of their probabilities. -/
theorem lintegral_encard_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {S : Ω → Set ℕ} {E : ℕ → Set Ω}
    (measurable : ∀ n, MeasurableSet (E n)) (inside : ∀ ω, S ω ⊆ {n | ω ∈ E n}) :
    ∫⁻ ω, ((S ω).encard : ℝ≥0∞) ∂μ ≤ ∑' n, μ (E n) := by
  have count (ω : Ω) : (({n | ω ∈ E n} : Set ℕ).encard : ℝ≥0∞) = ∑' n, (E n).indicator 1 ω := by
    rw [← ENNReal.tsum_set_one, tsum_subtype {n | ω ∈ E n} fun _ => (1 : ℝ≥0∞)]
    rfl
  calc ∫⁻ ω, ((S ω).encard : ℝ≥0∞) ∂μ ≤ ∫⁻ ω, ∑' n, (E n).indicator 1 ω ∂μ :=
        lintegral_mono fun ω => by
          rw [← count]
          exact ENat.toENNReal_le.mpr (encard_le_encard (inside ω))
    _ = ∑' n, ∫⁻ ω, (E n).indicator 1 ω ∂μ :=
        lintegral_tsum fun n => (measurable_one.indicator (measurable n)).aemeasurable
    _ = ∑' n, μ (E n) := by simp [measurable]

/-! ## Holding the first sample that is still possible -/

section Prior

variable (Sat : World → Law → Prop) (ask : World → ∀ q, A q)

/-- The position of the first sample that lies in `S`. -/
noncomputable def firstIn (S : Set World) (samples : ℕ → World) : ℕ := sInf {i | samples i ∈ S}

/-- Hold the first sampled world that is still possible, and give its answers. -/
noncomputable def holdFirst (samples : ℕ → World) : Agent Law A := fun laws =>
  ask (samples (firstIn (possible Sat laws) samples))

variable {Sat ask}

/-- When the held world survives, it stays the held world. -/
theorem firstIn_eq {S : Set World} {samples : ℕ → World} {i : ℕ} (inside : samples i ∈ S)
    (first : ∀ j < i, samples j ∉ S) : firstIn S samples = i :=
  le_antisymm (Nat.sInf_le inside) (by
    by_contra less
    exact first _ (not_le.mp less) (Nat.sInf_mem (s := {i | samples i ∈ S}) ⟨i, inside⟩))

/-- **Identification by enumeration** (Gold).  Take any list of worlds.  One agent settles on every
source, of laws of any kind, that some world of the list satisfies, and it changes its view at most as
many times as there are worlds before that one. -/
theorem exists_agent_of_enumeration (Sat : World → Law → Prop) (ask : World → ∀ q, A q)
    (worlds : ℕ → World) :
    ∃ agent : Agent Law A, ∀ (L : ℕ → Law) (i : ℕ), (∀ n, Sat (worlds i) (L n)) →
      ∃ v, Settles (run agent L) v ∧ Coherent Sat ask L v ∧ (changes (run agent L)).encard ≤ i := by
  refine ⟨holdFirst Sat ask worlds, fun L i lawful => ?_⟩
  let position (n : ℕ) : ℕ := firstIn (possible Sat (history L n)) worlds
  have member (n : ℕ) : worlds i ∈ possible Sat (history L n) :=
    mem_possible_history.mpr fun j _ => lawful j
  have held (n : ℕ) : worlds (position n) ∈ possible Sat (history L n) :=
    Nat.sInf_mem (s := {j | worlds j ∈ possible Sat (history L n)}) ⟨i, member n⟩
  have mono : Monotone position := fun n m le => Nat.sInf_le (possible_anti L le (held m))
  have below (n : ℕ) : position n ≤ i := Nat.sInf_le (member n)
  have few : (changes (run (holdFirst Sat ask worlds) L)).encard ≤ i := by
    refine (encard_le_encard (t := {n | position (n + 1) ≠ position n}) fun n changed same => ?_).trans
      (encard_changes_le mono below)
    apply changed
    change ask (worlds (position (n + 1))) = ask (worlds (position n))
    rw [same]
  obtain ⟨k, final⟩ := eventually_eq_of_price_ne_top (A := fun _ => ℕ) (r := fun n _ => position n) (q := 0)
    (ne_top_of_le_ne_top (ENat.natCast_ne_top i) (encard_changes_le mono below))
  refine ⟨ask (worlds k), fun q => final.mono fun n same => ?_, ⟨worlds k, fun n => ?_, rfl⟩, few⟩
  · change ask (worlds (position n)) q = _
    rw [same]
  · obtain ⟨m, same, late⟩ := (final.and (eventually_gt_atTop n)).exists
    exact mem_possible_history.mp (same ▸ held m) n late

variable [MeasurableSpace World] (prior : Measure World) [IsProbabilityMeasure prior]

theorem measurableSet_possible (measurable : ∀ law, MeasurableSet {w | Sat w law}) (laws : List Law) :
    MeasurableSet (possible Sat laws) := by
  induction laws with
  | nil => simp [possible, TheoryModel.models, lowerPolar]
  | cons law laws ih =>
    have : possible Sat (law :: laws) = {w | Sat w law} ∩ possible Sat laws := by
      ext w
      simp [mem_possible]
    rw [this]
    exact (measurable law).inter ih

/-- The samples whose first member of `S` lies even in `T`. -/
def keeps (S T : Set World) : Set (ℕ → World) := {samples | ∃ i, (∀ j < i, samples j ∉ S) ∧ samples i ∈ T}

theorem measurableSet_keeps {S T : Set World} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    MeasurableSet (keeps S T) := by
  have : keeps S T = ⋃ i, (⋂ j ∈ Finset.range i, (fun samples : ℕ → World => samples j) ⁻¹' Sᶜ) ∩
      (fun samples : ℕ → World => samples i) ⁻¹' T := by
    ext samples
    simp [keeps]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    (Finset.measurableSet_biInter _ fun j _ => measurable_pi_apply j hS.compl).inter
      (measurable_pi_apply i hT)

/-- **Rejection sampling**: the first sample in `S` is distributed as the prior restricted to `S`. -/
theorem prior_keeps {S T : Set World} (hS : MeasurableSet S) (hT : MeasurableSet T) (sub : T ⊆ S) :
    Measure.infinitePi (fun _ : ℕ => prior) (keeps S T) = prior T / prior S := by
  classical
  let box (i : ℕ) : Set (ℕ → World) :=
    Set.pi (Finset.range (i + 1)) fun j => if j = i then T else Sᶜ
  have boxes : keeps S T = ⋃ i, box i := by
    ext samples
    simp only [keeps, mem_ofPred_eq, mem_iUnion, box, Set.mem_pi, Finset.coe_range, mem_Iio]
    refine exists_congr fun i => ⟨fun ⟨before, here⟩ j less => ?_, fun all => ⟨fun j less => ?_, ?_⟩⟩
    · by_cases same : j = i
      · rw [ite_eq_left same, same]
        exact here
      · rw [ite_eq_right same]
        exact before j (by omega)
    · have := all j (by omega)
      rwa [ite_eq_right (by omega : ¬ j = i)] at this
    · simpa using all i (Nat.lt_succ_self i)
  have disjoint : Pairwise (Function.onFun Disjoint box) := by
    have apart {i j : ℕ} (less : i < j) : Disjoint (box i) (box j) := by
      refine Set.disjoint_left.mpr fun samples here there => ?_
      have inside : samples i ∈ T := by
        simpa using here i (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self i)))
      have outside : samples i ∈ if i = j then T else Sᶜ :=
        there i (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      rw [ite_eq_right (by omega : ¬ i = j)] at outside
      exact outside (sub inside)
    intro i j different
    rcases Nat.lt_or_gt_of_ne different with less | less
    · exact apart less
    · exact (apart less).symm
  have measurable (i : ℕ) : MeasurableSet (box i) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun j _ => by
      split
      · exact hT
      · exact hS.compl
  have value (i : ℕ) : Measure.infinitePi (fun _ : ℕ => prior) (box i) =
      (1 - prior S) ^ i * prior T := by
    rw [Measure.infinitePi_pi _ fun j _ => by
      split
      · exact hT
      · exact hS.compl, Finset.prod_range_succ]
    congr 1
    · rw [Finset.prod_congr rfl fun j member => by
        rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp member)), prob_compl_eq_one_sub hS]]
      simp
    · simp
  rw [boxes, measure_iUnion disjoint measurable, tsum_congr value, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, mul_comm]
  rfl

/-- The sum of the relative losses of a shrinking probability is at most its logarithmic decrease. -/
theorem sum_one_sub_div_le {p : ℕ → ℝ≥0∞} (one : p 0 = 1) (anti : Antitone p) {c : ℝ≥0∞} (positive : c ≠ 0)
    (above : ∀ n, c ≤ p n) : ∑' n, (1 - p (n + 1) / p n) ≤ ENNReal.ofReal (Real.log (1 / c.toReal)) := by
  have finite (n : ℕ) : p n ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (one ▸ anti (Nat.zero_le n))
  have real (n : ℕ) : 0 < (p n).toReal :=
    ENNReal.toReal_pos (fun zero => positive (nonpos_iff_eq_zero.mp (zero ▸ above n))) (finite n)
  have cReal : 0 < c.toReal := ENNReal.toReal_pos positive (ne_top_of_le_ne_top (finite 0) (above 0))
  refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
  have step (n : ℕ) : 1 - p (n + 1) / p n =
      ENNReal.ofReal (1 - (p (n + 1)).toReal / (p n).toReal) := by
    rw [ENNReal.ofReal_sub _ (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (real n), ENNReal.ofReal_toReal (finite _), ENNReal.ofReal_toReal (finite _)]
  have small (n : ℕ) : 0 ≤ 1 - (p (n + 1)).toReal / (p n).toReal := by
    rw [sub_nonneg, div_le_one (real n)]
    exact ENNReal.toReal_mono (finite n) (anti (Nat.le_succ n))
  have log_step (n : ℕ) : 1 - (p (n + 1)).toReal / (p n).toReal ≤
      Real.log (p n).toReal - Real.log (p (n + 1)).toReal := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos (real n) (real (n + 1)))
    rwa [inv_div, Real.log_div (real n).ne' (real (n + 1)).ne'] at this
  calc ∑ n ∈ Finset.range m, (1 - p (n + 1) / p n)
      = ENNReal.ofReal (∑ n ∈ Finset.range m, (1 - (p (n + 1)).toReal / (p n).toReal)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun n _ => small n]
        exact Finset.sum_congr rfl fun n _ => step n
    _ ≤ ENNReal.ofReal (∑ n ∈ Finset.range m, (Real.log (p n).toReal - Real.log (p (n + 1)).toReal)) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ => log_step n)
    _ = ENNReal.ofReal (Real.log (p 0).toReal - Real.log (p m).toReal) := by
        rw [Finset.sum_range_sub']
    _ ≤ ENNReal.ofReal (Real.log (1 / c.toReal)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one, ENNReal.toReal_one, Real.log_one, one_div, Real.log_inv, zero_sub, neg_le_neg_iff]
        exact Real.log_le_log cReal (ENNReal.toReal_mono (finite m) (above m))

variable {prior} {L : ℕ → Law}

omit [MeasurableSpace World] in
/-- What the first sample does while it survives. -/
theorem firstIn_of_keeps {S T : Set World} (sub : T ⊆ S) {samples : ℕ → World} (kept : samples ∈ keeps S T) :
    firstIn T samples = firstIn S samples ∧ samples (firstIn S samples) ∈ T := by
  obtain ⟨i, before, here⟩ := kept
  have old := firstIn_eq (sub here) before
  have new := firstIn_eq here fun j less inside => before j less (sub inside)
  rw [old, new]
  exact ⟨rfl, here⟩

/-- The probabilities of losing the held world, summed over all stages. -/
theorem sum_prior_losses_le (measurable : ∀ law, MeasurableSet {w | Sat w law})
    (positive : prior {w | ∀ i, Sat w (L i)} ≠ 0) :
    ∑' n, Measure.infinitePi (fun _ : ℕ => prior)
        (keeps (possible Sat (history L n)) (possible Sat (history L (n + 1))))ᶜ ≤
      ENNReal.ofReal (Real.log (1 / (prior {w | ∀ i, Sat w (L i)}).toReal)) := by
  let p (n : ℕ) : ℝ≥0∞ := prior (possible Sat (history L n))
  have hP (n : ℕ) : MeasurableSet (possible Sat (history L n)) := measurableSet_possible measurable _
  have above (n : ℕ) : prior {w | ∀ i, Sat w (L i)} ≤ p n :=
    measure_mono fun w all => mem_possible_history.mpr fun i _ => all i
  have start : p 0 = 1 := by
    have : possible Sat (history L 0) = univ := eq_univ_of_forall fun w => mem_possible_history.mpr (by simp)
    change prior (possible Sat (history L 0)) = 1
    rw [this]
    exact measure_univ
  refine le_trans (tsum_le_tsum fun n => ?_)
    (sum_one_sub_div_le start (fun n m le => measure_mono (possible_anti L le)) positive above)
  rw [prob_compl_eq_one_sub (measurableSet_keeps (hP n) (hP (n + 1))),
    prior_keeps prior (hP n) (hP (n + 1)) (possible_anti L (Nat.le_succ n))]

/-- **An agent with a prior settles on the truth, whatever the kind of the laws.**  Let the worlds that
satisfy all laws of the source have positive prior probability.  Then almost surely the agent that holds
the first possible sample holds, from some stage on, one world for ever, and that world satisfies all
laws. -/
theorem prior_settles (measurable : ∀ law, MeasurableSet {w | Sat w law})
    (positive : prior {w | ∀ i, Sat w (L i)} ≠ 0) :
    ∀ᵐ samples ∂Measure.infinitePi (fun _ : ℕ => prior),
      ∃ w, (∀ i, Sat w (L i)) ∧ ∀ᶠ n in atTop, run (holdFirst Sat ask samples) L n = ask w := by
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sum_prior_losses_le (Sat := Sat) measurable positive)
  filter_upwards [ae_eventually_notMem finite] with samples eventually
  obtain ⟨start, kept⟩ := eventually_atTop.mp eventually
  have keep (n : ℕ) (late : start ≤ n) := firstIn_of_keeps (possible_anti L (Nat.le_succ n))
    (not_not.mp (kept n late))
  have constant (n : ℕ) (late : start ≤ n) : firstIn (possible Sat (history L n)) samples =
      firstIn (possible Sat (history L start)) samples := by
    induction n, late using Nat.le_induction with
    | base => rfl
    | succ n late ih => exact (keep n late).1.trans ih
  refine ⟨samples (firstIn (possible Sat (history L start)) samples), fun i => ?_,
    eventually_atTop.mpr ⟨start, fun n late => ?_⟩⟩
  · have := (keep (max start i) (le_max_left _ _)).2
    rw [constant _ (le_max_left _ _)] at this
    exact mem_possible_history.mp this i (by omega)
  · change ask (samples (firstIn (possible Sat (history L n)) samples)) = _
    rw [constant n late]

/-- **The price of a surprise.**  On average the agent that holds the first possible sample changes its
whole view at most `log (1 / prior probability of the lawful worlds)` times. -/
theorem prior_price (measurable : ∀ law, MeasurableSet {w | Sat w law})
    (positive : prior {w | ∀ i, Sat w (L i)} ≠ 0) :
    ∫⁻ samples, ((changes (run (holdFirst Sat ask samples) L)).encard : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => prior) ≤
      ENNReal.ofReal (Real.log (1 / (prior {w | ∀ i, Sat w (L i)}).toReal)) := by
  refine (lintegral_encard_le _
    (E := fun n => (keeps (possible Sat (history L n)) (possible Sat (history L (n + 1))))ᶜ)
    (fun n => (measurableSet_keeps (measurableSet_possible measurable _)
      (measurableSet_possible measurable _)).compl) fun samples n changed => ?_).trans
    (sum_prior_losses_le measurable positive)
  intro kept
  apply changed
  change ask (samples (firstIn (possible Sat (history L (n + 1))) samples)) =
    ask (samples (firstIn (possible Sat (history L n)) samples))
  rw [(firstIn_of_keeps (possible_anti L (Nat.le_succ n)) kept).1]

end Prior

end Mettapedia.Logic.WorldModel.DefiniteViews
