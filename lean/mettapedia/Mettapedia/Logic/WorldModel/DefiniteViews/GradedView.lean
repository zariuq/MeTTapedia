module

public import Mettapedia.Logic.WorldModel.DefiniteViews.LinearPrice

/-!
# A graded view settles against every source

An agent need not choose.  It can give a probability to every way of answering the first questions
(`GradedView`), and move these probabilities as laws are told.  This takes no coins: the graded view is a
function of what was told.  So a source that reacts to it is a source like any other.

* `RandomAgent.graded`: the graded view that an agent with coins has before the coins are tossed.
* `sum_abs_graded_le`: along every source, all changes of the probability of one answer add up to at most the
  average price of this answer for the agent with coins.
* `budgetBelief`: one graded agent for all questions.  It gives probability zero to whatever the laws exclude
  (`budgetBelief_possible`).  Along every source that is satisfiable so far, the changes of the probability of
  an answer to question `q` add up to at most `2 (q + 1) ℓ (ℓ + 1)` (`sum_abs_budgetBelief_le`), so all
  probabilities converge (`exists_tendsto_budgetBelief`).
* `sum_abs_budgetBelief_partner_le`: in particular when each law is chosen after looking at the belief.

Compare a definite view: a source that reacts can force `2 ^ m - 1` changes of the first `m` answers
(`exists_opponent`), with coins or without.  And compare conditional probabilities: they can swing between
nearly zero and nearly one for ever (`credence_swings`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory
open scoped ENNReal Topology

universe uW uL uA uO

variable {World : Type uW} {Law : Type uL} {A : ℕ → Type uA} [∀ q, Fintype (A q)]

/-- **A graded view** gives a probability to every way of answering the first `m` questions, for all `m`
consistently. -/
structure GradedView (A : ℕ → Type uA) [∀ q, Fintype (A q)] where
  probability : ∀ {m : ℕ}, (∀ i : Fin m, A i) → ℝ
  nonneg : ∀ {m : ℕ} (p : ∀ i : Fin m, A i), 0 ≤ probability p
  total : ∀ p : ∀ i : Fin 0, A i, probability p = 1
  consistent : ∀ {m : ℕ} (u : ∀ i : Fin m, A i), ∑ v ∈ extensions u, probability v = probability u

open Classical in
/-- The probability of one answer to question `q`. -/
noncomputable def GradedView.answer (g : GradedView A) (q : ℕ) (y : A q) : ℝ :=
  ∑ p : ∀ i : Fin (q + 1), A i with p (Fin.last q) = y, g.probability p

/-- An agent that gives a graded view after every finite history. -/
abbrev GradedAgent (Law : Type uL) (A : ℕ → Type uA) [∀ q, Fintype (A q)] := List Law → GradedView A

/-! ## The graded view of an agent with coins -/

namespace RandomAgent

variable (R : RandomAgent.{uL, uA, uO} Law A)

omit [∀ q, Fintype (A q)] in
theorem measurableSet_beginning (laws : List Law) {m : ℕ} (p : ∀ i : Fin m, A i) :
    MeasurableSet {outcome | beginning m (R.agent outcome laws) = p} := by
  have : {outcome | beginning m (R.agent outcome laws) = p} =
      ⋂ i : Fin m, {outcome | R.agent outcome laws i = p i} := by
    ext outcome
    simp only [mem_iInter, mem_ofPred_eq]
    exact funext_iff
  rw [this]
  exact MeasurableSet.iInter fun i => R.measurable laws i (p i)

/-- **The graded view before the coins are tossed**: how likely the agent is to give these answers. -/
noncomputable def graded : GradedAgent Law A := fun laws =>
  { probability := fun p => R.coins.real {outcome | beginning _ (R.agent outcome laws) = p}
    nonneg := fun _ => measureReal_nonneg
    total := fun p => by
      have : {outcome | beginning 0 (R.agent outcome laws) = p} = univ :=
        eq_univ_of_forall fun _ => funext fun i => i.elim0
      rw [this]
      exact probReal_univ
    consistent := fun {m} u => by
      rw [← measureReal_biUnion_finset (fun v _ v' _ different => Set.disjoint_left.mpr fun outcome here there =>
        different ((show beginning (m + 1) (R.agent outcome laws) = v from here).symm.trans there))
        fun v _ => R.measurableSet_beginning laws v]
      congr 1
      ext outcome
      simp only [mem_iUnion, mem_extensions, mem_ofPred_eq, exists_prop]
      exact ⟨by rintro ⟨v, rfl, rfl⟩; rfl,
        fun begins => ⟨beginning (m + 1) (R.agent outcome laws), begins, rfl⟩⟩ }

theorem graded_answer (laws : List Law) (q : ℕ) (y : A q) :
    (R.graded laws).answer q y = R.coins.real {outcome | R.agent outcome laws q = y} := by
  classical
  unfold GradedView.answer graded
  rw [← measureReal_biUnion_finset (fun v _ v' _ different => Set.disjoint_left.mpr fun outcome here there =>
    different ((show beginning (q + 1) (R.agent outcome laws) = v from here).symm.trans there))
    fun v _ => R.measurableSet_beginning laws v]
  congr 1
  ext outcome
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, exists_prop]
  exact ⟨by rintro ⟨v, equal, rfl⟩; exact equal, fun equal => ⟨_, equal, rfl⟩⟩

end RandomAgent

/-- Two events that differ only inside a third one have probabilities that differ at most by its
probability. -/
theorem abs_measureReal_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S T D : Set Ω} (forth : S ⊆ T ∪ D) (back : T ⊆ S ∪ D) : |μ.real S - μ.real T| ≤ μ.real D := by
  have up := (measureReal_mono (μ := μ) forth).trans (measureReal_union_le T D)
  have down := (measureReal_mono (μ := μ) back).trans (measureReal_union_le S D)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **The changes of a probability add up to at most the average price** of the answer for the agent with
coins, along every source. -/
theorem sum_abs_graded_le (R : RandomAgent.{uL, uA, uO} Law A) {L : ℕ → Law} {q bound : ℕ}
    (cheap : averagePrice R q L ≤ bound) (y : A q) (N : ℕ) :
    ∑ n ∈ Finset.range N, |(R.graded (history L (n + 1))).answer q y - (R.graded (history L n)).answer q y| ≤
      bound := by
  let changed (n : ℕ) : Set R.Outcome :=
    {outcome | run (R.agent outcome) L (n + 1) q ≠ run (R.agent outcome) L n q}
  have step (n : ℕ) : |(R.graded (history L (n + 1))).answer q y - (R.graded (history L n)).answer q y| ≤
      R.coins.real (changed n) := by
    rw [R.graded_answer, R.graded_answer]
    refine abs_measureReal_sub_le (fun outcome here => ?_) fun outcome here => ?_
    · by_cases same : run (R.agent outcome) L (n + 1) q = run (R.agent outcome) L n q
      · exact Or.inl (same.symm.trans here)
      · exact Or.inr same
    · by_cases same : run (R.agent outcome) L (n + 1) q = run (R.agent outcome) L n q
      · exact Or.inl (same.trans here)
      · exact Or.inr same
  refine (Finset.sum_le_sum fun n _ => step n).trans ?_
  have finite (n : ℕ) : R.coins (changed n) ≠ ∞ := measure_ne_top _ _
  have total : ∑ n ∈ Finset.range N, R.coins (changed n) ≤ bound := by
    refine (sum_le_tsum _).trans ?_
    rw [← averagePrice_eq_tsum]
    exact cheap
  have real : ∑ n ∈ Finset.range N, R.coins.real (changed n) =
      (∑ n ∈ Finset.range N, R.coins (changed n)).toReal :=
    (ENNReal.toReal_sum fun n _ => finite n).symm
  rw [real]
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) (by rwa [ENNReal.ofReal_natCast])

/-- What an agent with coins almost surely does not say has probability zero. -/
theorem graded_eq_zero {Sat : World → Law → Prop} {ask : World → ∀ q, A q} {m : ℕ}
    {R : RandomAgent.{uL, uA, uO} Law A} (honest : NeverContradicts Sat ask m R) {laws : List Law}
    (nonempty : (possible Sat laws).Nonempty) {p : ∀ i : Fin m, A i}
    (excluded : ¬ ∃ w ∈ possible Sat laws, beginning m (ask w) = p) : (R.graded laws).probability p = 0 := by
  have null : ∀ᵐ outcome ∂R.coins, ¬ beginning m (R.agent outcome laws) = p :=
    (honest laws nonempty).mono fun outcome ⟨w, member, same⟩ equal => excluded ⟨w, member, same.trans equal⟩
  have zero : R.coins {outcome | beginning m (R.agent outcome laws) = p} = 0 := by
    have := mem_ae_iff.mp null
    simpa only [Set.compl_ofPred, not_not] using this
  change (R.coins {outcome | beginning m (R.agent outcome laws) = p}).toReal = 0
  rw [zero, ENNReal.toReal_zero]

/-- When the changes of a sequence of reals add up to a bounded amount, it converges. -/
theorem exists_tendsto_of_sum_abs_le {x : ℕ → ℝ} {bound : ℝ}
    (small : ∀ N, ∑ n ∈ Finset.range N, |x (n + 1) - x n| ≤ bound) : ∃ limit, Tendsto x atTop (𝓝 limit) := by
  have summable : Summable fun n => dist (x n) (x (n + 1)) := by
    refine summable_of_sum_range_le (c := bound) (fun _ => dist_nonneg) fun N => ?_
    simpa only [Real.dist_eq, abs_sub_comm] using small N
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist summable)

/-- **One graded agent for all questions and all sources**: what `budgetAgent` believes before it tosses its
coins. -/
noncomputable def budgetBelief (Sat : World → Law → Prop) (ask : World → ℕ → Bool) :
    GradedAgent Law fun _ => Bool := (budgetAgent Sat ask).graded

/-- It gives probability zero to whatever the laws told so far exclude. -/
theorem budgetBelief_possible {Sat : World → Law → Prop} {ask : World → ℕ → Bool} {laws : List Law}
    (nonempty : (possible Sat laws).Nonempty) {m : ℕ} {p : Fin m → Bool}
    (positive : (budgetBelief Sat ask laws).probability p ≠ 0) :
    ∃ w ∈ possible Sat laws, beginning m (ask w) = p := by
  by_contra excluded
  exact positive (graded_eq_zero (neverContradicts_budgetAgent Sat ask m) nonempty excluded)

/-- **It moves little, along every source.**  Whatever decides what is told next, the changes of the
probability of an answer to question `q` add up to at most `2 (q + 1) ℓ (ℓ + 1)`, where `ℓ` is the logarithm of
`q + 2` to the base two, rounded down. -/
theorem sum_abs_budgetBelief_le {Sat : World → Law → Prop} {ask : World → ℕ → Bool} {L : ℕ → Law}
    (soFar : SatisfiableSoFar Sat L) (q : ℕ) (y : Bool) (N : ℕ) :
    ∑ n ∈ Finset.range N, |(budgetBelief Sat ask (history L (n + 1))).answer q y -
        (budgetBelief Sat ask (history L n)).answer q y| ≤
      (2 * (q + 1) * (Nat.log 2 (q + 2) * (Nat.log 2 (q + 2) + 1)) : ℕ) :=
  sum_abs_graded_le _ (averagePrice_budgetAgent_le soFar q) y N

/-- So the probability of every answer converges. -/
theorem exists_tendsto_budgetBelief {Sat : World → Law → Prop} {ask : World → ℕ → Bool} {L : ℕ → Law}
    (soFar : SatisfiableSoFar Sat L) (q : ℕ) (y : Bool) :
    ∃ limit, Tendsto (fun n => (budgetBelief Sat ask (history L n)).answer q y) atTop (𝓝 limit) :=
  exists_tendsto_of_sum_abs_le (sum_abs_budgetBelief_le soFar q y)

/-- **Also against a partner who looks at the belief** before choosing the next law: the source that arises is
one of those above. -/
theorem sum_abs_budgetBelief_partner_le {Sat : World → Law → Prop} {ask : World → ℕ → Bool}
    (partner : List Law → GradedView (fun _ => Bool) → Law) (L : ℕ → Law)
    (reacts : L = sourceOf fun laws => partner laws (budgetBelief Sat ask laws))
    (soFar : SatisfiableSoFar Sat L) (q : ℕ) (y : Bool) (N : ℕ) :
    ∑ n ∈ Finset.range N, |(budgetBelief Sat ask (history L (n + 1))).answer q y -
        (budgetBelief Sat ask (history L n)).answer q y| ≤
      (2 * (q + 1) * (Nat.log 2 (q + 2) * (Nat.log 2 (q + 2) + 1)) : ℕ) := by
  subst reacts
  exact sum_abs_budgetBelief_le soFar q y N

end Mettapedia.Logic.WorldModel.DefiniteViews
