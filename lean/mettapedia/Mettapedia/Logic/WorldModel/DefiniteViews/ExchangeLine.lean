module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Tradeoff
public import Mettapedia.Logic.WorldModel.DefiniteViews.Anonymity

/-!
# One answer against two: every exchange on the line is possible

`Tradeoff` proves `V₁ + 2 V₂ ≥ 3` for every agent with coins, where `V₁` is the average number of changes of the first
yes/no answer and `V₂` that of the pair of the first two, each on the source that is worst for the agent.  Here are
agents for every point of the line `V₁ + 2 V₂ = 3` between the two best values.

* Who tries the first answers in a hidden order, and behind each of them the second ones, reaches `V₁ = 1/2` and
  `V₂ = 5/4` (`averageChanges_randomOrder_le`).
* Who tries the four pairs in one hidden order reaches `V₁ = 5/6` and `V₂ = 13/12` (`pairAgent`,
  `averageChanges_first_pairAgent_le`).
* A lot between the two gives every point between (`exchange_line`).  This lot need not be hidden: each of the two
  agents keeps its bounds on every source.  Only the orders have to be hidden.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

universe uW uL uA uP uK uT uO

/-! ## A lot between two agents -/

section Mix

theorem measurableEmbedding_inl {X Y : Type uO} [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ measurable => measurableSet_inl_image.mpr measurable⟩

theorem measurableEmbedding_inr {X Y : Type uO} [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ measurable => measurableSet_inr_image.mpr measurable⟩

variable {Law : Type uL} {A : ℕ → Type uA}

/-- Draw a lot at the start: with probability `a` be the first agent, otherwise the second one. -/
noncomputable def RandomAgent.mix (a : ℝ≥0) (small : a ≤ 1) (R R' : RandomAgent.{uL, uA, uO} Law A) :
    RandomAgent.{uL, uA, uO} Law A where
  Outcome := R.Outcome ⊕ R'.Outcome
  coins := (a : ℝ≥0∞) • R.coins.map (Sum.inl : _ → R.Outcome ⊕ R'.Outcome) +
    ((1 - a : ℝ≥0) : ℝ≥0∞) • R'.coins.map (Sum.inr : _ → R.Outcome ⊕ R'.Outcome)
  probability := ⟨by
    have one : R.coins.map (Sum.inl : _ → R.Outcome ⊕ R'.Outcome) univ = 1 := by
      rw [Measure.map_apply measurable_inl MeasurableSet.univ]; simp
    have two : R'.coins.map (Sum.inr : _ → R.Outcome ⊕ R'.Outcome) univ = 1 := by
      rw [Measure.map_apply measurable_inr MeasurableSet.univ]; simp
    rw [add_apply, smul_apply, smul_apply, one, two, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact_mod_cast add_tsub_cancel_of_le small⟩
  agent := Sum.elim R.agent R'.agent
  measurable laws q y := by
    refine measurableSet_sum_iff.mpr ⟨?_, ?_⟩
    · exact R.measurable laws q y
    · exact R'.measurable laws q y

theorem averageChanges_mix (a : ℝ≥0) (small : a ≤ 1) (R R' : RandomAgent.{uL, uA, uO} Law A) (m : ℕ) (L : ℕ → Law) :
    averageChanges (R.mix a small R') m L = a * averageChanges R m L + (1 - a : ℝ≥0) * averageChanges R' m L := by
  change ∫⁻ outcome, _ ∂((a : ℝ≥0∞) • R.coins.map (Sum.inl : _ → R.Outcome ⊕ R'.Outcome) +
    ((1 - a : ℝ≥0) : ℝ≥0∞) • R'.coins.map (Sum.inr : _ → R.Outcome ⊕ R'.Outcome)) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, measurableEmbedding_inl.lintegral_map,
    measurableEmbedding_inr.lintegral_map]
  rfl

theorem NeverContradicts.mix {World : Type uW} {Sat : World → Law → Prop} {ask : World → ∀ q, A q} {m : ℕ}
    {R R' : RandomAgent.{uL, uA, uO} Law A} (honest : NeverContradicts Sat ask m R)
    (honest' : NeverContradicts Sat ask m R') (a : ℝ≥0) (small : a ≤ 1) :
    NeverContradicts Sat ask m (R.mix a small R') := by
  intro laws nonempty
  refine ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · exact measurableEmbedding_inl.ae_map_iff.mpr (honest laws nonempty)
  · exact measurableEmbedding_inr.ae_map_iff.mpr (honest' laws nonempty)

end Mix

/-! ## The first two pictures at the head -/

section Heads

variable {α : Type uP} [Fintype α] [Nonempty α]

/-- The first member of a set in a hidden order. -/
noncomputable def head (order : Numberings α) (S : Finset α) : α := leader (fun _ => 0) (fun _ => ()) order S

theorem head_mem {order : Numberings α} {S : Finset α} (some : S.Nonempty) : head order S ∈ S := (leader_spec some).1

theorem head_keeps {order : Numberings α} {S S' : Finset α} (sub : S' ⊆ S) (still : head order S ∈ S') :
    head order S' = head order S :=
  leader_eq still fun q inside => (leader_spec ⟨_, sub still⟩).2 q (sub inside)

/-- **What is lost and what comes next are independent.**  If a set shrinks, each pair of a member that is lost and one
that is left stands at the two heads with the same probability. -/
theorem probability_two_heads {S S' : Finset α} (sub : S' ⊆ S) {x y : α} (hx : x ∈ S) (out : x ∉ S') (hy : y ∈ S') :
    uniformOrder α {order | head order S = x ∧ head order S' = y} = (S.card : ℝ≥0∞)⁻¹ * (S'.card : ℝ≥0∞)⁻¹ := by
  classical
  have first : uniformOrder α {order | head order S = x} = (S.card : ℝ≥0∞)⁻¹ := by
    rw [← probability_first hx]
    congr 1
    ext order
    have compare (p q : α) : rank (fun _ : Unit => 0) (fun _ => ()) order p ≤ rank (fun _ => 0) (fun _ => ()) order q ↔
        order p ≤ order q := by
      simp [rank, Prod.Lex.le_iff]
    constructor
    · intro equal q member
      have least := (leader_spec (place := fun _ => 0) (cls := fun _ : α => ()) (order := order) ⟨x, hx⟩).2 q member
      rw [show leader (fun _ => 0) (fun _ => ()) order S = x from equal] at least
      exact (compare _ _).mp least
    · exact fun least => leader_eq hx fun q member => (compare _ _).mpr (least q member)
  have equal (z : α) (hz : z ∈ S') : uniformOrder α {order | head order S = x ∧ head order S' = z} =
      uniformOrder α {order | head order S = x ∧ head order S' = y} := by
    have back := (measurePreserving_uniformOrder (tradeOrder y z)).measure_preimage
      (s := {order | head order S = x ∧ head order S' = z}) MeasurableSet.of_discrete.nullMeasurableSet
    rw [← back]
    congr 1
    ext order
    have one : head (tradeOrder y z order) S = exchange y z (head order S) :=
      leader_tradeOrder rfl (sub hy) (sub hz)
    have two : head (tradeOrder y z order) S' = exchange y z (head order S') := leader_tradeOrder rfl hy hz
    simp only [mem_preimage, mem_ofPred_eq, one, two]
    have fixed : exchange y z x = x := exchange_of_ne (fun h => out (h ▸ hy)) fun h => out (h ▸ hz)
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by rw [← exchange_exchange y z (head order S), h, fixed],
        by rw [← exchange_exchange y z (head order S'), h', exchange_right]⟩
    · rintro ⟨h, h'⟩
      exact ⟨by rw [h, fixed], by rw [h', exchange_left]⟩
  have some : S'.Nonempty := ⟨y, hy⟩
  have positive : (S'.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr some).ne'
  let T (z : α) : Set (Numberings α) := {order | head order S = x ∧ head order S' = z}
  have apart : (S' : Set α).PairwiseDisjoint T := fun a _ b _ differ => Set.disjoint_left.mpr fun order h h' =>
    differ (h.2.symm.trans h'.2)
  have whole : ⋃ z ∈ S', T z = {order | head order S = x} := by
    ext order
    simp only [mem_iUnion, T, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, head_mem some, h, rfl⟩⟩
  have total : (S'.card : ℝ≥0∞) * uniformOrder α {order | head order S = x ∧ head order S' = y} = (S.card : ℝ≥0∞)⁻¹ := by
    rw [← first, ← whole, measure_biUnion_finset apart fun _ _ => MeasurableSet.of_discrete,
      Finset.sum_congr rfl fun z hz => equal z hz, Finset.sum_const, nsmul_eq_mul]
  rw [← total, mul_comm (S'.card : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel positive (ENNReal.natCast_ne_top _), mul_one]

end Heads

/-! ## Four pairs in one hidden order -/

section Pairs

/-- How many pairs of a set begin with this answer. -/
def beginningWith (b : Bool) (S : Finset Pair) : ℕ := (S.filter fun p => p 0 = b).card

theorem beginningWith_le (b : Bool) (S : Finset Pair) : beginningWith b S ≤ 2 := by
  refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans (le_of_eq ?_)
  cases b <;> decide

theorem beginningWith_add (S : Finset Pair) : beginningWith false S + beginningWith true S = S.card := by
  rw [beginningWith, beginningWith, ← Finset.card_union_of_disjoint, ← Finset.filter_or, Finset.filter_true_of_mem]
  · intro p _
    cases p 0 <;> simp
  · exact Finset.disjoint_filter.mpr fun p _ no yes => by simp [no] at yes

/-- What the first answer may still cost when `a` pairs with one first answer are left, and `b` with the other. -/
noncomputable def firstWorth (a b : ℕ) : ℝ :=
  if a = 0 ∨ b = 0 then 0 else if a = 1 ∧ b = 1 then 1 / 2 else if a = 2 ∧ b = 2 then 5 / 6 else 2 / 3

theorem firstWorth_step {a b a' b' : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (la : a' ≤ a) (lb : b' ≤ b) (some : 0 < a' + b') :
    (((a - a' : ℕ) * b' + (b - b' : ℕ) * a' : ℕ) : ℝ) * (((a + b : ℕ) : ℝ)⁻¹ * ((a' + b' : ℕ) : ℝ)⁻¹) + firstWorth a' b' ≤
      firstWorth a b := by
  interval_cases a <;> interval_cases b <;> interval_cases a' <;> interval_cases b' <;>
    first
      | omega
      | norm_num [firstWorth]

variable {S S' : Finset Pair}

/-- The chance that the first answer changes when a set of pairs shrinks. -/
theorem chance_first_changes (sub : S' ⊆ S) (some : S'.Nonempty) :
    uniformOrder Pair {order | head order S' 0 ≠ head order S 0} ≤
      ENNReal.ofReal ((((beginningWith false S - beginningWith false S' : ℕ) * beginningWith true S' +
        (beginningWith true S - beginningWith true S' : ℕ) * beginningWith false S' : ℕ) : ℝ) *
          ((S.card : ℝ)⁻¹ * (S'.card : ℝ)⁻¹)) := by
  classical
  let P : Finset (Pair × Pair) := ((S \ S') ×ˢ S').filter fun z => z.2 0 ≠ z.1 0
  have inside : {order | head order S' 0 ≠ head order S 0} ⊆
      ⋃ z ∈ P, {order : Numberings Pair | head order S = z.1 ∧ head order S' = z.2} := by
    intro order differ
    have lost : head order S ∉ S' := fun still => differ (by rw [head_keeps sub still])
    refine mem_biUnion (x := (head order S, head order S')) (Finset.mem_coe.mpr ?_) ⟨rfl, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨head_mem (some.mono sub), lost⟩, head_mem some⟩, differ⟩
  have each (z : Pair × Pair) (member : z ∈ P) :
      uniformOrder Pair {order | head order S = z.1 ∧ head order S' = z.2} = (S.card : ℝ≥0∞)⁻¹ * (S'.card : ℝ≥0∞)⁻¹ := by
    obtain ⟨both, _⟩ := Finset.mem_filter.mp member
    obtain ⟨one, two⟩ := Finset.mem_product.mp both
    obtain ⟨old, gone⟩ := Finset.mem_sdiff.mp one
    exact probability_two_heads sub old gone two
  have count : P.card = (beginningWith false S - beginningWith false S') * beginningWith true S' +
      (beginningWith true S - beginningWith true S') * beginningWith false S' := by
    have lost (b : Bool) : ((S \ S').filter fun p => p 0 = b).card = beginningWith b S - beginningWith b S' := by
      have apart : (S \ S').filter (fun p => p 0 = b) = S.filter (fun p => p 0 = b) \ S'.filter fun p => p 0 = b := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        tauto
      rw [apart, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ sub)]
      rfl
    have parts : P = ((S \ S').filter fun p => p 0 = false) ×ˢ (S'.filter fun p => p 0 = true) ∪
        ((S \ S').filter fun p => p 0 = true) ×ˢ (S'.filter fun p => p 0 = false) := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
      cases x 0 <;> cases y 0 <;> simp
    rw [parts, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product, lost, lost]
    · rfl
    · refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h h' => ?_
      have one := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
      have two := (Finset.mem_filter.mp (Finset.mem_product.mp h').1).2
      simp only at one two
      rw [one] at two
      exact absurd two (by decide)
  have positive (T : Finset Pair) (nonempty : T.Nonempty) : (0 : ℝ) < T.card := by
    exact_mod_cast Finset.card_pos.mpr nonempty
  calc uniformOrder Pair {order | head order S' 0 ≠ head order S 0}
      ≤ ∑ z ∈ P, uniformOrder Pair {order | head order S = z.1 ∧ head order S' = z.2} :=
        (measure_mono inside).trans (measure_biUnion_finset_le _ _)
    _ = P.card * ((S.card : ℝ≥0∞)⁻¹ * (S'.card : ℝ≥0∞)⁻¹) := by
        rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
        rw [count, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ENNReal.ofReal_inv_of_pos (positive S (some.mono sub)),
          ENNReal.ofReal_inv_of_pos (positive S' some), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- The agent that tries the four pairs of first answers in one hidden order. -/
noncomputable def pairAgent : RandomAgent.{0, 0, 0} (Exclusion fun _ => Bool) fun _ => Bool where
  Outcome := Numberings Pair
  coins := uniformOrder Pair
  agent order laws := begun (head order (remaining Exclusion.Holds (beginning (A := fun _ => Bool) 2) laws))
  measurable _ _ _ := MeasurableSet.of_discrete

variable {L : ℕ → Exclusion fun _ => Bool}

theorem beginning_pairAgent (order : Numberings Pair) (n : ℕ) :
    beginning (A := fun _ => Bool) 2 (run (pairAgent.agent order) L n) =
      head order (remaining Exclusion.Holds (beginning (A := fun _ => Bool) 2) (history L n)) := beginning_begun _

theorem neverContradicts_pairAgent : NeverContradicts Exclusion.Holds id 2 pairAgent := by
  refine fun laws nonempty => Eventually.of_forall fun order => ?_
  obtain ⟨x, still⟩ := nonempty
  have some : (remaining Exclusion.Holds (beginning (A := fun _ => Bool) 2) laws).Nonempty :=
    ⟨_, mem_remaining.mpr ⟨x, still, rfl⟩⟩
  obtain ⟨w, member, same⟩ := mem_remaining.mp (head_mem (order := order) some)
  exact ⟨w, member, same.trans (beginning_begun _).symm⟩

/-- Its first answer changes at most `5/6` times on average. -/
theorem averageChanges_first_pairAgent_le (soFar : SatisfiableSoFar Exclusion.Holds L) :
    averageChanges pairAgent 1 L ≤ ENNReal.ofReal (5 / 6) := by
  let S (n : ℕ) : Finset Pair := remaining Exclusion.Holds (beginning (A := fun _ => Bool) 2) (history L n)
  have shrink (n : ℕ) : S (n + 1) ⊆ S n := by
    change remaining _ _ (history L (n + 1)) ⊆ _
    rw [history_succ]
    exact remaining_append_subset _ _ _ _
  have some (n : ℕ) : (S n).Nonempty := by
    obtain ⟨w, still⟩ := soFar n
    exact ⟨_, mem_remaining.mpr ⟨w, still, rfl⟩⟩
  let worth (n : ℕ) : ℝ := firstWorth (beginningWith false (S n)) (beginningWith true (S n))
  let lost (n : ℕ) : ℝ := (((beginningWith false (S n) - beginningWith false (S (n + 1)) : ℕ) * beginningWith true (S (n + 1)) +
    (beginningWith true (S n) - beginningWith true (S (n + 1)) : ℕ) * beginningWith false (S (n + 1)) : ℕ) : ℝ) *
      (((S n).card : ℝ)⁻¹ * ((S (n + 1)).card : ℝ)⁻¹)
  have nonneg (n : ℕ) : 0 ≤ lost n := by positivity
  have fewer (b : Bool) (n : ℕ) : beginningWith b (S (n + 1)) ≤ beginningWith b (S n) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (shrink n))
  have step (n : ℕ) : lost n + worth (n + 1) ≤ worth n := by
    have := firstWorth_step (beginningWith_le false (S n)) (beginningWith_le true (S n)) (fewer false n) (fewer true n)
      (by rw [beginningWith_add]; exact Finset.card_pos.mpr (some _))
    rwa [beginningWith_add, beginningWith_add] at this
  have least (n : ℕ) : 0 ≤ worth n := by
    simp only [worth, firstWorth]
    split_ifs <;> norm_num
  have total (K : ℕ) : ∑ n ∈ Finset.range K, lost n + worth K ≤ worth 0 := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      linarith [step K]
  have start : worth 0 ≤ 5 / 6 := by
    simp only [worth, firstWorth]
    split_ifs <;> norm_num
  have count : averageChanges pairAgent 1 L ≤
      ∑' n, uniformOrder Pair {order | head order (S (n + 1)) 0 ≠ head order (S n) 0} := by
    refine lintegral_encard_le (uniformOrder Pair) (fun n => (MeasurableSet.of_discrete :
      MeasurableSet {order : Numberings Pair | head order (S (n + 1)) 0 ≠ head order (S n) 0})) fun order n changed => ?_
    simp only [mem_ofPred_eq] at changed ⊢
    intro same
    refine changed (funext fun i => ?_)
    have one : (i : ℕ) = 0 := by omega
    have value (n : ℕ) : run (pairAgent.agent order) L n 0 = head order (S n) 0 :=
      congrFun (beginning_pairAgent order n) 0
    change run (pairAgent.agent order) L (n + 1) i = run (pairAgent.agent order) L n i
    rw [one, value, value, same]
  refine count.trans (ENNReal.tsum_le_of_sum_range_le fun K => ?_)
  calc ∑ n ∈ Finset.range K, uniformOrder Pair {order | head order (S (n + 1)) 0 ≠ head order (S n) 0}
      ≤ ∑ n ∈ Finset.range K, ENNReal.ofReal (lost n) :=
        Finset.sum_le_sum fun n _ => chance_first_changes (shrink n) (some (n + 1))
    _ = ENNReal.ofReal (∑ n ∈ Finset.range K, lost n) := (ENNReal.ofReal_sum_of_nonneg fun n _ => nonneg n).symm
    _ ≤ ENNReal.ofReal (5 / 6) := ENNReal.ofReal_le_ofReal (by linarith [total K, least K])

/-- Its pair of answers changes at most `H 4 - 1` times on average. -/
theorem averageChanges_pairAgent_le (soFar : SatisfiableSoFar Exclusion.Holds L) :
    averageChanges pairAgent 2 L + 1 ≤ harmonicSum 4 := by
  classical
  have agent := anonymous_hiddenOrder Exclusion.Holds (beginning (A := fun _ => Bool) 2)
    (place := fun _ : Unit => 0) (Function.injective_of_subsingleton _) fun _ => ()
  have bound := agent.averageWatched_add_one_le (see := fun _ => ()) (fun _ _ _ _ _ _ _ => rfl)
    (fun laws _ => L laws.length) fun order => by rw [watched_fixed]; exact soFar
  have everything : remaining Exclusion.Holds (beginning (A := fun _ => Bool) 2) [] = Finset.univ :=
    Finset.eq_univ_of_forall fun p => mem_remaining.mpr ⟨begun p, by simp [mem_possible], beginning_begun p⟩
  have worth : classPrice (fun _ : Pair => ()) Finset.univ = harmonicSum 4 := by
    rw [classPrice, Finset.univ_unique, Finset.sum_singleton]
    simp only [Finset.filter_true]
    rfl
  rw [everything, worth] at bound
  refine le_trans (le_of_eq ?_) bound
  simp only [averageChanges, averageWatched, watched_fixed]
  congr 1
  refine lintegral_congr fun order => ?_
  congr 2
  ext n
  exact not_congr (iff_of_eq (congrArg₂ Eq (beginning_pairAgent order (n + 1)) (beginning_pairAgent order n)))

end Pairs

/-! ## The line -/

/-- **Every exchange on the line `V₁ + 2 V₂ = 3` is possible.**  For each `a` between 0 and 1 one agent with coins, which
never contradicts what it was told, changes its first answer at most `5/6 - a/3` times on average, and the pair of its
first two answers at most `13/12 + a/6` times, on every source fixed in advance. -/
theorem exchange_line (a : ℝ≥0) (small : a ≤ 1) :
    ∃ R : RandomAgent.{0, 0, 0} (Exclusion fun _ => Bool) fun _ => Bool, NeverContradicts Exclusion.Holds id 2 R ∧
      ∀ L, SatisfiableSoFar Exclusion.Holds L → averageChanges R 1 L ≤ ENNReal.ofReal (5 / 6 - a / 3) ∧
        averageChanges R 2 L ≤ ENNReal.ofReal (13 / 12 + a / 6) := by
  have le : (a : ℝ) ≤ 1 := by exact_mod_cast small
  have rest : ((1 - a : ℝ≥0) : ℝ) = 1 - a := by rw [NNReal.coe_sub small, NNReal.coe_one]
  let R : RandomAgent.{0, 0, 0} (Exclusion fun _ => Bool) fun _ => Bool := randomOrderAgent Exclusion.Holds id
  have number (x : ℝ≥0) : (x : ℝ≥0∞) = ENNReal.ofReal x := (ENNReal.ofReal_coe_nnreal).symm
  refine ⟨R.mix a small pairAgent, (neverContradicts_randomOrder 2).mix neverContradicts_pairAgent a small,
    fun L soFar => ⟨?_, ?_⟩⟩
  · have one : averageChanges R 1 L ≤ ENNReal.ofReal (1 / 2) := by
      refine (averageChanges_randomOrder_le soFar 1).trans (le_of_eq ?_)
      rw [Finset.prod_range_one, Fintype.card_bool, harmonicSum_eq_ofReal, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ zero_le_one]
      norm_num [Finset.sum_range_succ]
    rw [averageChanges_mix]
    calc (a : ℝ≥0∞) * averageChanges R 1 L + ((1 - a : ℝ≥0) : ℝ≥0∞) * averageChanges pairAgent 1 L
        ≤ a * ENNReal.ofReal (1 / 2) + ((1 - a : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (5 / 6) := by
          gcongr
          exact averageChanges_first_pairAgent_le soFar
      _ = _ := by
          rw [number a, number (1 - a), rest, ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by norm_num))]
          congr 1
          ring
  · have one : averageChanges R 2 L ≤ ENNReal.ofReal (5 / 4) := by
      refine (averageChanges_randomOrder_le soFar 2).trans (le_of_eq ?_)
      rw [Finset.prod_range_succ, Finset.prod_range_one, Fintype.card_bool, harmonicSum_eq_ofReal,
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => by positivity), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ zero_le_one]
      norm_num [Finset.sum_range_succ]
    have two : averageChanges pairAgent 2 L ≤ ENNReal.ofReal (13 / 12) := by
      refine (ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top (averageChanges_pairAgent_le soFar)).trans (le_of_eq ?_)
      rw [harmonicSum_eq_ofReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
      norm_num [Finset.sum_range_succ]
    rw [averageChanges_mix]
    calc (a : ℝ≥0∞) * averageChanges R 2 L + ((1 - a : ℝ≥0) : ℝ≥0∞) * averageChanges pairAgent 2 L
        ≤ a * ENNReal.ofReal (5 / 4) + ((1 - a : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (13 / 12) := by gcongr
      _ = _ := by
          rw [number a, number (1 - a), rest, ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by norm_num))]
          congr 1
          ring

end Mettapedia.Logic.WorldModel.DefiniteViews
