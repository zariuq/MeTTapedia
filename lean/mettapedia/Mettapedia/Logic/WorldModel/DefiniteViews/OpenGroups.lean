module

public import Mettapedia.Logic.WorldModel.DefiniteViews.PrivateMemory
public import Mathlib.Combinatorics.Pigeonhole

/-!
# A group that hides nothing

One agent with coins is stable because nobody knows which picture it holds.  A group can do without secrets: its
members stand openly in different places, and a law that excludes one picture moves only those who hold it.

* `exact_price_of_an_open_group`: `B` members whose pictures everybody knows have to change `⌈B/2⌉ + ⌈B/3⌉ + … + ⌈B/N⌉`
  times altogether, and a public rule attains it: spread evenly, and move only when you must.  For `B ≥ N` this is
  about `ln N` for each member, on average.
* `member_can_be_chased`: but a source can choose who pays.  Every single member can be made to change `N - 1` times.
* `average_by_lot`: if a secret lot decides who takes which place, everybody pays the same on average.  The lot changes
  who pays, and not how much.
* `mul_harmonicSum_le_groupPrice`, `groupPrice_add_harmonicSum_le`: if each member hid coins of its own instead, they
  would pay `B * (H N - 1)` altogether.  Openness costs the group at most `N - H N` changes more, however large it is.

The same numbers belong to one agent that draws a private number with `B` equally likely values at the beginning and has
no other coins.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uW uL uP uM

/-! ## The number -/

/-- `⌈B/1⌉ + ⌈B/2⌉ + … + ⌈B/n⌉`. -/
def groupPrice (B n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (B + i) / (i + 1)

theorem groupPrice_succ (B n : ℕ) : groupPrice B (n + 1) = groupPrice B n + (B + n) / (n + 1) :=
  Finset.sum_range_succ _ _

/-- What the members would pay altogether if each of them hid its own coins, each counted with one more. -/
theorem mul_harmonicSum_le_groupPrice (B n : ℕ) : (B : ℝ≥0∞) * harmonicSum n ≤ groupPrice B n := by
  rw [harmonicSum, groupPrice, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  have : B ≤ (B + i) / (i + 1) * (i + 1) := by
    have whole := Nat.div_add_mod' (B + i) (i + 1)
    have small : (B + i) % (i + 1) < i + 1 := Nat.mod_lt _ (Nat.succ_pos i)
    omega
  exact_mod_cast this

/-- **Openness costs the group no more than a rounding**: less than `n` changes altogether, however many members it has. -/
theorem groupPrice_add_harmonicSum_le (B n : ℕ) :
    (groupPrice B n : ℝ≥0∞) + harmonicSum n ≤ B * harmonicSum n + n := by
  have each : ∀ i ∈ Finset.range n, (((B + i) / (i + 1) : ℕ) : ℝ≥0∞) + ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
      B * ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ + 1 := by
    intro i _
    have nonzero : ((i + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have finite : ((i + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have whole : (B + i) / (i + 1) * (i + 1) + 1 ≤ B + (i + 1) := by
      have := Nat.div_mul_le_self (B + i) (i + 1)
      omega
    calc (((B + i) / (i + 1) : ℕ) : ℝ≥0∞) + ((i + 1 : ℕ) : ℝ≥0∞)⁻¹
        = (((B + i) / (i + 1) * (i + 1) + 1 : ℕ) : ℝ≥0∞) * ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [Nat.cast_add ((B + i) / (i + 1) * (i + 1)) 1, Nat.cast_mul ((B + i) / (i + 1)) (i + 1), add_mul, mul_assoc,
            ENNReal.mul_inv_cancel nonzero finite, mul_one, Nat.cast_one, one_mul]
      _ ≤ ((B + (i + 1) : ℕ) : ℝ≥0∞) * ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
      _ = B * ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ + 1 := by
          rw [Nat.cast_add B (i + 1), add_mul, ENNReal.mul_inv_cancel nonzero finite]
  calc (groupPrice B n : ℝ≥0∞) + harmonicSum n
      = ∑ i ∈ Finset.range n, ((((B + i) / (i + 1) : ℕ) : ℝ≥0∞) + ((i + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
        rw [groupPrice, harmonicSum, Nat.cast_sum, Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ Finset.range n, (B * ((i + 1 : ℕ) : ℝ≥0∞)⁻¹ + 1) := Finset.sum_le_sum each
    _ = B * harmonicSum n + n := by
        rw [Finset.sum_add_distrib, harmonicSum, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

theorem groupPrice_mono (B : ℕ) : Monotone (groupPrice B) := fun _ _ le =>
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr le)

theorem groupPrice_one (B : ℕ) : groupPrice B 1 = B := by simp [groupPrice]

/-- A single member that hides nothing is hit every time. -/
theorem groupPrice_one_left (n : ℕ) : groupPrice 1 n = n := by
  rw [groupPrice, Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm, Nat.div_self (Nat.succ_pos i)]]
  simp

theorem le_groupPrice {B n : ℕ} (some : 0 < n) : B ≤ groupPrice B n :=
  (groupPrice_one B).symm.le.trans (groupPrice_mono B some)

/-- The fewer places there are, the more members share one. -/
theorem share_anti (B : ℕ) {n k : ℕ} (le : n ≤ k) : (B + k) / (k + 1) ≤ (B + n) / (n + 1) := by
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos k)]
  have rest := Nat.lt_succ_of_le (Nat.le_of_lt_succ (Nat.mod_lt (B + n) (Nat.succ_pos n)))
  have split := Nat.div_add_mod (B + n) (n + 1)
  set q := (B + n) / (n + 1)
  have more : (n + 1) * q ≤ (k + 1) * q := Nat.mul_le_mul_right q (by omega)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  omega

theorem le_mul_share (B n : ℕ) : B ≤ (n + 1) * ((B + n) / (n + 1)) := by
  have rest := Nat.mod_lt (B + n) (show 0 < n + 1 by omega)
  have split := Nat.div_add_mod (B + n) (n + 1)
  omega

/-- To lose some of `k + 1` places at once is no dearer than to lose them one by one. -/
theorem lost_mul_add_groupPrice_le (B : ℕ) {k k' : ℕ} (le : k' ≤ k + 1) :
    (k + 1 - k') * ((B + k) / (k + 1)) + groupPrice B k' ≤ groupPrice B (k + 1) := by
  obtain ⟨d, equal⟩ := Nat.exists_eq_add_of_le le
  have parts : groupPrice B (k + 1) = groupPrice B k' + ∑ i ∈ Finset.range d, (B + (k' + i)) / (k' + i + 1) := by
    rw [equal, groupPrice, Finset.sum_range_add]
    rfl
  rw [parts, show k + 1 - k' = d by omega, add_comm]
  refine Nat.add_le_add_left ?_ _
  calc d * ((B + k) / (k + 1)) = ∑ _i ∈ Finset.range d, (B + k) / (k + 1) := by simp
    _ ≤ ∑ i ∈ Finset.range d, (B + (k' + i)) / (k' + i + 1) := Finset.sum_le_sum fun i member => by
        have := Finset.mem_range.mp member
        exact share_anti B (by omega)

/-- Four pictures: two members pay `3` changes, three pay `4`, four pay `5`. -/
theorem groupPrice_examples : groupPrice 2 4 = 2 + 3 ∧ groupPrice 3 4 = 3 + 4 ∧ groupPrice 4 4 = 4 + 5 := by decide

/-! ## Standing in different places -/

section Places

variable {M : Type uM} [Fintype M] {α : Type uP}

open Classical in
/-- `b` goes on from `a`, where some had no place yet: who can stay stays, all stand in possible places, and no place is
crowded. -/
structure Spreads (a : M → Option α) (b : M → α) (S : Finset α) : Prop where
  stays : ∀ m p, a m = .some p → p ∈ S → b m = p
  possible : ∀ m, b m ∈ S
  even : ∀ p, (Finset.univ.filter fun m => b m = p).card ≤ (Fintype.card M + (S.card - 1)) / S.card

open Classical in
theorem exists_spreads [Fintype α] (a : M → Option α) {S : Finset α} (some : S.Nonempty)
    (even : ∀ p ∈ S, (Finset.univ.filter fun m => a m = .some p).card ≤ (Fintype.card M + (S.card - 1)) / S.card) :
    ∃ b, Spreads a b S := by
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr some).ne'
  set c := (Fintype.card M + (S.card - 1)) / S.card with hc
  have room : Fintype.card M ≤ S.card * c := by
    have := le_mul_share (Fintype.card M) n
    rwa [hc, size, Nat.succ_sub_one]
  -- among all partial ways take one that places as many members as possible
  let good (b : M → Option α) : Prop := (∀ m p, a m = .some p → p ∈ S → b m = .some p) ∧
    (∀ m p, b m = .some p → p ∈ S) ∧ ∀ p, (Finset.univ.filter fun m => b m = .some p).card ≤ c
  have some_way : (Finset.univ.filter good).Nonempty := by
    refine ⟨fun m => (a m).filter (· ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · intro m p here inside
      simp [here, inside]
    · intro m p here
      simpa using (Option.filter_eq_some_iff.mp here).2
    · intro p
      by_cases inside : p ∈ S
      · refine le_trans (Finset.card_le_card fun m member => ?_) (even p inside)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
        exact (Option.filter_eq_some_iff.mp member).1
      · rw [Finset.card_eq_zero.mpr]
        · exact Nat.zero_le _
        · exact Finset.filter_eq_empty_iff.mpr fun m _ here =>
            inside (by simpa using (Option.filter_eq_some_iff.mp here).2)
  obtain ⟨b, member, most⟩ := (Finset.univ.filter good).exists_max_image
    (fun b => (Finset.univ.filter fun m => b m ≠ none).card) some_way
  obtain ⟨stays, possible, fits⟩ := (Finset.mem_filter.mp member).2
  have all : ∀ m, b m ≠ none := by
    by_contra open'
    push Not at open'
    obtain ⟨m₀, empty⟩ := open'
    -- not everybody has a place, so some place has room
    obtain ⟨p₀, inside₀, free⟩ : ∃ p ∈ S, (Finset.univ.filter fun m => b m = .some p).card < c := by
      by_contra full
      push Not at full
      have placed : ∑ p ∈ S, (Finset.univ.filter fun m => b m = .some p).card ≤
          (Finset.univ.erase m₀ : Finset M).card := by
        rw [← Finset.card_biUnion fun p _ q _ different => Finset.disjoint_left.mpr fun m hp hq =>
          different (Option.some.inj ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2))]
        refine Finset.card_le_card fun m member => ?_
        obtain ⟨p, _, here⟩ := Finset.mem_biUnion.mp member
        refine Finset.mem_erase.mpr ⟨fun equal => ?_, Finset.mem_univ _⟩
        rw [equal] at here
        exact absurd (empty.symm.trans (Finset.mem_filter.mp here).2) (by simp)
      have least : S.card * c ≤ ∑ p ∈ S, (Finset.univ.filter fun m => b m = .some p).card := by
        rw [← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ full
      have positive : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨m₀⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at placed
      omega
    have better : good (Function.update b m₀ (.some p₀)) := by
      refine ⟨fun m p here inside => ?_, fun m p here => ?_, fun p => ?_⟩
      · have other : m ≠ m₀ := fun equal => by
          have := stays m p here inside
          rw [equal, empty] at this
          exact absurd this (by simp)
        rw [Function.update_of_ne other]
        exact stays m p here inside
      · by_cases equal : m = m₀
        · rw [equal, Function.update_self] at here
          exact Option.some.inj here ▸ inside₀
        · rw [Function.update_of_ne equal] at here
          exact possible m p here
      · by_cases here : p = p₀
        · rw [here]
          refine le_trans (Finset.card_le_card (t := insert m₀ (Finset.univ.filter fun m => b m = .some p₀)) ?_)
            ((Finset.card_insert_le _ _).trans free)
          intro m member
          by_cases equal : m = m₀
          · exact Finset.mem_insert.mpr (Or.inl equal)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_of_ne equal] at member
            exact Finset.mem_insert.mpr (Or.inr (by simpa using member))
        · refine le_trans (Finset.card_le_card fun m member => ?_) (fits p)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
          by_cases equal : m = m₀
          · rw [equal, Function.update_self] at member
            exact absurd (Option.some.inj member).symm here
          · rwa [Function.update_of_ne equal] at member
    refine absurd (most _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, better⟩)) (not_le.mpr ?_)
    refine Finset.card_lt_card ⟨fun m member => ?_, fun back => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
      by_cases equal : m = m₀
      · subst equal; simp
      · rwa [Function.update_of_ne equal]
    · have := back (Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, by simp⟩)
      exact (Finset.mem_filter.mp this).2 empty
  choose place here using fun m => Option.ne_none_iff_exists'.mp (all m)
  refine ⟨place, fun m p was inside => Option.some.inj ((here m).symm.trans (stays m p was inside)),
    fun m => possible m _ (here m), fun p => le_trans (Finset.card_le_card fun m member => ?_) (fits p)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
  rw [here, member]

end Places

/-! ## What the group pays -/

section Group

variable {World : Type uW} {Law : Type uL} {α : Type uP} [Fintype α] {M : Type uM} [Fintype M]
  (Sat : World → Law → Prop) (picture : World → α)

variable [Nonempty α]

open Classical in
/-- The places after a law. -/
noncomputable def moveOn (a : M → Option α) (S : Finset α) : M → α :=
  if h : ∃ b, Spreads a b S then h.choose else fun _ => Classical.choice ‹Nonempty α›

/-- **Where everybody stands** after these laws, by a public rule. -/
noncomputable def stand (laws : List Law) : M → α :=
  laws.reverseRecOn (moveOn (fun _ => none) (remaining Sat picture []))
    fun before law a => moveOn (fun m => .some (a m)) (remaining Sat picture (before ++ [law]))

variable {Sat picture}

theorem spreads_moveOn {a : M → Option α} {S : Finset α} (h : ∃ b, Spreads a b S) : Spreads a (moveOn a S) S := by
  rw [moveOn, dite_eq_left h]
  exact h.choose_spec

omit [Fintype α] [Nonempty α] in
/-- A place that is not crowded is not crowded when there are fewer places. -/
theorem share_le_share {S S' : Finset α} (sub : S' ⊆ S) (some : S'.Nonempty) (B : ℕ) :
    (B + (S.card - 1)) / S.card ≤ (B + (S'.card - 1)) / S'.card := by
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr some).ne'
  obtain ⟨k, size'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr (some.mono sub)).ne'
  have := Finset.card_le_card sub
  rw [size, size'] at *
  exact share_anti B (by simpa using this)

open Classical in
/-- Everybody stands in a possible place, and no place is crowded. -/
theorem stand_spec {laws : List Law} (some : (remaining Sat picture laws).Nonempty) :
    (∀ m : M, stand Sat picture laws m ∈ remaining Sat picture laws) ∧
      ∀ p, (Finset.univ.filter fun m : M => stand Sat picture laws m = p).card ≤
        (Fintype.card M + ((remaining Sat picture laws).card - 1)) / (remaining Sat picture laws).card := by
  induction laws using List.reverseRecOn with
  | nil =>
    rw [stand, List.reverseRecOn_nil]
    have := spreads_moveOn (exists_spreads (M := M) (fun _ => none) some fun p _ => by simp)
    exact ⟨this.possible, this.even⟩
  | append_singleton laws law ih =>
    have before := some.mono (remaining_append_subset Sat picture laws [law])
    rw [stand, List.reverseRecOn_concat]
    have := spreads_moveOn (exists_spreads (fun m : M => .some (stand Sat picture laws m)) some fun p _ => by
      refine (le_of_eq ?_).trans (((ih before).2 p).trans
        (share_le_share (remaining_append_subset Sat picture laws [law]) some _))
      simp)
    exact ⟨this.possible, this.even⟩

/-- Who can stay stays. -/
theorem stand_concat {laws : List Law} {law : Law} (some : (remaining Sat picture (laws ++ [law])).Nonempty) (m : M)
    (still : stand Sat picture laws m ∈ remaining Sat picture (laws ++ [law])) :
    stand Sat picture (laws ++ [law]) m = stand Sat picture laws m := by
  classical
  have before := some.mono (remaining_append_subset Sat picture laws [law])
  have := spreads_moveOn (exists_spreads (fun m : M => .some (stand Sat picture laws m)) some fun p _ => by
    refine (le_of_eq ?_).trans (((stand_spec before).2 p).trans
      (share_le_share (remaining_append_subset Sat picture laws [law]) some _))
    simp)
  conv_lhs => rw [stand, List.reverseRecOn_concat]
  exact this.stays m _ rfl still

open Classical in
/-- **What a law costs the group.** -/
theorem moved_le {laws : List Law} (law : Law) (some : (remaining Sat picture laws).Nonempty) :
    (Finset.univ.filter fun m : M => stand Sat picture laws m ∉ remaining Sat picture (laws ++ [law])).card +
        groupPrice (Fintype.card M) (remaining Sat picture (laws ++ [law])).card ≤
      groupPrice (Fintype.card M) (remaining Sat picture laws).card := by
  set S := remaining Sat picture laws with hS
  set S' := remaining Sat picture (laws ++ [law])
  have sub : S' ⊆ S := remaining_append_subset Sat picture laws [law]
  obtain ⟨possible, even⟩ := stand_spec (M := M) some
  rw [← hS] at possible even
  obtain ⟨k, size⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr some).ne'
  have moved : (Finset.univ.filter fun m : M => stand Sat picture laws m ∉ S').card ≤
      (S.card - S'.card) * ((Fintype.card M + k) / (k + 1)) := by
    rw [← Finset.card_sdiff_of_subset sub]
    have cover : (Finset.univ.filter fun m : M => stand Sat picture laws m ∉ S') =
        (S \ S').biUnion fun p => Finset.univ.filter fun m : M => stand Sat picture laws m = p := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_sdiff, exists_eq_right']
      exact ⟨fun out => ⟨possible m, out⟩, fun ⟨_, out⟩ => out⟩
    rw [cover]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun p _ => (even p).trans (le_of_eq ?_)
    rw [size, Nat.succ_sub_one]
  have := lost_mul_add_groupPrice_le (Fintype.card M) (k := k) (k' := S'.card) (by
    have := Finset.card_le_card sub
    omega)
  rw [size] at moved ⊢
  exact (Nat.add_le_add_right moved _).trans this

/-- **The public rule attains the bound**: whatever laws come, all members together change at most
`⌈B/2⌉ + ⌈B/3⌉ + … + ⌈B/N⌉` times. -/
theorem stand_pays {L : ℕ → Law} (soFar : SatisfiableSoFar Sat L) :
    ∑ m : M, ({n | stand Sat picture (history L (n + 1)) m ≠ stand Sat picture (history L n) m}.encard : ℝ≥0∞) +
      Fintype.card M ≤ groupPrice (Fintype.card M) (remaining Sat picture []).card := by
  classical
  let S (n : ℕ) : Finset α := remaining Sat picture (history L n)
  have some (n : ℕ) : (S n).Nonempty := by
    obtain ⟨w, still⟩ := soFar n
    exact ⟨picture w, mem_remaining.mpr ⟨w, still, rfl⟩⟩
  have next (n : ℕ) : S (n + 1) = remaining Sat picture (history L n ++ [L n]) := by
    change remaining Sat picture (history L (n + 1)) = _
    rw [history_succ]
  let lost (n : ℕ) : Finset M := Finset.univ.filter fun m => stand Sat picture (history L n) m ∉ S (n + 1)
  have total (K : ℕ) : ∑ n ∈ Finset.range K, (lost n).card + groupPrice (Fintype.card M) (S K).card ≤
      groupPrice (Fintype.card M) (S 0).card := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, add_assoc]
      refine (Nat.add_le_add_left ?_ _).trans ih
      have := moved_le (M := M) (L K) (some K)
      rw [← next] at this
      exact this
  have least (K : ℕ) : Fintype.card M ≤ groupPrice (Fintype.card M) (S K).card :=
    le_groupPrice (Finset.card_pos.mpr (some K))
  let : MeasurableSpace M := ⊤
  have : DiscreteMeasurableSpace M := ⟨fun _ => trivial⟩
  have bounded : ∑' n, (Measure.count : Measure M) {m | stand Sat picture (history L n) m ∉ S (n + 1)} ≤
      (groupPrice (Fintype.card M) (S 0).card - Fintype.card M : ℕ) := by
    refine ENNReal.tsum_le_of_sum_range_le fun K => ?_
    have each (n : ℕ) : (Measure.count : Measure M) {m | stand Sat picture (history L n) m ∉ S (n + 1)} =
        ((lost n).card : ℝ≥0∞) := by
      rw [← Measure.count_apply_finset (lost n)]
      congr 1
      ext m
      simp [lost]
    rw [Finset.sum_congr rfl fun n _ => each n, ← Nat.cast_sum]
    have := total K
    have := least K
    exact_mod_cast (by omega : ∑ n ∈ Finset.range K, (lost n).card ≤
      groupPrice (Fintype.card M) (S 0).card - Fintype.card M)
  have count := lintegral_encard_le (Measure.count : Measure M)
    (S := fun m => {n | stand Sat picture (history L (n + 1)) m ≠ stand Sat picture (history L n) m})
    (E := fun n => {m | stand Sat picture (history L n) m ∉ S (n + 1)})
    (fun n => MeasurableSet.of_discrete) fun m n changed out => by
      refine changed ?_
      have here : stand Sat picture (history L n) m ∈ S (n + 1) := out
      change stand Sat picture (history L (n + 1)) m = _
      rw [history_succ]
      refine stand_concat ?_ m ?_
      · rw [← next]; exact some (n + 1)
      · rw [← next]; exact here
  rw [lintegral_count, tsum_fintype] at count
  refine (add_le_add (count.trans bounded) le_rfl).trans ?_
  rw [← Nat.cast_add, Nat.sub_add_cancel (least 0)]
  exact le_rfl

/-! ### No open group pays less -/

variable {exclude : α → Law} {nothing : Law}

omit [Nonempty α] in
open Classical in
/-- Exclude the picture that most members hold, and go on. -/
theorem exists_reply_from (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) {hold : M → List Law → α}
    (honest : ∀ m laws, (remaining Sat picture laws).Nonempty → hold m laws ∈ remaining Sat picture laws) (n : ℕ) :
    ∀ before : List Law, (remaining Sat picture before).card = n + 1 → ∃ reply : List Law → Law,
      Careful (fun p q => q ≠ p) Sat picture exclude nothing (fun laws (_ : List Unit) => reply laws) ∧
        (groupPrice (Fintype.card M) (n + 1) : ℝ≥0∞) ≤
          ∑ m, ((changesFrom (hold m) reply before).encard : ℝ≥0∞) + Fintype.card M := by
  induction n with
  | zero =>
    intro before _
    exact ⟨fun _ => nothing, fun _ _ => Or.inl rfl, by rw [groupPrice_one]; exact le_add_self⟩
  | succ n ih =>
    intro before size
    set S := remaining Sat picture before with hS
    have some : S.Nonempty := Finset.card_pos.mp (by omega)
    set c := (Fintype.card M + (n + 1)) / (n + 1 + 1) with hc
    -- some picture is held by many
    obtain ⟨p, inS, many⟩ : ∃ p ∈ S, c ≤ (Finset.univ.filter fun m => hold m before = p).card := by
      rcases Nat.eq_zero_or_pos c with zero | positive
      · obtain ⟨p, inS⟩ := some
        exact ⟨p, inS, by rw [zero]; exact Nat.zero_le _⟩
      · have room : S.card * (c - 1) < (Finset.univ : Finset M).card := by
          have whole := Nat.div_mul_le_self (Fintype.card M + (n + 1)) (n + 1 + 1)
          rw [← hc] at whole
          have grow : (n + 1 + 1) * (c - 1) + (n + 1 + 1) = c * (n + 1 + 1) := by
            obtain ⟨d, equal⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
            rw [equal, Nat.succ_sub_one, Nat.succ_eq_add_one]
            ring
          rw [size, Finset.card_univ]
          omega
        obtain ⟨p, inS, more⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
          (fun m _ => honest m before some) room
        exact ⟨p, inS, by omega⟩
    set told := before ++ [exclude p] with ht
    have after : remaining Sat picture told = S.erase p := remaining_append_exclude excludes before p
    have left : (S.erase p).card = n + 1 := by rw [Finset.card_erase_of_mem inS, size]; rfl
    obtain ⟨next, careful, bound⟩ := ih told (by rw [after, left])
    let reply (laws : List Law) : Law := if laws = before then exclude p else next laws
    have first : playFrom reply before 1 = told := by simp [playFrom, reply, ht]
    have later : ∀ m, changesFrom (hold m) reply told = changesFrom (hold m) next told := fun m => by
      have agree := playFrom_congr (reply := reply) (reply' := next) (before := told) fun k => by
        obtain ⟨more, same⟩ := prefix_playFrom next told k
        refine ite_eq_right fun equal => ?_
        have := congrArg List.length (same.symm.trans equal)
        simp [ht] at this
      simp only [changesFrom, agree]
    refine ⟨reply, fun laws _ => ?_, ?_⟩
    · by_cases here : laws = before
      · exact Or.inr ⟨p, by simp [reply, here], by
          rw [here]; exact Finset.exists_mem_ne (by rw [← hS]; omega) p⟩
      · simp only [reply, here, ite_false]
        exact careful laws []
    · have each (m : M) : ((changesFrom (hold m) next told).encard : ℝ≥0∞) + (if hold m before = p then 1 else 0) ≤
          ((changesFrom (hold m) reply before).encard : ℝ≥0∞) := by
        have split := changesFrom_split (hold m) reply before 1
        rw [first, later] at split
        have cast := ENat.toENNReal_le.mpr split
        rw [ENat.toENNReal_add] at cast
        refine le_trans (add_le_add le_rfl ?_) cast
        by_cases hit : hold m before = p
        · have changes : ∃ k < 1, k ∈ changesFrom (hold m) reply before := by
            refine exists_mem_changesFrom (k := 1) ?_
            rw [first, hit]
            have := honest m told (by rw [after]; exact Finset.card_pos.mp (by omega))
            rw [after] at this
            exact Finset.ne_of_mem_erase this
          rw [ite_eq_left hit, ite_eq_left changes]
          simp
        · rw [ite_eq_right hit]
          exact zero_le
      have sum := Finset.sum_le_sum fun m (_ : m ∈ (Finset.univ : Finset M)) => each m
      rw [Finset.sum_add_distrib, Finset.sum_boole] at sum
      rw [groupPrice_succ]
      calc ((groupPrice (Fintype.card M) (n + 1) + c : ℕ) : ℝ≥0∞)
          ≤ (∑ m, ((changesFrom (hold m) next told).encard : ℝ≥0∞) + Fintype.card M) +
              ((Finset.univ.filter fun m => hold m before = p).card : ℝ≥0∞) := by
            push_cast
            exact add_le_add bound (by exact_mod_cast many)
        _ = (∑ m, ((changesFrom (hold m) next told).encard : ℝ≥0∞) +
              ((Finset.univ.filter fun m => hold m before = p).card : ℝ≥0∞)) + Fintype.card M := by ring
        _ ≤ _ := add_le_add sum le_rfl

omit [Nonempty α] in
/-- **No open group pays less**: some schedule, fixed in advance, makes the members change at least
`⌈B/2⌉ + … + ⌈B/N⌉` times altogether. -/
theorem exists_schedule_for_group [Nonempty World] (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p)
    (idle : ∀ w, Sat w nothing) {hold : M → List Law → α}
    (honest : ∀ m laws, (remaining Sat picture laws).Nonempty → hold m laws ∈ remaining Sat picture laws) :
    ∃ L : ℕ → Law, Satisfiable Sat L ∧ (groupPrice (Fintype.card M) (remaining Sat picture []).card : ℝ≥0∞) ≤
      ∑ m, ({n | hold m (history L (n + 1)) ≠ hold m (history L n)}.encard : ℝ≥0∞) + Fintype.card M := by
  obtain ⟨w⟩ := ‹Nonempty World›
  have some : (remaining Sat picture []).Nonempty := ⟨picture w, mem_remaining.mpr ⟨w, by simp [mem_possible], rfl⟩⟩
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr some).ne'
  obtain ⟨reply, careful, bound⟩ := exists_reply_from (nothing := nothing) excludes honest n [] size
  refine ⟨sourceOf reply, careful.satisfiable excludes idle fun _ => (), ?_⟩
  rw [size]
  refine bound.trans (le_of_eq ?_)
  simp only [changesFrom, history_sourceOf, playFrom_nil]

omit [Fintype M] [Nonempty α] in
/-- **A source can choose who pays**: for each single member there is a schedule that makes it change `N - 1` times. -/
theorem member_can_be_chased [Nonempty World] (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p)
    (idle : ∀ w, Sat w nothing) {hold : M → List Law → α}
    (honest : ∀ m laws, (remaining Sat picture laws).Nonempty → hold m laws ∈ remaining Sat picture laws) (m : M) :
    ∃ L : ℕ → Law, Satisfiable Sat L ∧ ((remaining Sat picture []).card : ℝ≥0∞) ≤
      ({n | hold m (history L (n + 1)) ≠ hold m (history L n)}.encard : ℝ≥0∞) + 1 := by
  obtain ⟨L, satisfiable, bound⟩ := exists_schedule_for_group (M := Unit) (nothing := nothing) excludes idle
    (hold := fun _ => hold m) fun _ => honest m
  exact ⟨L, satisfiable, by simpa [groupPrice_one_left] using bound⟩

/-- **The exact price of an open group.**  By the public rule all members together change at most
`⌈B/2⌉ + … + ⌈B/N⌉` times, whatever happens, and no group whose pictures are determined by the laws does better. -/
theorem exact_price_of_an_open_group [Nonempty World] (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p)
    (idle : ∀ w, Sat w nothing) :
    (∀ L, SatisfiableSoFar Sat L →
      ∑ m : M, ({n | stand Sat picture (history L (n + 1)) m ≠ stand Sat picture (history L n) m}.encard : ℝ≥0∞) +
        Fintype.card M ≤ groupPrice (Fintype.card M) (remaining Sat picture []).card) ∧
    ∀ hold : M → List Law → α,
      (∀ m laws, (remaining Sat picture laws).Nonempty → hold m laws ∈ remaining Sat picture laws) →
      ∃ L, Satisfiable Sat L ∧ (groupPrice (Fintype.card M) (remaining Sat picture []).card : ℝ≥0∞) ≤
        ∑ m, ({n | hold m (history L (n + 1)) ≠ hold m (history L n)}.encard : ℝ≥0∞) + Fintype.card M :=
  ⟨fun _ soFar => stand_pays soFar, fun _ honest => exists_schedule_for_group excludes idle honest⟩

/-! ### Who pays -/

omit [Fintype α] [Nonempty α] in
open Classical in
/-- If a lot decides who takes which place, each member pays on average what the places cost on average. -/
theorem sum_over_lots (cost : M → ℝ≥0∞) (m : M) :
    (∑ lot : Equiv.Perm M, cost (lot m)) * Fintype.card M = Fintype.card (Equiv.Perm M) * ∑ place, cost place := by
  have same (m' : M) : ∑ lot : Equiv.Perm M, cost (lot m') = ∑ lot : Equiv.Perm M, cost (lot m) :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap m m')) _ _ fun lot => by simp
  calc (∑ lot : Equiv.Perm M, cost (lot m)) * Fintype.card M
      = ∑ m' : M, ∑ lot : Equiv.Perm M, cost (lot m') := by
        rw [Finset.sum_congr rfl fun m' _ => same m', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ lot : Equiv.Perm M, ∑ m' : M, cost (lot m') := Finset.sum_comm
    _ = ∑ _lot : Equiv.Perm M, ∑ place, cost place := Finset.sum_congr rfl fun lot _ => Equiv.sum_comp lot cost
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open Classical in
/-- **A secret lot makes it fair.**  Let everybody see the places, but not who stands where, and let all lots be equally
likely.  Then, whatever happens, each member changes at most `(⌈B/2⌉ + … + ⌈B/N⌉) / B` times on average. -/
theorem average_by_lot {L : ℕ → Law} (soFar : SatisfiableSoFar Sat L) (m : M) :
    (∑ lot : Equiv.Perm M, ({n | stand Sat picture (history L (n + 1)) (lot m) ≠
        stand Sat picture (history L n) (lot m)}.encard : ℝ≥0∞)) * Fintype.card M +
      Fintype.card (Equiv.Perm M) * Fintype.card M ≤
        Fintype.card (Equiv.Perm M) * groupPrice (Fintype.card M) (remaining Sat picture []).card := by
  rw [sum_over_lots fun place => ({n | stand Sat picture (history L (n + 1)) place ≠
    stand Sat picture (history L n) place}.encard : ℝ≥0∞), ← mul_add]
  exact mul_le_mul_right (stand_pays soFar) _

end Group

end Mettapedia.Logic.WorldModel.DefiniteViews
