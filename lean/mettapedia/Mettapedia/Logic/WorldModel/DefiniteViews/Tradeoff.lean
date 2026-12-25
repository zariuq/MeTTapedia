module

public import Mettapedia.Logic.WorldModel.DefiniteViews.RandomPrice

/-!
# With coins no agent is best for all numbers of questions

Without coins one agent attains the optimal total for the first `m` questions for all `m` at once
(`ReflectedOrder.sum_prices`).  With coins this is impossible, already for one and two yes/no questions.

* `one_and_two_questions`: let `V₁` and `V₂` be the average numbers of changes of the first answer and of the
  first two answers that an agent has to expect.  Then `V₂ + 2 V₁ ≥ 9/4`.
* `not_best_for_one_and_two`: so no agent attains both optima, `H 2 - 1 = 1/2` and `H 4 - 1 = 13/12`.  Who
  holds the first answer as steadily as possible has to expect at least `5/4` changes for two questions.

The reason: as long as both answers to question 0 are possible, a steady agent gives them equal chances, also
when one of them has only one continuation left.  So it sits behind that one too often.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory
open scoped ENNReal

universe uL uA uO

section Changes

variable {Law : Type uL} {A : ℕ → Type uA} [∀ q, Countable (A q)] (R : RandomAgent.{uL, uA, uO} Law A)

/-- The outcomes for which the first `m` answers change at stage `n`. -/
def changesAt (L : ℕ → Law) (m n : ℕ) : Set R.Outcome :=
  {outcome | beginning m (run (R.agent outcome) L (n + 1)) ≠ beginning m (run (R.agent outcome) L n)}

theorem measurableSet_changesAt (L : ℕ → Law) (m n : ℕ) : MeasurableSet (changesAt R L m n) := by
  have : changesAt R L m n = ⋃ q ∈ Finset.range m,
      {outcome | R.agent outcome (history L (n + 1)) q ≠ R.agent outcome (history L n) q} := by
    ext outcome
    simp only [changesAt, mem_ofPred_eq, beginning_ne_iff, mem_iUnion, Finset.mem_range, exists_prop]
    rfl
  rw [this]
  exact Finset.measurableSet_biUnion _ fun q _ => R.measurableSet_ne _ _ q

/-- The average number of changes is at least the sum of the probabilities of a change at finitely many
stages. -/
theorem sum_changesAt_le (L : ℕ → Law) (m N : ℕ) :
    ∑ n ∈ Finset.range N, R.coins (changesAt R L m n) ≤ averageChanges R m L := by
  have expand : ∑ n ∈ Finset.range N, R.coins (changesAt R L m n) =
      ∫⁻ outcome, ∑ n ∈ Finset.range N, (changesAt R L m n).indicator 1 outcome ∂R.coins := by
    rw [lintegral_finsetSum _ fun n _ => measurable_one.indicator (measurableSet_changesAt R L m n)]
    exact Finset.sum_congr rfl fun n _ => (lintegral_indicator_one (measurableSet_changesAt R L m n)).symm
  rw [expand]
  refine lintegral_mono fun outcome => ?_
  let S : Set ℕ := {n | outcome ∈ changesAt R L m n}
  change _ ≤ ((S.encard : ℕ∞) : ℝ≥0∞)
  have count : ((S.encard : ℕ∞) : ℝ≥0∞) = ∑' n, (changesAt R L m n).indicator 1 outcome := by
    rw [← ENNReal.tsum_set_one, tsum_subtype S fun _ => (1 : ℝ≥0∞)]
    rfl
  rw [count]
  exact sum_le_tsum _

theorem ofReal_sum_changesAt_le (L : ℕ → Law) (m N : ℕ) :
    ENNReal.ofReal (∑ n ∈ Finset.range N, R.coins.real (changesAt R L m n)) ≤ averageChanges R m L := by
  refine le_trans (le_of_eq ?_) (sum_changesAt_le R L m N)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  exact Finset.sum_congr rfl fun n _ => ofReal_measureReal

end Changes

section TwoQuestions

/-- Answers to the first two questions. -/
abbrev Pair : Type := Fin 2 → Bool

/-- A source that tells the listed ways to answer two questions as impossible, and then nothing. -/
def excluding (ways : List Pair) (n : ℕ) : Exclusion fun _ => Bool :=
  if less : n < ways.length then .first (A := fun _ => Bool) (m := 2) ways[n] else .nothing

/-- What an agent has been told after some ways are excluded. -/
def told (ways : List Pair) : List (Exclusion fun _ => Bool) :=
  ways.map fun p => Exclusion.first (A := fun _ => Bool) (m := 2) p

theorem history_excluding {ways : List Pair} {n : ℕ} (le : n ≤ ways.length) :
    history (excluding ways) n = told (ways.take n) := by
  refine List.ext_getElem (by simp [told, le]) fun i here _ => ?_
  have less : i < ways.length := lt_of_lt_of_le (by simpa using here) le
  simp only [history, told, List.getElem_map, List.getElem_range, List.getElem_take]
  exact dite_eq_left less

theorem mem_possible_told {ways : List Pair} {x : ℕ → Bool} :
    x ∈ possible Exclusion.Holds (told ways) ↔ beginning (A := fun _ => Bool) 2 x ∉ ways := by
  rw [mem_possible]
  constructor
  · intro all member
    exact all _ (List.mem_map.mpr ⟨_, member, rfl⟩) rfl
  · intro outside law member
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp member
    exact fun same => outside (same ▸ inside)

/-- The answer sequence that begins with two given answers. -/
def begun (p : Pair) (q : ℕ) : Bool := if less : q < 2 then p ⟨q, less⟩ else false

theorem beginning_begun (p : Pair) : beginning (A := fun _ => Bool) 2 (begun p) = p :=
  funext fun i => dite_eq_left i.isLt

theorem satisfiable_excluding {ways : List Pair} {p : Pair} (outside : p ∉ ways) :
    Satisfiable Exclusion.Holds (excluding ways) := by
  refine ⟨begun p, fun n => ?_⟩
  unfold excluding
  split
  · rename_i less
    change beginning 2 (begun p) ≠ ways[n]
    rw [beginning_begun]
    exact fun same => outside (same ▸ List.getElem_mem less)
  · trivial

variable (R : RandomAgent.{0, 0, uO} (Exclusion fun _ => Bool) fun _ => Bool)

/-- How likely the agent is to give certain answers to the first two questions, after some ways were
excluded. -/
noncomputable def chance (ways : List Pair) (S : Set Pair) : ℝ :=
  R.coins.real {outcome | beginning (A := fun _ => Bool) 2 (R.agent outcome (told ways)) ∈ S}

variable {R}

theorem measurableSet_chance (ways : List Pair) (S : Set Pair) :
    MeasurableSet {outcome | beginning (A := fun _ => Bool) 2 (R.agent outcome (told ways)) ∈ S} := by
  have : {outcome | beginning (A := fun _ => Bool) 2 (R.agent outcome (told ways)) ∈ S} =
      ⋃ p ∈ S, ⋂ i : Fin 2, {outcome | R.agent outcome (told ways) i = p i} := by
    ext outcome
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    exact ⟨fun member => ⟨_, member, fun _ => rfl⟩, fun ⟨p, member, same⟩ => by
      rwa [show beginning (A := fun _ => Bool) 2 (R.agent outcome (told ways)) = p from funext same]⟩
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable S) fun p _ => MeasurableSet.iInter fun i => R.measurable _ _ _

theorem chance_union {ways : List Pair} {S T : Set Pair} (disjoint : Disjoint S T) :
    chance R ways (S ∪ T) = chance R ways S + chance R ways T := by
  have parts := measureReal_union (μ := R.coins)
    (s₁ := {outcome | beginning (A := fun _ => Bool) 2 (R.agent outcome (told ways)) ∈ S})
    (s₂ := {outcome | beginning (A := fun _ => Bool) 2 (R.agent outcome (told ways)) ∈ T})
    (Set.disjoint_left.mpr fun _ here there => Set.disjoint_left.mp disjoint here there)
    (measurableSet_chance ways T)
  exact parts

theorem chance_univ (ways : List Pair) : chance R ways univ = 1 := by
  simp [chance]

/-- What was excluded is not said any more. -/
theorem chance_excluded (honest : NeverContradicts Exclusion.Holds id 2 R) {ways : List Pair} {p : Pair}
    (left : p ∉ ways) {S : Set Pair} (excluded : ∀ q ∈ S, q ∈ ways) : chance R ways S = 0 := by
  have some_world : (possible Exclusion.Holds (told ways)).Nonempty :=
    ⟨begun p, mem_possible_told.mpr (by rwa [beginning_begun])⟩
  have never : ∀ᵐ outcome ∂R.coins, ¬ beginning (A := fun _ => Bool) 2 (R.agent outcome (told ways)) ∈ S :=
    (honest _ some_world).mono fun outcome ⟨w, member, same⟩ inside =>
      mem_possible_told.mp member (excluded _ (same ▸ inside))
  have zero := mem_ae_iff.mp never
  simp only [Set.compl_ofPred, not_not] at zero
  change (R.coins _).toReal = 0
  rw [zero, ENNReal.toReal_zero]

/-- The heavier one of two ways has at least half of their chance. -/
theorem exists_heavier (ways : List Pair) {p p' : Pair} (different : p ≠ p') :
    ∃ q ∈ ({p, p'} : Set Pair), chance R ways {p, p'} ≤ 2 * chance R ways {q} := by
  have split : chance R ways {p, p'} = chance R ways {p} + chance R ways {p'} := by
    rw [Set.insert_eq]
    exact chance_union (by simpa using different)
  rcases le_total (chance R ways {p}) (chance R ways {p'}) with less | less
  · exact ⟨p', by simp, by linarith⟩
  · exact ⟨p, by simp, by linarith⟩

/-- What the agent says with some chance and does not say after the next exclusions, it has to change. -/
theorem chance_sub_le_change {ways : List Pair} {n m : ℕ} {S : Set Pair} (big : m = 1 → ∀ p p' : Pair, p 0 = p' 0 →
      (p ∈ S ↔ p' ∈ S)) (small : m = 1 ∨ m = 2)
    {before after : List Pair} (here : history (excluding ways) n = told before)
    (next : history (excluding ways) (n + 1) = told after) :
    chance R before S - chance R after S ≤ R.coins.real (changesAt R (excluding ways) m n) := by
  have inside : {outcome | beginning (A := fun _ => Bool) 2 (R.agent outcome (told before)) ∈ S} ⊆
      {outcome | beginning (A := fun _ => Bool) 2 (R.agent outcome (told after)) ∈ S} ∪
        changesAt R (excluding ways) m n := by
    intro outcome said
    by_cases still : beginning (A := fun _ => Bool) 2 (R.agent outcome (told after)) ∈ S
    · exact Or.inl still
    refine Or.inr fun same => still ?_
    simp only [run, here, next] at same
    rcases small with rfl | rfl
    · exact (big rfl _ _ (congrFun same 0).symm).mp said
    · rwa [show beginning (A := fun _ => Bool) 2 (R.agent outcome (told after)) = _ from same]
  have := (measureReal_mono (μ := R.coins) inside).trans (measureReal_union_le _ _)
  simp only [chance]
  linarith

/-- The two ways to answer with a given first answer. -/
def withFirst (b : Bool) : Set Pair := {![b, true], ![b, false]}

theorem mem_withFirst {b : Bool} {p : Pair} : p ∈ withFirst b ↔ p 0 = b := by
  constructor
  · rintro (rfl | rfl) <;> rfl
  · intro first
    cases second : p 1 with
    | true => exact Or.inl (funext fun i => by fin_cases i <;> simp [first, second])
    | false => exact Or.inr (funext fun i => by fin_cases i <;> simp [first, second])

theorem chance_first (ways : List Pair) :
    chance R ways (withFirst true) + chance R ways (withFirst false) = 1 := by
  rw [← chance_union (Set.disjoint_left.mpr fun p yes no => by
    rw [mem_withFirst] at yes no
    exact absurd (yes.symm.trans no) (by decide)), ← chance_univ (R := R) ways]
  congr 1
  ext p
  simp only [mem_union, mem_withFirst, mem_univ, iff_true]
  cases p 0 <;> simp

/-- **One question against two.**  For every agent with coins that never contradicts what it was told there
are two satisfiable sources, fixed in advance, such that the average number of changes of the first two
answers on the one, and twice the average number of changes of the first answer on the other, add up to at
least `9/4`. -/
theorem one_and_two_questions (honest : NeverContradicts Exclusion.Holds id 2 R) :
    ∃ L₁ L₂, Satisfiable Exclusion.Holds L₁ ∧ Satisfiable Exclusion.Holds L₂ ∧
      ENNReal.ofReal (9 / 4) ≤ averageChanges R 2 L₂ + 2 * averageChanges R 1 L₁ := by
  -- the heavier way `q` to begin with yes, and the other one
  obtain ⟨q, hq, heavy⟩ := exists_heavier (R := R) [] (p := ![true, true]) (p' := ![true, false]) (by decide)
  obtain ⟨q', other, yes⟩ : ∃ q', q' ≠ q ∧ withFirst true = {q, q'} := by
    rcases hq with rfl | rfl
    · exact ⟨![true, false], by decide, rfl⟩
    · exact ⟨![true, true], by decide, Set.pair_comm _ _⟩
  have first : q 0 = true := mem_withFirst.mp (yes ▸ Or.inl rfl)
  have first' : q' 0 = true := mem_withFirst.mp (yes ▸ Or.inr rfl)
  -- when yes is gone, the heavier way `r` to begin with no, and the other one
  obtain ⟨r, hr, heavy'⟩ := exists_heavier (R := R) [q, q'] (p := ![false, true]) (p' := ![false, false]) (by decide)
  obtain ⟨r', rest, no⟩ : ∃ r', r' ≠ r ∧ withFirst false = {r, r'} := by
    rcases hr with rfl | rfl
    · exact ⟨![false, false], by decide, rfl⟩
    · exact ⟨![false, true], by decide, Set.pair_comm _ _⟩
  have second : r 0 = false := mem_withFirst.mp (no ▸ Or.inl rfl)
  have second' : r' 0 = false := mem_withFirst.mp (no ▸ Or.inr rfl)
  have ne_of_first {p p' : Pair} (here : p 0 = true) (there : p' 0 = false) : p' ≠ p := fun same => by
    rw [same, here] at there
    exact absurd there (by decide)
  have whole (b : Bool) : (1 = 1 → ∀ p p' : Pair, p 0 = p' 0 → (p ∈ withFirst b ↔ p' ∈ withFirst b)) :=
    fun _ p p' same => by rw [mem_withFirst, mem_withFirst, same]
  -- three sources
  let A₁ : List Pair := [q, q']
  let A₂ : List Pair := [q, r, r']
  let B : List Pair := [q, q', r]
  have s₁ : Satisfiable Exclusion.Holds (excluding A₁) := satisfiable_excluding (p := r) (by
    simp [A₁, ne_of_first first second, ne_of_first first' second])
  have s₂ : Satisfiable Exclusion.Holds (excluding A₂) := satisfiable_excluding (p := q') (by
    simp [A₂, other, (ne_of_first first' second).symm, (ne_of_first first' second').symm])
  have s₃ : Satisfiable Exclusion.Holds (excluding B) := satisfiable_excluding (p := r') (by
    simp [B, rest, ne_of_first first second', ne_of_first first' second'])
  let a₀ : ℝ := chance R [] (withFirst true)
  let a₁ : ℝ := chance R [q] (withFirst true)
  have gone_yes : chance R [q, q'] (withFirst true) = 0 :=
    chance_excluded honest (p := r) (by simp [ne_of_first first second, ne_of_first first' second]) (by
      rw [yes]
      rintro _ (rfl | rfl) <;> simp)
  have gone_no : chance R [q, r, r'] (withFirst false) = 0 :=
    chance_excluded honest (p := q')
      (by simp [other, (ne_of_first first' second).symm, (ne_of_first first' second').symm]) (by
        rw [no]
        rintro _ (rfl | rfl) <;> simp)
  have step (ways : List Pair) {n m : ℕ} {S : Set Pair}
      (big : m = 1 → ∀ p p' : Pair, p 0 = p' 0 → (p ∈ S ↔ p' ∈ S)) (small : m = 1 ∨ m = 2) (le : n + 1 ≤ ways.length) :
      chance R (ways.take n) S - chance R (ways.take (n + 1)) S ≤ R.coins.real (changesAt R (excluding ways) m n) :=
    chance_sub_le_change big small (history_excluding ((Nat.le_succ n).trans le)) (history_excluding le)
  have total₀ := chance_first (R := R) []
  have total₁ := chance_first (R := R) [q]
  have total₂ := chance_first (R := R) [q, q']
  -- the first answer on the first two sources
  have x₁ : max 0 (a₁ - a₀) + a₁ ≤ ∑ n ∈ Finset.range 2, R.coins.real (changesAt R (excluding A₁) 1 n) := by
    have up := step A₁ (n := 0) (whole false) (Or.inl rfl) (by simp [A₁])
    have down := step A₁ (n := 1) (whole true) (Or.inl rfl) (by simp [A₁])
    have nonneg : 0 ≤ R.coins.real (changesAt R (excluding A₁) 1 0) := measureReal_nonneg
    simp only [A₁, List.take_zero, List.take_succ_cons, List.take_nil, zero_add] at up down
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    refine add_le_add (max_le nonneg ?_) ?_
    · change chance R [q] (withFirst true) - chance R [] (withFirst true) ≤ _
      linarith
    · change chance R [q] (withFirst true) ≤ _
      linarith
  have x₂ : max 0 (a₁ - a₀) + (1 - a₁) ≤
      ∑ n ∈ Finset.range 3, R.coins.real (changesAt R (excluding A₂) 1 n) := by
    have up := step A₂ (n := 0) (whole false) (Or.inl rfl) (by simp [A₂])
    have down := step A₂ (n := 1) (whole false) (Or.inl rfl) (by simp [A₂])
    have down' := step A₂ (n := 2) (whole false) (Or.inl rfl) (by simp [A₂])
    have nonneg : 0 ≤ R.coins.real (changesAt R (excluding A₂) 1 0) := measureReal_nonneg
    simp only [A₂, List.take_zero, List.take_succ_cons, List.take_nil, zero_add] at up down down'
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, add_assoc]
    refine add_le_add (max_le nonneg ?_) ?_
    · change chance R [q] (withFirst true) - chance R [] (withFirst true) ≤ _
      linarith
    · change 1 - chance R [q] (withFirst true) ≤ _
      linarith
  -- both answers on the third source
  have x₃ : a₀ / 2 + a₁ + 1 / 2 ≤ ∑ n ∈ Finset.range 3, R.coins.real (changesAt R (excluding B) 2 n) := by
    have one := step B (n := 0) (m := 2) (S := {q}) (fun h => absurd h (by decide)) (Or.inr rfl) (by simp [B])
    have two := step B (n := 1) (m := 2) (S := {q'}) (fun h => absurd h (by decide)) (Or.inr rfl) (by simp [B])
    have three := step B (n := 2) (m := 2) (S := {r}) (fun h => absurd h (by decide)) (Or.inr rfl) (by simp [B])
    simp only [B, List.take_zero, List.take_succ_cons, List.take_nil, zero_add] at one two three
    have gone₁ : chance R [q] {q} = 0 := chance_excluded honest (p := r)
      (by simp [ne_of_first first second]) (by simp)
    have gone₂ : chance R [q, q'] {q'} = 0 := chance_excluded honest (p := r)
      (by simp [ne_of_first first second, ne_of_first first' second]) (by simp)
    have gone₃ : chance R [q, q', r] {r} = 0 := chance_excluded honest (p := r')
      (by simp [rest, ne_of_first first second', ne_of_first first' second']) (by simp)
    have split : chance R [q] (withFirst true) = chance R [q] {q} + chance R [q] {q'} := by
      rw [yes, Set.insert_eq]
      exact chance_union (by simpa using other.symm)
    have half : chance R [] (withFirst true) ≤ 2 * chance R [] {q} := heavy
    have half' : chance R [q, q'] (withFirst false) ≤ 2 * chance R [q, q'] {r} := heavy'
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    change chance R [] (withFirst true) / 2 + chance R [q] (withFirst true) + 1 / 2 ≤ _
    linarith
  -- put them together
  have gap := le_max_left 0 (a₁ - a₀)
  have gap' := le_max_right 0 (a₁ - a₀)
  rcases le_total (∑ n ∈ Finset.range 2, R.coins.real (changesAt R (excluding A₁) 1 n))
      (∑ n ∈ Finset.range 3, R.coins.real (changesAt R (excluding A₂) 1 n)) with less | less
  · refine ⟨excluding A₂, excluding B, s₂, s₃, ?_⟩
    calc ENNReal.ofReal (9 / 4)
        ≤ ENNReal.ofReal (∑ n ∈ Finset.range 3, R.coins.real (changesAt R (excluding B) 2 n) +
            2 * ∑ n ∈ Finset.range 3, R.coins.real (changesAt R (excluding A₂) 1 n)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
            (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => measureReal_nonneg)),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr <;> exact ofReal_sum_changesAt_le R _ _ _
  · refine ⟨excluding A₁, excluding B, s₁, s₃, ?_⟩
    calc ENNReal.ofReal (9 / 4)
        ≤ ENNReal.ofReal (∑ n ∈ Finset.range 3, R.coins.real (changesAt R (excluding B) 2 n) +
            2 * ∑ n ∈ Finset.range 2, R.coins.real (changesAt R (excluding A₁) 1 n)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
            (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => measureReal_nonneg)),
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr <;> exact ofReal_sum_changesAt_le R _ _ _

theorem harmonicSum_eq_ofReal (n : ℕ) :
    harmonicSum n = ENNReal.ofReal (∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ))⁻¹) := by
  rw [harmonicSum, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

/-- **No agent with coins is best for one question and for two at once.**  The best possible values,
`H 2 - 1 = 1/2` and `H 4 - 1 = 13/12`, are each attained by some agent (`exact_price_with_coins`), but never
both by the same one. -/
theorem not_best_for_one_and_two (honest : NeverContradicts Exclusion.Holds id 2 R) :
    ¬ ((∀ L, Satisfiable Exclusion.Holds L → averageChanges R 1 L ≤ harmonicSum (2 ^ 1) - 1) ∧
      ∀ L, Satisfiable Exclusion.Holds L → averageChanges R 2 L ≤ harmonicSum (2 ^ 2) - 1) := by
  rintro ⟨best₁, best₂⟩
  obtain ⟨L₁, L₂, s₁, s₂, large⟩ := one_and_two_questions honest
  have value₁ : harmonicSum (2 ^ 1) - 1 = ENNReal.ofReal (1 / 2) := by
    rw [harmonicSum_eq_ofReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
    norm_num [Finset.sum_range_succ]
  have value₂ : harmonicSum (2 ^ 2) - 1 = ENNReal.ofReal (13 / 12) := by
    rw [harmonicSum_eq_ofReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
    norm_num [Finset.sum_range_succ]
  have small : averageChanges R 2 L₂ + 2 * averageChanges R 1 L₁ ≤ ENNReal.ofReal (25 / 12) := by
    calc _ ≤ ENNReal.ofReal (13 / 12) + 2 * ENNReal.ofReal (1 / 2) := by
          gcongr
          · exact (best₂ L₂ s₂).trans value₂.le
          · exact (best₁ L₁ s₁).trans value₁.le
      _ = ENNReal.ofReal (25 / 12) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have := large.trans small
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

end TwoQuestions

end Mettapedia.Logic.WorldModel.DefiniteViews
