module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Anonymity

/-!
# What a glance costs

`Anonymity` gives the exact price of being watched: `H n₁ + H n₂ + … - 1` for visible classes of these sizes.  Here
is what this means.

* To show more costs more (`classPrice_refine`), and for a given number of pictures and classes the price is higher the
  more equal the classes are (`harmonicSum_exchange`): it is cheap to single out a few pictures and dear to divide all
  pictures evenly.
* If a source sees nothing the price is `H N - 1` (`classPrice_of_alike`); if it sees everything it is `N - 1`
  (`classPrice_of_injective`), as without coins.
* Of `m` yes/no questions let the answers to `b` be visible.  The price is `2 ^ b * H (2 ^ (m - b)) - 1`
  (`classPrice_visible_answers`): every visible answer doubles it, and every hidden one adds less than one for each
  visible class.
* `exact_price_of_visible_answers` says so for agents with coins that answer questions.
* **Who chooses last** (`worst_average_and_average_worst`).  Coins help only if the source is chosen before they fall.
  The same agent that pays `H N - 1` on average on the source that is worst for it pays `N - 1` on average if the worst
  source is chosen for each outcome of its coins, and so does everybody else (`exists_source_for_each_outcome`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory
open scoped ENNReal

universe uW uL uA uP uK uK' uT uO

/-! ## Harmonic numbers -/

/-- **What two classes exchange.**  A class of size `s` that grows by `d` gains at least as much as a larger one. -/
theorem harmonicSum_exchange {s n : ℕ} (le : s ≤ n) (d : ℕ) :
    harmonicSum (n + d) + harmonicSum s ≤ harmonicSum n + harmonicSum (s + d) := by
  have grow (k : ℕ) : harmonicSum (k + d) = harmonicSum k + ∑ i ∈ Finset.range d, ((k + i + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    Finset.sum_range_add _ _ _
  rw [grow n, grow s, add_assoc, add_comm (harmonicSum s)]
  refine add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun i _ => ENNReal.inv_le_inv.mpr ?_) le_rfl)
  exact_mod_cast (by omega : s + i + 1 ≤ n + i + 1)

@[simp] theorem harmonicSum_zero : harmonicSum 0 = 0 := by simp [harmonicSum]

@[simp] theorem harmonicSum_one : harmonicSum 1 = 1 := by simp [harmonicSum]

theorem harmonicSum_add_le (a b : ℕ) : harmonicSum (a + b) ≤ harmonicSum a + harmonicSum b := by
  simpa using harmonicSum_exchange (Nat.zero_le a) b

section Classes

/-- The value, for any way to decide which class a picture belongs to. -/
theorem classPrice_eq {α : Type uP} {κ : Type uK} [Fintype κ] [DecidableEq κ] (cls : α → κ) (S : Finset α) :
    classPrice cls S = ∑ c, harmonicSum (S.filter fun p => cls p = c).card := by
  rw [classPrice]
  congr!

variable {α : Type uP} {κ : Type uK} {κ' : Type uK'} [Fintype κ] [Fintype κ']

/-- **To show more costs more.** -/
theorem classPrice_refine {fine : α → κ'} {coarse : α → κ} (merge : κ' → κ) (same : ∀ p, coarse p = merge (fine p))
    (S : Finset α) : classPrice coarse S ≤ classPrice fine S := by
  classical
  have parts (c : κ) : (S.filter fun p => coarse p = c).card =
      ∑ c' ∈ Finset.univ.filter (fun c' => merge c' = c), (S.filter fun p => fine p = c').card := by
    rw [← Finset.card_biUnion fun a _ b _ different => Finset.disjoint_left.mpr fun p ha hb =>
      different ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, same]
    exact ⟨fun ⟨inside, equal⟩ => ⟨_, equal, inside, rfl⟩, fun ⟨_, equal, inside, here⟩ => ⟨inside, here ▸ equal⟩⟩
  calc classPrice coarse S = ∑ c, harmonicSum (S.filter fun p => coarse p = c).card := classPrice_eq _ _
    _ ≤ ∑ c, ∑ c' ∈ Finset.univ.filter (fun c' => merge c' = c), harmonicSum (S.filter fun p => fine p = c').card := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [parts]
        exact Finset.le_sum_of_subadditive _ harmonicSum_zero.le harmonicSum_add_le _ _
    _ = ∑ c', harmonicSum (S.filter fun p => fine p = c').card := Finset.sum_fiberwise _ _ _
    _ = classPrice fine S := (classPrice_eq _ _).symm

/-- All pictures look alike: the price of coins that nobody sees. -/
theorem classPrice_of_alike {cls : α → κ} {S : Finset α} (alike : ∀ p ∈ S, ∀ q ∈ S, cls p = cls q) :
    classPrice cls S = harmonicSum S.card := by
  classical
  obtain rfl | ⟨p, member⟩ := S.eq_empty_or_nonempty
  · simp [classPrice]
  · rw [classPrice, Finset.sum_eq_single (cls p)]
    · rw [Finset.filter_true_of_mem fun q inside => alike q inside p member]
    · intro c _ other
      rw [Finset.filter_false_of_mem fun q inside equal => other (equal.symm.trans (alike q inside p member))]
      simp
    · exact fun none => absurd (Finset.mem_univ _) none

/-- Every picture is seen: the price without coins. -/
theorem classPrice_of_injective {cls : α → κ} {S : Finset α} (injective : Set.InjOn cls S) :
    classPrice cls S = S.card := by
  classical
  have each (c : κ) : harmonicSum (S.filter fun p => cls p = c).card = if c ∈ S.image cls then 1 else 0 := by
    split
    · next inside =>
      obtain ⟨p, member, rfl⟩ := Finset.mem_image.mp inside
      have only : S.filter (fun q => cls q = cls p) = {p} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨here, same⟩ => injective here member same, fun equal => by rw [equal]; exact ⟨member, rfl⟩⟩
      rw [only, Finset.card_singleton, harmonicSum_one]
    · next outside =>
      rw [Finset.filter_false_of_mem fun p member equal => outside (Finset.mem_image.mpr ⟨p, member, equal⟩)]
      simp
  calc classPrice cls S = ∑ c, harmonicSum (S.filter fun p => cls p = c).card := classPrice_eq _ _
    _ = S.card := by
        rw [Finset.sum_congr rfl fun c _ => each c, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, Finset.card_image_of_injOn injective, nsmul_one]

end Classes

/-- **Without coins there is nothing to hide.**  Against an agent without coins a source needs to see nothing: it can
find out by itself what the agent holds.  So it makes the picture change `N - 1` times if `N` pictures are possible. -/
theorem exists_source_without_coins {World : Type uW} {Law : Type uL} {α : Type uP} [Fintype α] [Nonempty World]
    {Sat : World → Law → Prop} {picture : World → α} {exclude : α → Law} {nothing : Law}
    (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing) (hold : List Law → α)
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty → hold laws ∈ remaining Sat picture laws) :
    ∃ source : List Law → Law, Satisfiable Sat (sourceOf source) ∧
      ((remaining Sat picture []).card : ℕ∞) ≤
        {n | hold (history (sourceOf source) (n + 1)) ≠ hold (history (sourceOf source) n)}.encard + 1 := by
  let see (pictures : List α) : Option α := pictures.getLast?
  have finds : FindsOut see (id : α → α) := fun s => ⟨0, fun past past' x y _ _ same => by
    simpa [see] using same 0 le_rfl⟩
  obtain ⟨source, satisfiable, bound⟩ := exists_source_for_watched (μ := Measure.dirac ()) (hold := fun _ => hold)
    excludes idle finds (fun _ _ => MeasurableSpace.measurableSet_top)
    fun laws some => Eventually.of_forall fun _ => honest laws some
  refine ⟨fun laws => source laws (seenDuring see hold laws), satisfiable hold, ?_⟩
  rw [classPrice_of_injective Function.injective_id.injOn, averageWatched, lintegral_dirac] at bound
  exact ENat.toENNReal_le.mp (by simpa [watched] using bound)

/-! ## Who chooses last -/

section ChoosesLast

variable {World : Type uW} {Law : Type uL} {α : Type uP} [Fintype α] {Ω : Type uO} {Sat : World → Law → Prop}
  {picture : World → α} {exclude : α → Law} {nothing : Law}

/-- How often the picture changes if these laws are told. -/
noncomputable def changesOn (hold : List Law → α) (L : ℕ → Law) : ℕ∞ :=
  {n | hold (history L (n + 1)) ≠ hold (history L n)}.encard

/-- **Whoever changes only when it must changes at most `N - 1` times**, in every single run. -/
theorem changesOn_add_one_le {hold : List Law → α}
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty → hold laws ∈ remaining Sat picture laws)
    (keeps : ∀ laws law, hold laws ∈ remaining Sat picture (laws ++ [law]) → hold (laws ++ [law]) = hold laws)
    {L : ℕ → Law} (soFar : SatisfiableSoFar Sat L) :
    changesOn hold L + 1 ≤ (remaining Sat picture []).card := by
  have some (n : ℕ) : (remaining Sat picture (history L n)).Nonempty :=
    let ⟨w, still⟩ := soFar n
    ⟨picture w, mem_remaining.mpr ⟨w, still, rfl⟩⟩
  have next (n : ℕ) : history L (n + 1) = history L n ++ [L n] := by simp [history, List.range_succ]
  have shrink (n : ℕ) : remaining Sat picture (history L (n + 1)) ⊆ remaining Sat picture (history L n) := by
    rw [next]
    exact remaining_append_subset Sat picture _ _
  have first : (remaining Sat picture (history L 0)).card = (remaining Sat picture []).card := by simp [history]
  have mono : Monotone fun n => (remaining Sat picture []).card - (remaining Sat picture (history L n)).card :=
    monotone_nat_of_le_succ fun n => Nat.sub_le_sub_left (Finset.card_le_card (shrink n)) _
  have below (n : ℕ) : (remaining Sat picture []).card - (remaining Sat picture (history L n)).card ≤
      (remaining Sat picture []).card - 1 := Nat.sub_le_sub_left (Finset.card_pos.mpr (some n)) _
  have few : changesOn hold L ≤ ((remaining Sat picture []).card - 1 : ℕ) := by
    refine le_trans (encard_le_encard ?_) (encard_changes_le mono below)
    intro n changed same
    refine changed ?_
    -- if no picture is lost, the one that is held is still possible
    have size : (remaining Sat picture (history L n)).card ≤ (remaining Sat picture []).card := by
      rw [← first]
      exact Finset.card_le_card (antitone_nat_of_succ_le (f := fun n => remaining Sat picture (history L n)) shrink n.zero_le)
    have equal : remaining Sat picture (history L (n + 1)) = remaining Sat picture (history L n) := by
      refine Finset.eq_of_subset_of_card_le (shrink n) ?_
      have := Finset.card_le_card (shrink n)
      omega
    rw [next] at equal ⊢
    exact keeps _ _ (equal.symm ▸ honest _ (some n))
  have positive : 1 ≤ (remaining Sat picture []).card := by
    rw [← first]
    exact Finset.card_pos.mpr (some 0)
  calc changesOn hold L + 1 ≤ ((remaining Sat picture []).card - 1 : ℕ) + 1 := by gcongr
    _ = ((remaining Sat picture []).card - 1 + 1 : ℕ) := by push_cast; rfl
    _ = (remaining Sat picture []).card := by rw [Nat.sub_add_cancel positive]

/-- **Whoever knows the coins need not mind them.**  For every agent and every outcome of its coins there is a source on
which it changes its picture `N - 1` times. -/
theorem exists_source_for_each_outcome [Nonempty World] (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p)
    (idle : ∀ w, Sat w nothing) (hold : Ω → List Law → α)
    (honest : ∀ ω laws, (remaining Sat picture laws).Nonempty → hold ω laws ∈ remaining Sat picture laws) (ω : Ω) :
    ∃ L : ℕ → Law, Satisfiable Sat L ∧ ((remaining Sat picture []).card : ℕ∞) ≤ changesOn (hold ω) L + 1 :=
  let ⟨source, satisfiable, bound⟩ := exists_source_without_coins excludes idle (hold ω) (honest ω)
  ⟨sourceOf source, satisfiable, bound⟩

/-- **The worst average and the average of the worst cases.**  One agent with coins, `N` possible pictures, and nothing
of them is seen.  If the source is chosen before the coins fall, the worst average is `H N - 1`.  If it is chosen for
each outcome, the average is `N - 1`, and this is also the most that a single run can cost. -/
theorem worst_average_and_average_worst [Nonempty World] (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p)
    (idle : ∀ w, Sat w nothing) :
    ∃ hold : Numberings α → List Law → α,
      (∀ order laws, (remaining Sat picture laws).Nonempty → hold order laws ∈ remaining Sat picture laws) ∧
      (⨆ L : {L : ℕ → Law // SatisfiableSoFar Sat L}, ∫⁻ order, (changesOn (hold order) L : ℝ≥0∞) ∂uniformOrder α) + 1 =
        harmonicSum (remaining Sat picture []).card ∧
      (∫⁻ order, ⨆ L : {L : ℕ → Law // SatisfiableSoFar Sat L}, (changesOn (hold order) L : ℝ≥0∞) ∂uniformOrder α) + 1 =
        (remaining Sat picture []).card := by
  have : Nonempty α := ‹Nonempty World›.map picture
  have agent := anonymous_hiddenOrder Sat picture (place := fun _ : Unit => 0) (fun _ _ _ => rfl) fun _ : α => ()
  have value : classPrice (fun _ : α => ()) (remaining Sat picture []) = harmonicSum (remaining Sat picture []).card :=
    classPrice_of_alike fun _ _ _ _ => rfl
  obtain ⟨here⟩ := ‹Nonempty World›
  have : Nonempty {L : ℕ → Law // SatisfiableSoFar Sat L} :=
    ⟨fun _ => nothing, Satisfiable.soFar ⟨here, fun _ => idle here⟩⟩
  refine ⟨_, agent.honest, le_antisymm ?_ ?_, ?_⟩
  · -- a fixed source is one that sees nothing
    rw [← value, ENNReal.iSup_add]
    refine iSup_le fun L => ?_
    have bound := agent.averageWatched_add_one_le (see := fun _ : List α => ()) (fun _ _ _ _ _ _ _ => rfl)
      (fun laws _ => L.1 laws.length) fun order => by rw [watched_fixed]; exact L.2
    simpa only [averageWatched, watched_fixed, changesOn] using bound
  · obtain ⟨source, satisfiable, bound⟩ := exists_source_for_watched (μ := uniformOrder α)
      (see := fun _ : List α => ()) (cls := fun _ : α => ()) excludes idle (fun _ => ⟨0, fun _ _ _ _ _ _ _ => rfl⟩)
      (fun _ _ => MeasurableSet.of_discrete) fun laws some => Eventually.of_forall fun order => agent.honest order laws some
    rw [← value]
    refine bound.trans (add_le_add ?_ le_rfl)
    exact le_iSup_of_le ⟨watched (fun _ : List α => ()) source fun _ => picture here, (satisfiable _).soFar⟩ le_rfl
  · -- in every outcome the worst source costs the same
    set N := (remaining Sat picture []).card
    have positive : 1 ≤ N := Finset.card_pos.mpr ⟨picture here, mem_remaining.mpr ⟨here, by simp [mem_possible], rfl⟩⟩
    have each (order : Numberings α) : (⨆ L : {L : ℕ → Law // SatisfiableSoFar Sat L},
        (changesOn (hiddenOrder Sat picture (fun _ : Unit => 0) (fun _ : α => ()) order) L : ℝ≥0∞)) = (N - 1 : ℕ) := by
      refine le_antisymm (iSup_le fun L => ?_) ?_
      · have := ENat.le_sub_of_add_le_right ENat.one_ne_top
          (changesOn_add_one_le (agent.honest order) (agent.keeps order) L.2)
        exact (ENat.toENNReal_le.mpr this).trans_eq (by simp [N])
      · obtain ⟨L, satisfiable, bound⟩ := exists_source_for_each_outcome excludes idle _ agent.honest order
        refine le_iSup_of_le ⟨L, satisfiable.soFar⟩ ?_
        exact le_of_eq_of_le (by simp [N]) (ENat.toENNReal_le.mpr (tsub_le_iff_right.mpr bound))
    simp only [each, lintegral_const, measure_univ, mul_one]
    exact_mod_cast congrArg (Nat.cast (R := ℝ≥0∞)) (Nat.sub_add_cancel positive)

end ChoosesLast

/-! ## Four pictures -/

/-- Nothing is seen: `H 4 - 1 = 13/12`. -/
theorem four_alike : classPrice (![0, 0, 0, 0] : Fin 4 → Fin 1) Finset.univ = harmonicSum 4 := by
  rw [classPrice_eq, Fin.sum_univ_one]
  rfl

/-- One picture is singled out: `H 3 + H 1 - 1 = 11/6`. -/
theorem four_three_one :
    classPrice (![0, 0, 0, 1] : Fin 4 → Fin 2) Finset.univ = harmonicSum 3 + harmonicSum 1 := by
  rw [classPrice_eq, Fin.sum_univ_two]
  rfl

/-- The same number of classes, evenly divided: `2 * H 2 - 1 = 2`. -/
theorem four_two_two :
    classPrice (![0, 0, 1, 1] : Fin 4 → Fin 2) Finset.univ = harmonicSum 2 + harmonicSum 2 := by
  rw [classPrice_eq, Fin.sum_univ_two]
  rfl

/-- Everything is seen: `4 - 1 = 3`. -/
theorem four_apart : classPrice (id : Fin 4 → Fin 4) Finset.univ = 4 := by
  simpa using classPrice_of_injective (cls := (id : Fin 4 → Fin 4)) (S := Finset.univ) Function.injective_id.injOn

/-- The numbers themselves. -/
theorem four_values : harmonicSum 4 - 1 = 13 / 12 ∧ harmonicSum 3 + harmonicSum 1 - 1 = 11 / 6 ∧
    harmonicSum 2 + harmonicSum 2 - 1 = 2 := by
  have value (n : ℕ) : harmonicSum n = ENNReal.ofReal (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)⁻¹) := by
    rw [harmonicSum, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have fraction (a b : ℕ) (positive : 0 < b) : (a : ℝ≥0∞) / b = ENNReal.ofReal ((a : ℝ) / b) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast positive), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rw [value, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ zero_le_one,
      show (13 / 12 : ℝ≥0∞) = ENNReal.ofReal ((13 : ℝ) / 12) from mod_cast fraction 13 12 (by norm_num)]
    congr 1
    norm_num [Finset.sum_range_succ]
  · rw [value, value, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_sub _ zero_le_one,
      show (11 / 6 : ℝ≥0∞) = ENNReal.ofReal ((11 : ℝ) / 6) from mod_cast fraction 11 6 (by norm_num)]
    congr 1
    norm_num [Finset.sum_range_succ]
  · rw [value, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_sub _ zero_le_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    congr 1
    norm_num [Finset.sum_range_succ]

/-! ## Visible and hidden answers -/

section Answers

/-- The answers to the first `b` questions. -/
def visible {A : Type uA} (b k : ℕ) (p : Fin (b + k) → A) (i : Fin b) : A := p (Fin.castAdd k i)

/-- **Every visible answer doubles the price**, and the hidden ones count only by a harmonic number. -/
theorem classPrice_visible_answers (b k : ℕ) :
    classPrice (visible (A := Bool) b k) Finset.univ = 2 ^ b * harmonicSum (2 ^ k) := by
  have size (c : Fin b → Bool) : (Finset.univ.filter fun p => visible b k p = c).card = 2 ^ k := by
    have injective : Function.Injective fun q : Fin k → Bool => Fin.append c q := fun q q' same => by
      funext i
      simpa using congrFun same (Fin.natAdd b i)
    have all : (Finset.univ.filter fun p => visible b k p = c) =
        (Finset.univ : Finset (Fin k → Bool)).image fun q => Fin.append c q := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro rfl
        refine ⟨fun i => p (Fin.natAdd b i), funext fun i => ?_⟩
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]
          rfl
        · rw [Fin.append_right]
      · rintro ⟨q, rfl⟩
        funext i
        exact Fin.append_left c q i
    rw [all, Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [classPrice_eq, Finset.sum_congr rfl fun c _ => by rw [size c], Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  norm_cast

variable {Law : Type uL}

/-- The first `m` answers of an agent with coins, as a picture. -/
def RandomAgent.picture {A : ℕ → Type uA} (R : RandomAgent.{uL, uA, uO} Law A) (m : ℕ) (outcome : R.Outcome)
    (laws : List Law) : ∀ i : Fin m, A i := beginning m (R.agent outcome laws)

/-- **The exact price of `b + k` yes/no questions if the answers to the first `b` can be seen** by a source that
reacts, at once or with any delay `d`: `2 ^ b * H (2 ^ k) - 1` changes of the picture on average. -/
theorem exact_price_of_visible_answers (b k d : ℕ) :
    (∃ R : RandomAgent.{0, 0, 0} (Exclusion fun _ => Bool) fun _ => Bool,
      NeverContradicts Exclusion.Holds id (b + k) R ∧
        ∀ source : List (Exclusion fun _ => Bool) → List (Option (Fin b → Bool)) → Exclusion fun _ => Bool,
          (∀ outcome, SatisfiableSoFar Exclusion.Holds
            (watched (delayed (visible b k) d) source (R.picture (b + k) outcome))) →
          averageWatched R.coins (delayed (visible b k) d) source (R.picture (b + k)) + 1 ≤
            2 ^ b * harmonicSum (2 ^ k)) ∧
    ∀ R : RandomAgent.{0, 0, uO} (Exclusion fun _ => Bool) fun _ => Bool,
      NeverContradicts Exclusion.Holds id (b + k) R →
        ∃ source : List (Exclusion fun _ => Bool) → List (Option (Fin b → Bool)) → Exclusion fun _ => Bool,
          (∀ outcome, Satisfiable Exclusion.Holds
            (watched (delayed (visible b k) d) source (R.picture (b + k) outcome))) ∧
          2 ^ b * harmonicSum (2 ^ k) ≤
            averageWatched R.coins (delayed (visible b k) d) source (R.picture (b + k)) + 1 := by
  classical
  let Picture : Type := Fin (b + k) → Bool
  let extend (p : Picture) (q : ℕ) : Bool := if less : q < b + k then p ⟨q, less⟩ else false
  have extended (p : Picture) : beginning (A := fun _ => Bool) (b + k) (extend p) = p := by
    funext i
    simp [beginning, extend]
  have everything : remaining Exclusion.Holds (beginning (A := fun _ => Bool) (b + k)) [] = Finset.univ :=
    Finset.eq_univ_of_forall fun p => mem_remaining.mpr ⟨extend p, by simp [mem_possible], extended p⟩
  have excludes (w : ℕ → Bool) (p : Picture) : Exclusion.Holds w (Exclusion.first (A := fun _ => Bool) p) ↔
      beginning (A := fun _ => Bool) (b + k) w ≠ p := Iff.rfl
  have price := exact_price_of_being_watched (Sat := Exclusion.Holds)
    (picture := beginning (A := fun _ => Bool) (b + k)) (nothing := Exclusion.nothing) excludes (fun _ => trivial) (blind_delayed (visible b k) d) (findsOut_delayed (visible b k) d)
  rw [everything, classPrice_visible_answers] at price
  obtain ⟨⟨hold, honest, cheap⟩, dear⟩ := price
  constructor
  · let R : RandomAgent.{0, 0, 0} (Exclusion fun _ => Bool) fun _ => Bool :=
      { Outcome := Numberings Picture
        coins := uniformOrder Picture
        agent := fun outcome laws => extend (hold outcome laws)
        measurable := fun _ _ _ => MeasurableSet.of_discrete }
    have same : R.picture (b + k) = hold := funext fun outcome => funext fun laws => extended _
    refine ⟨R, fun laws nonempty => Eventually.of_forall fun outcome => ?_, ?_⟩
    · have some : (remaining Exclusion.Holds (beginning (A := fun _ => Bool) (b + k)) laws).Nonempty := by
        obtain ⟨w, member⟩ := nonempty
        exact ⟨_, mem_remaining.mpr ⟨w, member, rfl⟩⟩
      obtain ⟨w, member, equal⟩ := mem_remaining.mp (honest outcome laws some)
      exact ⟨w, member, equal.trans (extended _).symm⟩
    · intro source soFar
      rw [same] at soFar ⊢
      exact cheap source soFar
  · intro R honest
    obtain ⟨source, satisfiable, enough⟩ := dear R.coins (R.picture (b + k))
      (fun laws p => by
        have : {outcome | R.picture (b + k) outcome laws = p} =
            ⋂ i : Fin (b + k), {outcome | R.agent outcome laws i = p i} := by
          ext outcome
          simp only [mem_iInter]
          exact funext_iff
        rw [this]
        exact MeasurableSet.iInter fun i => R.measurable _ _ _)
      (fun laws some => (honest laws (by
        obtain ⟨p, member⟩ := some
        obtain ⟨w, member, _⟩ := mem_remaining.mp member
        exact ⟨w, member⟩)).mono fun outcome ⟨w, member, equal⟩ => mem_remaining.mpr ⟨w, member, equal⟩)
    exact ⟨source, fun outcome => satisfiable _, enough⟩

end Answers

end Mettapedia.Logic.WorldModel.DefiniteViews
