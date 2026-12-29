module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Reconstruction
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The price of a small private memory

Suppose everything about an agent is known: its program, the laws, and whatever it says.  Only a private state with `B`
values is its own.  Whoever knows the public part then leaves at most `B` pictures open.  How stable can such an agent
be against a source that uses all that is public?

* `exists_source_for_small_memory`: however the agent uses its state, its coins and its speech, some source makes it
  change its picture at least `1/2 + 1/3 + … + 1/B + (N - B)/B` times on average, where `N` is the number of pictures
  (`memoryPrice`, which counts one more).  The source may hear everything late.
* `exists_source_for_covers`: the same holds for an agent that has to look up in public what it relies on, and looks up
  at most `B` pictures each time, its own among them.
* `publicSlots_pay`: this is attained.  Everybody can see `B` slots with a possible picture in each.  A slot that loses
  its picture is refilled from the others by a public rule.  Private is only *which slot counts*.  A law hits it with
  probability `1/B` as long as slots can be refilled.
* `memoryPrice_le_packed`: a division of the pictures into fixed classes of size `B` is dearer, by a factor that grows
  like `H B`.  What is public does better if it moves with the laws.
* `card_le_mul_memoryPrice`: to pay at most `c` changes, the private state must have at least `N / (c + 1)` values.  So
  hardly any of the `log N` bits that name the picture can be given away.

In the theorem of the exact price the source of the upper bound is a function of the laws.  That is no restriction, since
the slots, and all else that is public there, are functions of the laws too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uW uL uP uS uO

/-! ## The number -/

section Number

/-- What `n` pictures are worth to a source that leaves at most `B` of them open: `1/1 + 1/2 + … + 1/B`, and from then
on `1/B` for each. -/
noncomputable def memoryPrice (B n : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range n, ((min (i + 1) B : ℕ) : ℝ≥0∞)⁻¹

@[simp] theorem memoryPrice_zero (B : ℕ) : memoryPrice B 0 = 0 := by simp [memoryPrice]

theorem memoryPrice_succ (B n : ℕ) : memoryPrice B (n + 1) = memoryPrice B n + ((min (n + 1) B : ℕ) : ℝ≥0∞)⁻¹ :=
  Finset.sum_range_succ _ _

theorem memoryPrice_mono (B : ℕ) : Monotone (memoryPrice B) := fun _ _ le =>
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr le)

/-- A larger memory is never dearer. -/
theorem memoryPrice_anti (n : ℕ) : Antitone fun B => memoryPrice B n := fun _ _ le =>
  Finset.sum_le_sum fun _ _ => ENNReal.inv_le_inv.mpr (by exact_mod_cast min_le_min_left _ le)

/-- Whoever can keep the whole picture private pays the harmonic number. -/
theorem memoryPrice_of_le {B n : ℕ} (le : n ≤ B) : memoryPrice B n = harmonicSum n :=
  Finset.sum_congr rfl fun i member => by
    rw [min_eq_left ((Nat.succ_le_of_lt (Finset.mem_range.mp member)).trans le)]

/-- Beyond `B` pictures each one costs `1/B`. -/
theorem memoryPrice_add (B d : ℕ) : memoryPrice B (B + d) = harmonicSum B + d * (B : ℝ≥0∞)⁻¹ := by
  induction d with
  | zero => simp [memoryPrice_of_le]
  | succ d ih =>
    rw [← Nat.add_assoc, memoryPrice_succ, ih, min_eq_right (by omega)]
    push_cast
    ring

/-- Without a private state every law hits. -/
theorem memoryPrice_one (n : ℕ) : memoryPrice 1 n = n := by simp [memoryPrice]

theorem one_le_memoryPrice {B n : ℕ} (positive : 0 < B) (some : 0 < n) : 1 ≤ memoryPrice B n := by
  refine le_trans (le_of_eq ?_) (memoryPrice_mono B (show 1 ≤ n from some))
  rw [memoryPrice_of_le positive]
  simp [harmonicSum]

/-- To lose some of `k` pictures at once is no dearer than to lose them one by one. -/
theorem lost_div_add_memoryPrice_le (B : ℕ) {k k' : ℕ} (le : k' ≤ k) :
    ((k - k' : ℕ) : ℝ≥0∞) * ((min k B : ℕ) : ℝ≥0∞)⁻¹ + memoryPrice B k' ≤ memoryPrice B k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left, memoryPrice, memoryPrice, Finset.sum_range_add, add_comm]
  refine add_le_add le_rfl ?_
  calc (d : ℝ≥0∞) * ((min (k' + d) B : ℕ) : ℝ≥0∞)⁻¹
      = ∑ _i ∈ Finset.range d, ((min (k' + d) B : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range d, ((min (k' + i + 1) B : ℕ) : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun i member => ENNReal.inv_le_inv.mpr ?_
        have := Finset.mem_range.mp member
        exact_mod_cast min_le_min_right B (by omega : k' + i + 1 ≤ k' + d)

/-- **Hardly anything can be given away.**  `memoryPrice` counts one more than the changes.  So to pay at most `c` changes, the
private state must have at least `n / (c + 1)` values. -/
theorem card_le_mul_memoryPrice {B n : ℕ} (positive : 0 < B) : (n : ℝ≥0∞) ≤ B * memoryPrice B n := by
  have nonzero : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast positive.ne'
  calc (n : ℝ≥0∞) = B * ∑ _i ∈ Finset.range n, (B : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm,
          ENNReal.mul_inv_cancel nonzero (ENNReal.natCast_ne_top _), mul_one]
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun i _ =>
        ENNReal.inv_le_inv.mpr (by exact_mod_cast min_le_right (i + 1) B)) _

/-- One more picture in filled classes. -/
theorem packed_succ {B : ℕ} (positive : 0 < B) (n : ℕ) :
    packed B (n + 1) = packed B n + ((n % B + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have split := Nat.div_add_mod n B
  have rest := Nat.mod_lt n positive
  set q := n / B
  set r := n % B
  have total : n + 1 = r + 1 + B * q := by omega
  unfold packed
  rw [total, Nat.add_mul_div_left _ _ positive, Nat.add_mul_mod_self_left]
  change _ = (q : ℝ≥0∞) * harmonicSum B + harmonicSum r + ((r + 1 : ℕ) : ℝ≥0∞)⁻¹
  rcases Nat.lt_or_ge (r + 1) B with less | more
  · rw [Nat.div_eq_of_lt less, Nat.mod_eq_of_lt less, zero_add, harmonicSum_succ, add_assoc]
  · have equal : r + 1 = B := by omega
    rw [equal, Nat.div_self positive, Nat.mod_self, ← equal, harmonicSum_succ, harmonicSum_zero]
    push_cast
    ring

/-- **Fixed classes are dearer than slots that move.** -/
theorem memoryPrice_le_packed {B : ℕ} (positive : 0 < B) (n : ℕ) : memoryPrice B n ≤ packed B n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [memoryPrice_succ, packed_succ positive]
    refine add_le_add ih (ENNReal.inv_le_inv.mpr ?_)
    have := Nat.mod_lt n positive
    have := Nat.mod_le n B
    exact_mod_cast (by omega : n % B + 1 ≤ min (n + 1) B)

/-- For four pictures and one private bit: `5/2 - 1` changes with moving slots, `3 - 1` with two fixed pairs. -/
theorem slots_beat_pairs : memoryPrice 2 4 = 5 / 2 ∧ packed 2 4 = 3 := by
  have two : harmonicSum 2 = 3 / 2 := by
    rw [harmonicSum_succ, harmonicSum_succ, harmonicSum_zero]
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  constructor
  · have split := memoryPrice_add 2 2
    rw [two] at split
    refine split.trans ?_
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  · rw [packed, two, show 4 / 2 = 2 from rfl, show 4 % 2 = 0 from rfl, harmonicSum_zero, add_zero]
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp ?_
    norm_num

end Number

/-! ## No small memory pays less -/

section LowerBound

variable {World : Type uW} {Law : Type uL} {α : Type uP} {σ : Type uS} [Fintype α] {Ω : Type uO} [MeasurableSpace Ω]
  {Sat : World → Law → Prop} {picture : World → α} {exclude : α → Law} {nothing : Law} {μ : Measure Ω}

/-- What is said becomes known `d` stages later. -/
def late (d : ℕ) (say : List Law → σ) (laws : List Law) : Option σ :=
  if d ≤ laws.length then some (say (laws.take (laws.length - d))) else none

/-- After `d` more stages everything is known that had been said before. -/
theorem said_of_late (d : ℕ) (say : List Law → σ) (before : List Law) (nothing : Law) :
    ((during (late d say) (before ++ List.replicate d nothing)).drop d).reduceOption = during say before := by
  have shape : (during (late d say) (before ++ List.replicate d nothing)).drop d = (during say before).map some := by
    refine List.ext_getElem (by simp; omega) fun n one two => ?_
    have small : n ≤ before.length := by simpa [Nat.lt_succ_iff] using two
    simp only [during, late, List.getElem_drop, List.getElem_map, List.getElem_range, List.length_take,
      List.length_append, List.length_replicate]
    rw [min_eq_left (by omega), ite_eq_left (by omega), List.take_take, Nat.add_sub_cancel_left,
      min_eq_left (by omega), List.take_append_of_le_length small]
  rw [shape, List.reduceOption, List.filterMap_map]
  simp

/-- If finitely or countably many things can be said, whatever is made of them is an event. -/
theorem measurableSet_during [Countable σ] {say : Ω → List Law → σ}
    (measurable : ∀ laws s, MeasurableSet {ω | say ω laws = s}) (laws : List Law) (P : List σ → Prop) :
    MeasurableSet {ω | P (during (say ω) laws)} := by
  have each (s : List σ) : MeasurableSet {ω | during (say ω) laws = s} := by
    have parts : {ω | during (say ω) laws = s} =
        ⋂ n : Fin (laws.length + 1), {ω | some (say ω (laws.take n)) = s[(n : ℕ)]?} ∩ {_ω | s.length = laws.length + 1} := by
      ext ω
      simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro rfl n
        refine ⟨?_, by simp⟩
        rw [during, List.getElem?_map, List.getElem?_range n.isLt]
        rfl
      · intro all
        refine List.ext_getElem? fun n => ?_
        by_cases less : n < laws.length + 1
        · rw [← (all ⟨n, less⟩).1, during, List.getElem?_map, List.getElem?_range less]
          rfl
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [(all 0).2]; omega)]
    rw [parts]
    refine MeasurableSet.iInter fun n => MeasurableSet.inter ?_ (MeasurableSet.const _)
    cases value : s[(n : ℕ)]? with
    | none => simp
    | some t => simpa using measurable (laws.take n) t
  have union : {ω | P (during (say ω) laws)} = ⋃ s ∈ {s | P s}, {ω | during (say ω) laws = s} := by
    ext ω
    simp
  rw [union]
  exact MeasurableSet.biUnion (to_countable _) fun s _ => each s

/-- **No small memory pays less.**  Let the picture be determined by the laws, by what the agent has said, and by a
private state with `B` values; the state may depend on the whole past and on any coins.  Then some source that hears
everything the agent says, `d` stages late, makes it change its picture at least `memoryPrice B N - 1` times on
average. -/
theorem exists_source_for_small_memory [Nonempty World] [IsProbabilityMeasure μ]
    (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing)
    {hold : Ω → List Law → α} (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p})
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty →
      ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws)
    {say : Ω → List Law → σ} (heard : ∀ laws (P : List σ → Prop), MeasurableSet {ω | P (during (say ω) laws)})
    {B : ℕ} {state : Ω → List Law → Fin B} {read : List Law → List σ → Fin B → α}
    (reads : ∀ ω laws, hold ω laws = read laws (during (say ω) laws) (state ω laws)) (d : ℕ) :
    ∃ source : List Law → List (Option σ) → Law,
      (∀ known : List Law → Option σ, Satisfiable Sat (sourceOf fun laws => source laws (during known laws))) ∧
        memoryPrice B (remaining Sat picture []).card ≤
          averageKnown μ (fun ω => late d (say ω)) source hold + 1 := by
  classical
  have positive : 0 < B := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
    exact (state ω []).pos
  refine exists_source_of_suspected (μ := μ) excludes idle measurable honest (worth := fun S => memoryPrice B S.card)
    (fun S single => ?_) fun before many => ?_
  · simp only [single]
    rw [memoryPrice_of_le positive]
    simp [harmonicSum]
  set S := remaining Sat picture before with hS
  obtain ⟨p₀, inside₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  -- what the public part leaves open
  let left (said : List σ) : Finset α := S ∩ Finset.univ.image (read before said)
  let suspect (said : List σ) : Finset α := if (left said).Nonempty then left said else {p₀}
  have few (said : List σ) : (suspect said).card ≤ min S.card B := by
    simp only [suspect]
    split
    · refine le_min (Finset.card_le_card Finset.inter_subset_left) ?_
      calc (left said).card ≤ (Finset.univ.image (read before said)).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ B := by simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin B))) (f := read before said)
    · rw [Finset.card_singleton]
      exact le_min (by omega) positive
  have someone (said : List σ) : (suspect said).Nonempty := by
    simp only [suspect]
    split
    · assumption
    · exact Finset.singleton_nonempty p₀
  have possible (said : List σ) : suspect said ⊆ S := by
    simp only [suspect]
    split
    · exact Finset.inter_subset_left
    · exact Finset.singleton_subset_iff.mpr inside₀
  refine ⟨d, fun known => suspect ((known.drop d).reduceOption), ?_, fun ω inside _ => ?_, fun ω => someone _,
    fun ω p member => ?_⟩
  · intro C
    simp only [said_of_late]
    exact heard before fun said => suspect said = C
  · simp only [said_of_late]
    have member : hold ω before ∈ left (during (say ω) before) :=
      Finset.mem_inter.mpr ⟨inside, by rw [reads]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    simp only [suspect]
    rw [ite_eq_left ⟨_, member⟩]
    exact member
  · have inS := possible _ member
    refine ⟨inS, ?_⟩
    obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨p, inS⟩).ne'
    rw [Finset.card_erase_of_mem inS, size, Nat.succ_sub_one, memoryPrice_succ]
    refine add_le_add le_rfl (ENNReal.inv_le_inv.mpr ?_)
    have := few ((during (late d (say ω)) (before ++ List.replicate d nothing)).drop d).reduceOption
    rw [size] at this
    exact_mod_cast this

/-- **To hide among what is looked up.**  Let the agent look up some pictures at every stage, at most `B` and its own
among them, and let the source see which.  Then the same holds: what is seen leaves at most `B` pictures open. -/
theorem exists_source_for_covers [Nonempty World] [IsProbabilityMeasure μ]
    (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing)
    {hold : Ω → List Law → α} (measurable : ∀ laws p, MeasurableSet {ω | hold ω laws = p})
    (honest : ∀ laws, (remaining Sat picture laws).Nonempty →
      ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws)
    {cover : Ω → List Law → Finset α}
    (seen : ∀ laws (P : List (Finset α) → Prop), MeasurableSet {ω | P (during (cover ω) laws)})
    (own : ∀ ω laws, hold ω laws ∈ cover ω laws) {B : ℕ} (few : ∀ ω laws, (cover ω laws).card ≤ B) (d : ℕ) :
    ∃ source : List Law → List (Option (Finset α)) → Law,
      (∀ known : List Law → Option (Finset α),
        Satisfiable Sat (sourceOf fun laws => source laws (during known laws))) ∧
        memoryPrice B (remaining Sat picture []).card ≤
          averageKnown μ (fun ω => late d (cover ω)) source hold + 1 := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  -- the private state is the position of the picture among those that are looked up
  let state (ω : Ω) (laws : List Law) : Fin B :=
    ⟨(cover ω laws).equivFin ⟨_, own ω laws⟩, ((cover ω laws).equivFin ⟨_, own ω laws⟩).isLt.trans_le (few ω laws)⟩
  let pick (C : Finset α) (i : Fin B) : α := if h : (i : ℕ) < C.card then (C.equivFin.symm ⟨i, h⟩ : α) else hold ω₀ []
  refine exists_source_for_small_memory excludes idle measurable honest seen (state := state)
    (read := fun _ said => pick (said.getLast?.getD ∅)) (fun ω laws => ?_) d
  have last : (during (cover ω) laws).getLast?.getD ∅ = cover ω laws := by
    rw [during, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat, List.take_length]
    rfl
  rw [last]
  simp only [pick, state]
  rw [dite_eq_left ((cover ω laws).equivFin ⟨_, own ω laws⟩).isLt]
  exact (congrArg Subtype.val ((cover ω laws).equivFin.symm_apply_apply ⟨_, own ω laws⟩)).symm

end LowerBound

/-! ## Public slots and a private number -/

section Slots

variable {World : Type uW} {Law : Type uL} {α : Type uP} [Fintype α] {B : ℕ}

/-- `b` goes on from `a`: whatever is still possible stays in its slot, no picture is shown twice, and no slot stays
empty while a possible picture is missing. -/
structure Refills (a b : Fin B → Option α) (S : Finset α) : Prop where
  keeps : ∀ i p, a i = some p → p ∈ S → b i = some p
  possible : ∀ i p, b i = some p → p ∈ S
  once : ∀ i j p, b i = some p → b j = some p → i = j
  full : (∀ i, b i ≠ none) ∨ ∀ p ∈ S, ∃ i, b i = some p

theorem exists_refills (a : Fin B → Option α) (once : ∀ i j p, a i = some p → a j = some p → i = j) (S : Finset α) :
    ∃ b, Refills a b S := by
  classical
  let good (b : Fin B → Option α) : Prop := (∀ i p, a i = some p → p ∈ S → b i = some p) ∧
    (∀ i p, b i = some p → p ∈ S) ∧ ∀ i j p, b i = some p → b j = some p → i = j
  -- among all ways to go on take one that uses as many slots as possible
  have some_way : (Finset.univ.filter good).Nonempty := by
    refine ⟨fun i => (a i).filter (· ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · intro i p here inside
      simp [here, inside]
    · intro i p here
      simpa using (Option.filter_eq_some_iff.mp here).2
    · intro i j p here there
      exact once i j p (Option.filter_eq_some_iff.mp here).1 (Option.filter_eq_some_iff.mp there).1
  obtain ⟨b, member, most⟩ := (Finset.univ.filter good).exists_max_image
    (fun b => (Finset.univ.filter fun i => b i ≠ none).card) some_way
  obtain ⟨keeps, possible, unique⟩ := (Finset.mem_filter.mp member).2
  refine ⟨b, keeps, possible, unique, ?_⟩
  by_contra open'
  push Not at open'
  obtain ⟨⟨i₀, empty⟩, p₀, inside₀, missing⟩ := open'
  have better : good (Function.update b i₀ (some p₀)) := by
    refine ⟨fun i p here inside => ?_, fun i p here => ?_, fun i j p here there => ?_⟩
    · have other : i ≠ i₀ := fun equal => by
        have := keeps i p here inside
        rw [equal, empty] at this
        exact absurd this (by simp)
      rw [Function.update_of_ne other]
      exact keeps i p here inside
    · by_cases equal : i = i₀
      · subst equal
        rw [Function.update_self] at here
        exact Option.some.inj here ▸ inside₀
      · rw [Function.update_of_ne equal] at here
        exact possible i p here
    · by_cases one : i = i₀
      · by_cases two : j = i₀
        · rw [one, two]
        · subst one
          rw [Function.update_self] at here
          rw [Function.update_of_ne two, ← here] at there
          exact absurd there (missing j)
      · by_cases two : j = i₀
        · subst two
          rw [Function.update_self] at there
          rw [Function.update_of_ne one, ← there] at here
          exact absurd here (missing i)
        · rw [Function.update_of_ne one] at here
          rw [Function.update_of_ne two] at there
          exact unique i j p here there
  refine absurd (most _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, better⟩)) (not_le.mpr ?_)
  refine Finset.card_lt_card ⟨fun i member => ?_, fun back => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
    by_cases equal : i = i₀
    · subst equal; simp
    · rwa [Function.update_of_ne equal]
  · have := back (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp⟩)
    exact (Finset.mem_filter.mp this).2 empty

open Classical in
/-- The slots after a law: the emptied ones are refilled by a rule that everybody knows. -/
noncomputable def refill (a : Fin B → Option α) (S : Finset α) : Fin B → Option α :=
  if h : ∃ b, Refills a b S then h.choose else a

variable (Sat : World → Law → Prop) (picture : World → α)

/-- **The public slots** after these laws. -/
noncomputable def slots (B : ℕ) (laws : List Law) : Fin B → Option α :=
  laws.reverseRecOn (refill (fun _ => none) (remaining Sat picture []))
    fun before law a => refill a (remaining Sat picture (before ++ [law]))

open Classical in
/-- The slots that show something. -/
noncomputable def used (B : ℕ) (laws : List Law) : Finset (Fin B) :=
  Finset.univ.filter fun i => slots Sat picture B laws i ≠ none

variable {Sat picture}

theorem mem_used {laws : List Law} {i : Fin B} : i ∈ used Sat picture B laws ↔ slots Sat picture B laws i ≠ none := by
  simp [used]

theorem refills_refill {a : Fin B → Option α} (once : ∀ i j p, a i = some p → a j = some p → i = j) (S : Finset α) :
    Refills a (refill a S) S := by
  have h := exists_refills a once S
  rw [refill, dite_eq_left h]
  exact h.choose_spec

theorem slots_once (laws : List Law) :
    ∀ i j p, slots Sat picture B laws i = some p → slots Sat picture B laws j = some p → i = j := by
  induction laws using List.reverseRecOn with
  | nil =>
    rw [slots, List.reverseRecOn_nil]
    exact (refills_refill (by simp) _).once
  | append_singleton laws law ih =>
    rw [slots, List.reverseRecOn_concat]
    exact (refills_refill ih _).once

/-- What a law does to the slots. -/
theorem slots_concat (laws : List Law) (law : Law) :
    Refills (slots Sat picture B laws) (slots Sat picture B (laws ++ [law])) (remaining Sat picture (laws ++ [law])) := by
  have := refills_refill (slots_once (Sat := Sat) (picture := picture) (B := B) laws) (remaining Sat picture (laws ++ [law]))
  rwa [slots, slots, List.reverseRecOn_concat]

theorem slots_possible (laws : List Law) (i : Fin B) (p : α) (here : slots Sat picture B laws i = some p) :
    p ∈ remaining Sat picture laws := by
  induction laws using List.reverseRecOn with
  | nil =>
    rw [slots, List.reverseRecOn_nil] at here
    exact (refills_refill (by simp) _).possible i p here
  | append_singleton laws law _ => exact (slots_concat laws law).possible i p here

theorem slots_full (laws : List Law) :
    (∀ i, slots Sat picture B laws i ≠ none) ∨ ∀ p ∈ remaining Sat picture laws, ∃ i, slots Sat picture B laws i = some p := by
  induction laws using List.reverseRecOn with
  | nil =>
    rw [slots, List.reverseRecOn_nil]
    exact (refills_refill (by simp) _).full
  | append_singleton laws law _ => exact (slots_concat laws law).full

/-- All slots show something, or everything possible is shown. -/
theorem card_used (laws : List Law) :
    (used Sat picture B laws).card = min (remaining Sat picture laws).card B := by
  classical
  have shows (i : Fin B) (member : i ∈ used Sat picture B laws) : ∃ p, slots Sat picture B laws i = some p :=
    Option.ne_none_iff_exists'.mp (mem_used.mp member)
  have small : (used Sat picture B laws).card ≤ (remaining Sat picture laws).card := by
    refine Finset.card_le_card_of_forall_subsingleton (fun i p => slots Sat picture B laws i = some p)
      (fun i member => ?_) fun p _ i hi j hj => slots_once laws i j p hi.2 hj.2
    obtain ⟨p, here⟩ := shows i member
    exact ⟨p, slots_possible laws i p here, here⟩
  have fits : (used Sat picture B laws).card ≤ B := by
    simpa using Finset.card_le_univ (used Sat picture B laws)
  refine le_antisymm (le_min small fits) ?_
  rcases slots_full (Sat := Sat) (picture := picture) (B := B) laws with all | everything
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [show used Sat picture B laws = Finset.univ from Finset.eq_univ_of_forall fun i => mem_used.mpr (all i)]
    simp
  · refine (min_le_left _ _).trans ?_
    refine Finset.card_le_card_of_forall_subsingleton (fun p i => slots Sat picture B laws i = some p)
      (fun p inside => ?_) fun i _ p hp q hq => Option.some.inj (hp.2.symm.trans hq.2)
    obtain ⟨i, here⟩ := everything p inside
    exact ⟨i, mem_used.mpr (by rw [here]; simp), here⟩

/-- A slot that is empty stays empty. -/
theorem used_concat_subset (laws : List Law) (law : Law) :
    used Sat picture B (laws ++ [law]) ⊆ used Sat picture B laws := by
  intro i member
  obtain ⟨p, here⟩ := Option.ne_none_iff_exists'.mp (mem_used.mp member)
  rw [mem_used]
  intro empty
  have step := slots_concat (Sat := Sat) (picture := picture) (B := B) laws law
  have inside := step.possible i p here
  rcases slots_full (Sat := Sat) (picture := picture) (B := B) laws with all | everything
  · exact all i empty
  · obtain ⟨j, there⟩ := everything p (remaining_append_subset Sat picture laws [law] inside)
    have same := step.once i j p here (step.keeps j p there inside)
    rw [same, there] at empty
    exact absurd empty (by simp)

theorem used_append_subset (laws more : List Law) :
    used Sat picture B (laws ++ more) ⊆ used Sat picture B laws := by
  induction more using List.reverseRecOn with
  | nil => simp
  | append_singleton more law ih =>
    rw [← List.append_assoc]
    exact (used_concat_subset _ _).trans ih

/-- To know which slots have been in use at every stage is to know which ones are in use now. -/
theorem remaining_during_used (laws : List Law) :
    remaining (fun (i : Fin B) (E : Finset (Fin B)) => i ∈ E) id (during (used Sat picture B) laws) =
      used Sat picture B laws := by
  ext i
  rw [mem_remaining]
  constructor
  · rintro ⟨j, still, rfl⟩
    refine mem_possible.mp still _ (List.mem_map.mpr ⟨laws.length, by simp, ?_⟩)
    rw [List.take_length]
  · intro member
    refine ⟨i, mem_possible.mpr fun E inside => ?_, rfl⟩
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp inside
    rw [← List.take_append_drop n laws] at member
    exact used_append_subset _ _ member

end Slots

/-! ### The agent -/

section Agent

variable {World : Type uW} {Law : Type uL} {α : Type uP} [Fintype α] {Ω : Type uO} [MeasurableSpace Ω]
  {Sat : World → Law → Prop} {picture : World → α}

/-- If all pictures can trade places, each possible one is held with the same probability. -/
theorem Anonymous.probability_hold {κ : Type*} {cls : α → κ} {μ : Measure Ω} [DiscreteMeasurableSpace Ω]
    [IsProbabilityMeasure μ] {holds : Ω → List Law → α} (agent : Anonymous Sat picture cls μ holds)
    (alike : ∀ x y, cls x = cls y) {laws : List Law} {x : α} (inside : x ∈ remaining Sat picture laws) :
    μ {ω | holds ω laws = x} = ((remaining Sat picture laws).card : ℝ≥0∞)⁻¹ := by
  classical
  set S := remaining Sat picture laws
  have same (y : α) (member : y ∈ S) : μ {ω | holds ω laws = y} = μ {ω | holds ω laws = x} := by
    obtain ⟨s, preserving, trade⟩ := agent.trade x y (alike x y)
    rw [← preserving.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, trade ω laws inside member]
    constructor
    · intro here
      rw [← exchange_exchange x y (holds ω laws), here, exchange_right]
    · intro here
      rw [here, exchange_left]
  have total : ∑ y ∈ S, μ {ω | holds ω laws = y} = 1 := by
    have apart : (S : Set α).PairwiseDisjoint fun y => {ω | holds ω laws = y} := fun y _ z _ different =>
      Set.disjoint_left.mpr fun ω (here : holds ω laws = y) (there : holds ω laws = z) =>
        different (here.symm.trans there)
    rw [← measure_biUnion_finset apart fun _ _ => MeasurableSet.of_discrete, ← measure_univ (μ := μ)]
    congr 1
    ext ω
    simpa using agent.honest ω laws ⟨x, inside⟩
  rw [Finset.sum_congr rfl same, Finset.sum_const, nsmul_eq_mul, mul_comm] at total
  exact ENNReal.eq_inv_of_mul_eq_one_left total

variable {B : ℕ} [NeZero B]

variable (Sat picture) in
/-- **What only the agent knows**: which slot counts.  It is drawn at the beginning, and again when the slot is empty and
stays so. -/
noncomputable def ownSlot (draws : FreshDraws (Fin B)) (laws : List Law) : Fin B :=
  redraw (fun (i : Fin B) (E : Finset (Fin B)) => i ∈ E) id (fun _ : Unit => 0) (fun _ => ()) draws
    (during (used Sat picture B) laws)

theorem anonymous_ownSlot : Anonymous (fun (i : Fin B) (E : Finset (Fin B)) => i ∈ E) id (fun _ => ())
    (uniformFreshDraws (Fin B)) (redraw (fun i E => i ∈ E) id (fun _ : Unit => 0) fun _ => ()) :=
  anonymous_redraw _ _ (fun _ _ _ => rfl) _

theorem used_nonempty {laws : List Law} (some : (remaining Sat picture laws).Nonempty) :
    (used Sat picture B laws).Nonempty := by
  rw [← Finset.card_pos, card_used]
  exact lt_min (Finset.card_pos.mpr some) (NeZero.pos B)

theorem ownSlot_mem_used (draws : FreshDraws (Fin B)) {laws : List Law} (some : (remaining Sat picture laws).Nonempty) :
    ownSlot Sat picture draws laws ∈ used Sat picture B laws := by
  have := anonymous_ownSlot.honest draws (during (used Sat picture B) laws)
  rw [remaining_during_used] at this
  exact this (used_nonempty some)

open Classical in
/-- **To go on, it is enough to remember the number**: it is kept while its slot shows something, and otherwise a new
one is drawn with coins that have not been used before. -/
theorem ownSlot_concat (draws : FreshDraws (Fin B)) (laws : List Law) (law : Law) :
    ownSlot Sat picture draws (laws ++ [law]) =
      if ownSlot Sat picture draws laws ∈ used Sat picture B (laws ++ [law]) then ownSlot Sat picture draws laws else
        leader (fun _ : Unit => 0) (fun _ => ()) (draws (used Sat picture B (laws ++ [law])))
          (used Sat picture B (laws ++ [law])) := by
  have whole := remaining_during_used (Sat := Sat) (picture := picture) (B := B) (laws ++ [law])
  rw [during_concat] at whole
  rw [ownSlot, during_concat, redraw_concat, whole]
  change _ = ite (redraw (fun (i : Fin B) (E : Finset (Fin B)) => i ∈ E) id (fun _ : Unit => 0) (fun _ => ()) draws
    (during (used Sat picture B) laws) ∈ used Sat picture B (laws ++ [law])) _ _
  congr!

/-- All slots that show something count with the same probability. -/
theorem probability_ownSlot {laws : List Law} {i : Fin B} (member : i ∈ used Sat picture B laws) :
    uniformFreshDraws (Fin B) {draws | ownSlot Sat picture draws laws = i} =
      ((min (remaining Sat picture laws).card B : ℕ) : ℝ≥0∞)⁻¹ := by
  have := anonymous_ownSlot.probability_hold (fun _ _ => rfl) (laws := during (used Sat picture B) laws) (x := i)
    (by rwa [remaining_during_used])
  rwa [remaining_during_used, card_used] at this

variable [Nonempty α]

variable (Sat picture) in
/-- **The agent with public slots**: it holds the picture in its own slot. -/
noncomputable def shownInOwnSlot (draws : FreshDraws (Fin B)) (laws : List Law) : α :=
  (slots Sat picture B laws (ownSlot Sat picture draws laws)).getD (Classical.arbitrary α)

theorem slots_ownSlot (draws : FreshDraws (Fin B)) {laws : List Law} (some : (remaining Sat picture laws).Nonempty) :
    slots Sat picture B laws (ownSlot Sat picture draws laws) = .some (shownInOwnSlot Sat picture draws laws) := by
  obtain ⟨p, here⟩ := Option.ne_none_iff_exists'.mp (mem_used.mp (ownSlot_mem_used draws some))
  rw [shownInOwnSlot, here]
  rfl

/-- The picture is always possible. -/
theorem shownInOwnSlot_mem (draws : FreshDraws (Fin B)) {laws : List Law} (some : (remaining Sat picture laws).Nonempty) :
    shownInOwnSlot Sat picture draws laws ∈ remaining Sat picture laws :=
  slots_possible laws _ _ (slots_ownSlot draws some)

/-- It changes only when it must. -/
theorem shownInOwnSlot_concat (draws : FreshDraws (Fin B)) {laws : List Law} {law : Law}
    (some : (remaining Sat picture laws).Nonempty)
    (still : shownInOwnSlot Sat picture draws laws ∈ remaining Sat picture (laws ++ [law])) :
    shownInOwnSlot Sat picture draws (laws ++ [law]) = shownInOwnSlot Sat picture draws laws := by
  have stays := (slots_concat laws law).keeps _ _ (slots_ownSlot draws some) still
  have same : ownSlot Sat picture draws (laws ++ [law]) = ownSlot Sat picture draws laws := by
    rw [ownSlot_concat, ite_eq_left (mem_used.mpr (by rw [stays]; simp))]
  rw [shownInOwnSlot, same, stays]
  rfl

/-- **The chance to be hit** is what the law takes away, divided by the number of slots in use. -/
theorem probability_lost_le {laws : List Law} (law : Law) (some : (remaining Sat picture laws).Nonempty) :
    uniformFreshDraws (Fin B) {draws | shownInOwnSlot Sat picture draws laws ∉ remaining Sat picture (laws ++ [law])} ≤
      (((remaining Sat picture laws).card - (remaining Sat picture (laws ++ [law])).card : ℕ) : ℝ≥0∞) *
        ((min (remaining Sat picture laws).card B : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  set S := remaining Sat picture laws
  set S' := remaining Sat picture (laws ++ [law])
  let hit : Finset (Fin B) := (used Sat picture B laws).filter fun i => ∃ p ∈ S \ S', slots Sat picture B laws i = .some p
  have few : hit.card ≤ S.card - S'.card := by
    rw [← Finset.card_sdiff_of_subset (remaining_append_subset Sat picture laws [law])]
    refine Finset.card_le_card_of_forall_subsingleton (fun i p => slots Sat picture B laws i = .some p)
      (fun i member => (Finset.mem_filter.mp member).2) fun p _ i hi j hj => slots_once laws i j p hi.2 hj.2
  calc uniformFreshDraws (Fin B) {draws | shownInOwnSlot Sat picture draws laws ∉ S'}
      ≤ uniformFreshDraws (Fin B) (⋃ i ∈ hit, {draws | ownSlot Sat picture draws laws = i}) := by
        refine measure_mono fun draws lost => ?_
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
        exact ⟨_, Finset.mem_filter.mpr ⟨ownSlot_mem_used draws some, _,
          Finset.mem_sdiff.mpr ⟨shownInOwnSlot_mem draws some, lost⟩, slots_ownSlot draws some⟩, rfl⟩
    _ ≤ ∑ i ∈ hit, uniformFreshDraws (Fin B) {draws | ownSlot Sat picture draws laws = i} := measure_biUnion_finset_le _ _
    _ = hit.card * ((min S.card B : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_congr rfl fun i member => probability_ownSlot (Finset.mem_filter.mp member).1, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast few) _

/-- **Public slots and a private number attain the bound**, whatever a source does that knows the laws, the slots and
everything else that is determined by the laws. -/
theorem publicSlots_pay {τ : Type*} (known : List Law → τ) (source : List Law → List τ → Law)
    (soFar : SatisfiableSoFar Sat (sourceOf fun laws => source laws (during known laws))) :
    averageKnown (uniformFreshDraws (Fin B)) (fun _ => known) source (shownInOwnSlot Sat picture) + 1 ≤
      memoryPrice B (remaining Sat picture []).card := by
  classical
  set L := sourceOf fun laws => source laws (during known laws) with hL
  let S (n : ℕ) : Finset α := remaining Sat picture (history L n)
  have some (n : ℕ) : (S n).Nonempty := by
    obtain ⟨w, still⟩ := soFar n
    exact ⟨picture w, mem_remaining.mpr ⟨w, still, rfl⟩⟩
  let lost (n : ℕ) : ℝ≥0∞ :=
    uniformFreshDraws (Fin B) {draws | shownInOwnSlot Sat picture draws (history L n) ∉ S (n + 1)}
  have step (n : ℕ) : lost n + memoryPrice B (S (n + 1)).card ≤ memoryPrice B (S n).card := by
    have next : S (n + 1) = remaining Sat picture (history L n ++ [L n]) := by
      change remaining Sat picture (history L (n + 1)) = _
      rw [history_succ]
    have chance := probability_lost_le (B := B) (L n) (some n)
    rw [← next] at chance
    refine (add_le_add chance le_rfl).trans (lost_div_add_memoryPrice_le B ?_)
    rw [next]
    exact Finset.card_le_card (remaining_append_subset _ _ _ _)
  have total (K : ℕ) : ∑ n ∈ Finset.range K, lost n + memoryPrice B (S K).card ≤ memoryPrice B (S 0).card := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add le_rfl (step K)).trans ih
  have least (K : ℕ) : 1 ≤ memoryPrice B (S K).card :=
    one_le_memoryPrice (NeZero.pos B) (Finset.card_pos.mpr (some K))
  have bounded : ∑' n, lost n ≤ memoryPrice B (S 0).card - 1 :=
    ENNReal.tsum_le_of_sum_range_le fun K =>
      ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top ((add_le_add le_rfl (least K)).trans (total K))
  have count : averageKnown (uniformFreshDraws (Fin B)) (fun _ => known) source (shownInOwnSlot Sat picture) ≤
      ∑' n, lost n :=
    lintegral_encard_le _ (E := fun n => {draws | shownInOwnSlot Sat picture draws (history L n) ∉ S (n + 1)})
      (fun n => MeasurableSet.of_discrete) fun draws n changed out => by
        refine changed ?_
        change shownInOwnSlot Sat picture draws (history L (n + 1)) = shownInOwnSlot Sat picture draws (history L n)
        have here : shownInOwnSlot Sat picture draws (history L n) ∈ S (n + 1) := out
        have next : history L (n + 1) = history L n ++ [L n] := history_succ L n
        rw [next]
        refine shownInOwnSlot_concat draws (some n) ?_
        rw [← next]
        exact here
  exact (add_le_add (count.trans bounded) le_rfl).trans (le_of_eq (tsub_add_cancel_of_le (least 0)))

/-- **The exact price of a small private memory** is `1/2 + 1/3 + … + 1/B + (N - B)/B`.  The agent with public slots pays
no more against any source, and every agent whose picture is determined by the laws, by what it says and by a private
state with `B` values meets a source that makes it pay as much. -/
theorem exact_price_of_small_memory [Nonempty World] {exclude : α → Law} {nothing : Law}
    (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p) (idle : ∀ w, Sat w nothing) :
    (∀ source : List Law → Law, SatisfiableSoFar Sat (sourceOf source) →
      averageKnown (uniformFreshDraws (Fin B)) (fun _ _ => ()) (fun laws _ => source laws) (shownInOwnSlot Sat picture) + 1 ≤
        memoryPrice B (remaining Sat picture []).card) ∧
    ∀ {Ω : Type uO} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {σ : Type uS} (hold : Ω → List Law → α) (say : Ω → List Law → σ) (state : Ω → List Law → Fin B)
      (read : List Law → List σ → Fin B → α),
      (∀ ω laws, (remaining Sat picture laws).Nonempty → hold ω laws ∈ remaining Sat picture laws) →
      (∀ ω laws, hold ω laws = read laws (during (say ω) laws) (state ω laws)) →
      ∃ source : List Law → List (Option σ) → Law,
        (∀ known : List Law → Option σ, Satisfiable Sat (sourceOf fun laws => source laws (during known laws))) ∧
          memoryPrice B (remaining Sat picture []).card ≤
            averageKnown μ (fun ω => late 0 (say ω)) source hold + 1 :=
  ⟨fun source soFar => publicSlots_pay (fun _ => ()) (fun laws _ => source laws) soFar,
    fun μ _ _ _ _ _ _ honest reads => exists_source_for_small_memory (μ := μ) excludes idle
      (fun _ _ => MeasurableSet.of_discrete) (fun laws some => Eventually.of_forall fun ω => honest ω laws some)
      (fun _ _ => MeasurableSet.of_discrete) reads 0⟩

end Agent

end Mettapedia.Logic.WorldModel.DefiniteViews
