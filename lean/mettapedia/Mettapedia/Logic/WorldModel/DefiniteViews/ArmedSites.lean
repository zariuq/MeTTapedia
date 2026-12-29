module

public import Mettapedia.Logic.WorldModel.DefiniteViews.PrivateMemory

/-!
# Keeping `k` of `n` sites

An agent has to rely on `k` sites at every time, and sites are taken away one after the other.  It wants to replace as
few as possible.  Which sites it relies on may be partly known: what is public leaves at most `s` sites open.

* `exists_source_for_open_sites`: some source makes the agent change what it relies on at least
  `k/(k+1) + … + k/s + (n - s) * k/s` times on average (`armedPrice`), also if it learns everything late.
* `sitesInSlots_pay`: this is attained, also if every single replaced site is counted.  Everybody sees `s` slots with a
  site in each, refilled by a public rule, and `k` of them count, chosen by a hidden order of the slots.
* For `k = 1` this is `memoryPrice`.  If nothing is public (`s = n`), it is `k * (H n - H k)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uI uS uO uV

/-! ## The number -/

/-- `k` sites out of `n` are to be kept, and at most `s` are open: each loss of one of `m` sites costs `k / min m s`, as
long as more than `k` are left. -/
noncomputable def armedPrice (k s n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (n - k), (k : ℝ≥0∞) * ((min (k + i + 1) s : ℕ) : ℝ≥0∞)⁻¹

theorem armedPrice_self (k s : ℕ) : armedPrice k s k = 0 := by simp [armedPrice]

theorem armedPrice_succ {k n : ℕ} (s : ℕ) (le : k ≤ n) :
    armedPrice k s (n + 1) = armedPrice k s n + k * ((min (n + 1) s : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [armedPrice, armedPrice, show n + 1 - k = (n - k) + 1 by omega, Finset.sum_range_succ,
    show k + (n - k) + 1 = n + 1 by omega]

/-- For one site this is the price of a small private memory, which counts one more. -/
theorem armedPrice_one {s : ℕ} (positive : 0 < s) (n : ℕ) : armedPrice 1 s (n + 1) + 1 = memoryPrice s (n + 1) := by
  induction n with
  | zero => rw [zero_add, armedPrice_self, zero_add, memoryPrice_of_le positive]; simp [harmonicSum]
  | succ n ih =>
    rw [armedPrice_succ s (by omega), memoryPrice_succ, ← ih, Nat.cast_one, one_mul]
    ring

/-- To lose some of the sites at once is no dearer than to lose them one by one. -/
theorem lost_mul_add_armedPrice_le {k n m : ℕ} (s : ℕ) (low : k ≤ m) (le : m ≤ n) :
    ((n - m : ℕ) : ℝ≥0∞) * (k * ((min n s : ℕ) : ℝ≥0∞)⁻¹) + armedPrice k s m ≤ armedPrice k s n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left, armedPrice, armedPrice, show m + d - k = (m - k) + d by omega, Finset.sum_range_add,
    add_comm]
  refine add_le_add le_rfl ?_
  calc (d : ℝ≥0∞) * (k * ((min (m + d) s : ℕ) : ℝ≥0∞)⁻¹)
      = ∑ _i ∈ Finset.range d, (k : ℝ≥0∞) * ((min (m + d) s : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i member => mul_le_mul_right (ENNReal.inv_le_inv.mpr ?_) _
        have := Finset.mem_range.mp member
        exact_mod_cast min_le_min_right s (by omega : k + (m - k + i) + 1 ≤ m + d)

/-! ## Sites -/

section Sites

variable {ι : Type uI} [Fintype ι]

open Classical in
/-- The sites that are left.  The law `some i` takes site `i` away, and `none` says nothing. -/
noncomputable def alive (laws : List (Option ι)) : Finset ι := Finset.univ.filter fun i => some i ∉ laws

theorem mem_alive {laws : List (Option ι)} {i : ι} : i ∈ alive laws ↔ some i ∉ laws := by simp [alive]

open Classical in
theorem alive_append_some (laws : List (Option ι)) (i : ι) : alive (laws ++ [some i]) = (alive laws).erase i := by
  ext j
  simp only [mem_alive, List.mem_append, List.mem_singleton, Option.some.injEq, not_or, Finset.mem_erase]
  exact and_comm

/-- What a set of `k` sites and a law say about each other. -/
def CanKeep (k : ℕ) (D : {D : Finset ι // D.card = k}) (law : Option ι) : Prop := ∀ i, law = some i → i ∉ D.1

/-- The sets that can still be kept are those of `k` sites that are left. -/
theorem remaining_canKeep (k : ℕ) (laws : List (Option ι)) :
    remaining (CanKeep k) Subtype.val laws = (alive laws).powersetCard k := by
  ext D
  rw [mem_remaining, Finset.mem_powersetCard]
  constructor
  · rintro ⟨E, still, rfl⟩
    exact ⟨fun i member => mem_alive.mpr fun told => mem_possible.mp still _ told i rfl member, E.2⟩
  · rintro ⟨inside, size⟩
    exact ⟨⟨D, size⟩, mem_possible.mpr fun law told i same member => mem_alive.mp (inside member) (same ▸ told), rfl⟩

omit [Fintype ι] in
/-- The sites on which some set of `k` sites relies. -/
theorem biUnion_powersetCard {k : ℕ} [DecidableEq ι] (positive : 0 < k) {A : Finset ι} (enough : k ≤ A.card) :
    (A.powersetCard k).biUnion id = A := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard, id]
  constructor
  · rintro ⟨D, ⟨inside, _⟩, member⟩
    exact inside member
  · intro member
    obtain ⟨D, one, two, size⟩ := Finset.exists_subsuperset_card_eq (Finset.singleton_subset_iff.mpr member)
      (by rw [Finset.card_singleton]; exact positive) enough
    exact ⟨D, ⟨two, size⟩, one (Finset.mem_singleton_self i)⟩

end Sites

/-! ## No agent pays less -/

section LowerBound

variable {ι : Type uI} [Fintype ι] {σ : Type uS} {Ω : Type uO} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **No agent pays less.**  Let an agent rely on `k` sites that are left, as long as there are as many, and let the laws
and what the agent has said leave at most `s` sites open.  Then some source that hears everything `d` stages late, and
always leaves `k` sites, makes the agent change what it relies on at least `armedPrice k s n` times on average. -/
theorem exists_source_for_open_sites [IsProbabilityMeasure μ] {k s : ℕ} (positive : 0 < k) (some : k ≤ Fintype.card ι)
    (room : k ≤ s) {hold : Ω → List (Option ι) → Finset ι}
    (measurable : ∀ laws D, MeasurableSet {ω | hold ω laws = D})
    (honest : ∀ laws, k ≤ (alive laws).card → ∀ᵐ ω ∂μ, hold ω laws ⊆ alive laws ∧ (hold ω laws).card = k)
    {say : Ω → List (Option ι) → σ} (heard : ∀ laws (P : List σ → Prop), MeasurableSet {ω | P (during (say ω) laws)})
    {opened : List (Option ι) → List σ → Finset ι} (few : ∀ laws said, (opened laws said).card ≤ s)
    (inside : ∀ ω laws, hold ω laws ⊆ opened laws (during (say ω) laws)) (d : ℕ) :
    ∃ source : List (Option ι) → List (Option σ) → Option ι,
      (∀ known : List (Option ι) → Option σ, ∀ n,
        k ≤ (alive (history (sourceOf fun laws => source laws (during known laws)) n)).card) ∧
        armedPrice k s (Fintype.card ι) ≤ averageKnown μ (fun ω => late d (say ω)) source hold := by
  classical
  obtain ⟨D₀, _, size₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := k) (by simpa using some)
  have : Nonempty {D : Finset ι // D.card = k} := ⟨⟨D₀, size₀⟩⟩
  have : Nonempty ι := by
    obtain ⟨i, _⟩ := Finset.card_pos.mp (size₀ ▸ positive)
    exact ⟨i⟩
  -- sets of pictures are worth what the sites are worth on which they rely
  let worth (S : Finset (Finset ι)) : ℝ≥0∞ := armedPrice k s (S.biUnion id).card + 1
  have value (laws : List (Option ι)) (enough : k ≤ (alive laws).card) :
      worth (remaining (CanKeep k) Subtype.val laws) = armedPrice k s (alive laws).card + 1 := by
    change armedPrice k s ((remaining (CanKeep k) Subtype.val laws).biUnion id).card + 1 = _
    rw [remaining_canKeep, biUnion_powersetCard positive enough]
  have enough_of {laws : List (Option ι)} (left : (remaining (CanKeep k) Subtype.val laws).Nonempty) :
      k ≤ (alive laws).card := by
    rw [remaining_canKeep] at left
    exact Finset.powersetCard_nonempty.mp left
  -- what is known after `d` stages exposes `k` of at most `min m s` sites
  have exposed (before : List (Option ι)) (left : (remaining (CanKeep k) Subtype.val before).Nonempty) :
      worth (remaining (CanKeep k) Subtype.val before) ≤ 1 ∨ ∃ e suspect, Exposed (fun i (D : Finset ι) => i ∉ D)
        (CanKeep k) Subtype.val none hold (fun ω => late d (say ω)) worth k before e suspect := by
    have enough := enough_of left
    set A := alive before with hA
    rcases Nat.eq_or_lt_of_le enough with exact' | more
    · refine Or.inl ?_
      rw [value before enough, ← hA, ← exact', armedPrice_self, zero_add]
    · refine Or.inr ?_
      obtain ⟨O₀, inA₀, sizeO₀⟩ := Finset.exists_subset_card_eq (s := A) (n := min A.card s) (min_le_left _ _)
      let suspect (said : List σ) : Finset ι := if k ≤ (A ∩ opened before said).card then A ∩ opened before said else O₀
      have inA (said : List σ) : suspect said ⊆ A := by
        simp only [suspect]
        split
        · exact Finset.inter_subset_left
        · exact inA₀
      have small (said : List σ) : (suspect said).card ≤ min A.card s := by
        refine le_min (Finset.card_le_card (inA said)) ?_
        simp only [suspect]
        split
        · exact (Finset.card_le_card Finset.inter_subset_right).trans (few before said)
        · rw [sizeO₀]; exact min_le_right _ _
      have many (said : List σ) : k ≤ (suspect said).card := by
        simp only [suspect]
        split
        · assumption
        · rw [sizeO₀]; exact le_min enough room
      refine ⟨d, fun known => suspect ((known.drop d).reduceOption), fun C => ?_, fun ω possible _ => ?_, fun ω => ?_,
        fun ω i member => ?_⟩
      · simp only [said_of_late]
        exact heard before fun said => suspect said = C
      · simp only [said_of_late]
        rw [remaining_canKeep, Finset.mem_powersetCard] at possible
        have within : hold ω before ⊆ A ∩ opened before (during (say ω) before) :=
          Finset.subset_inter possible.1 (inside ω before)
        have open' : suspect (during (say ω) before) = A ∩ opened before (during (say ω) before) :=
          ite_eq_left (possible.2 ▸ Finset.card_le_card within)
        rw [open']
        refine possible.2.symm.le.trans (Finset.card_le_card fun i member => ?_)
        simpa [member] using within member
      · have := many ((during (late d (say ω)) (before ++ List.replicate d none)).drop d).reduceOption
        exact ⟨Finset.card_pos.mp (by omega), this⟩
      · set C := suspect ((during (late d (say ω)) (before ++ List.replicate d none)).drop d).reduceOption with hC
        have inside' : i ∈ A := inA _ member
        have less : (A.erase i).card = A.card - 1 := Finset.card_erase_of_mem inside'
        obtain ⟨D, inD, sizeD⟩ := Finset.exists_subset_card_eq (s := A.erase i) (n := k) (by omega)
        obtain ⟨E, one, two, sizeE⟩ := Finset.exists_subsuperset_card_eq (Finset.singleton_subset_iff.mpr inside')
          (by rw [Finset.card_singleton]; exact positive) enough
        refine ⟨⟨D, ?_, fun has => Finset.notMem_erase i A (inD has)⟩, ⟨E, ?_, not_not.mpr (one (Finset.mem_singleton_self i))⟩, ?_⟩
        · rw [remaining_canKeep]
          exact Finset.mem_powersetCard.mpr ⟨inD.trans (Finset.erase_subset _ _), sizeD⟩
        · rw [remaining_canKeep]
          exact Finset.mem_powersetCard.mpr ⟨two, sizeE⟩
        · have rest : (remaining (CanKeep k) Subtype.val before).filter (fun D => i ∉ D) =
              remaining (CanKeep k) Subtype.val (before ++ [Option.some i]) := by
            rw [remaining_append_taken (Sat := CanKeep k) (picture := Subtype.val) (exclude := Option.some)
              (avoids := fun i (D : Finset ι) => i ∉ D)
              (fun D i => ⟨fun h => h i rfl, fun h j same => Option.some.inj same ▸ h⟩)]
            congr!
          have after : alive (before ++ [Option.some i]) = A.erase i := alive_append_some before i
          have final : worth (remaining (CanKeep k) Subtype.val before) ≤
              worth (remaining (CanKeep k) Subtype.val (before ++ [Option.some i])) + k * (C.card : ℝ≥0∞)⁻¹ := by
            rw [value before enough, value _ (by rw [after]; omega), after, less, ← hA]
            obtain ⟨m, size⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨i, inside'⟩).ne'
            rw [size, Nat.succ_sub_one, armedPrice_succ s (by omega), add_right_comm]
            refine add_le_add le_rfl (mul_le_mul_right (ENNReal.inv_le_inv.mpr ?_) _)
            have := small ((during (late d (say ω)) (before ++ List.replicate d none)).drop d).reduceOption
            rw [size] at this
            exact_mod_cast this
          refine final.trans (le_of_eq ?_)
          congr 2
          rw [← rest]
          congr!
  obtain ⟨source, satisfiable, bound⟩ := exists_source_of_exposed (μ := μ) (Sat := CanKeep k) (picture := Subtype.val)
    (avoids := fun i (D : Finset ι) => i ∉ D) (exclude := Option.some) (nothing := none) (worth := worth) (k := k)
    (tell := fun ω => late d (say ω))
    (fun D i => ⟨fun h => h i rfl, fun h j same => Option.some.inj same ▸ h⟩) (fun _ _ same => absurd same (by simp))
    measurable (fun laws left => by
      filter_upwards [honest laws (enough_of left)] with ω good
      rw [remaining_canKeep]
      exact Finset.mem_powersetCard.mpr good) exposed
  refine ⟨source, fun known n => ?_, ?_⟩
  · obtain ⟨D, sat⟩ := satisfiable known
    exact enough_of ⟨D.1, mem_remaining.mpr ⟨D, mem_possible_history.mpr fun i _ => sat i, rfl⟩⟩
  · have start : (alive ([] : List (Option ι))) = Finset.univ := by ext i; simp [mem_alive]
    rw [value [] (by rw [start]; simpa using some), start, Finset.card_univ] at bound
    exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top bound

end LowerBound

/-! ## The first `k` in a hidden order -/

section Firsts

variable {V : Type uV} [Fintype V] {k : ℕ}

open Classical in
/-- The first `k` elements of `K` in this order. -/
noncomputable def firsts (k : ℕ) (order : Numberings V) (K : Finset V) : Finset V :=
  K.filter fun i => (K.filter fun j => order j < order i).card < k

theorem firsts_subset (order : Numberings V) (K : Finset V) : firsts k order K ⊆ K := by
  classical exact Finset.filter_subset _ _

/-- When others go, whoever was among the first stays among them. -/
theorem firsts_of_subset (order : Numberings V) {K K' : Finset V} (sub : K' ⊆ K) {i : V} (member : i ∈ firsts k order K)
    (left : i ∈ K') : i ∈ firsts k order K' := by
  classical
  refine Finset.mem_filter.mpr ⟨left, lt_of_le_of_lt (Finset.card_le_card fun j here => ?_) (Finset.mem_filter.mp member).2⟩
  obtain ⟨inside, before⟩ := Finset.mem_filter.mp here
  exact Finset.mem_filter.mpr ⟨sub inside, before⟩

/-- There are `k` of them, if there are as many elements. -/
theorem card_firsts (order : Numberings V) {K : Finset V} (enough : k ≤ K.card) : (firsts k order K).card = k := by
  classical
  let place (i : V) : ℕ := (K.filter fun j => order j < order i).card
  have less {i j : V} (hi : i ∈ K) (before : order i < order j) : place i < place j := by
    refine Finset.card_lt_card ⟨fun l member => ?_, fun back => ?_⟩
    · obtain ⟨inside, first⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨inside, first.trans before⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨hi, before⟩))).2
  have injective : Set.InjOn place K := by
    intro i hi j hj same
    rcases lt_trichotomy (order i) (order j) with one | two | three
    · exact absurd same (less hi one).ne
    · exact order.injective two
    · exact absurd same.symm (less hj three).ne
  have inside : K.image place = Finset.range K.card := by
    refine Finset.eq_of_subset_of_card_le (fun n member => ?_) (by rw [Finset.card_image_of_injOn injective, Finset.card_range])
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_range.mpr (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun back => ?_⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp (back hi)).2
  have image : (firsts k order K).image place = Finset.range k := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, member, rfl⟩
      exact (Finset.mem_filter.mp member).2
    · intro small
      have : n ∈ K.image place := by rw [inside]; exact Finset.mem_range.mpr (small.trans_le enough)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp this
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, small⟩, rfl⟩
  rw [← Finset.card_image_of_injOn (injective.mono (Finset.coe_subset.mpr (firsts_subset order K))), image, Finset.card_range]

/-- **Each element of `K` is among the first `k` with the same probability.** -/
theorem probability_firsts {K : Finset V} (enough : k ≤ K.card) {i : V} (member : i ∈ K) :
    uniformOrder V {order | i ∈ firsts k order K} = k * (K.card : ℝ≥0∞)⁻¹ := by
  classical
  have trade {x y : V} (hx : x ∈ K) (hy : y ∈ K) (order : Numberings V) :
      x ∈ firsts k (tradeOrder x y order) K ↔ y ∈ firsts k order K := by
    have stays (z : V) : exchange x y z ∈ K ↔ z ∈ K := by
      by_cases isX : z = x
      · rw [isX, exchange_left]; exact iff_of_true hy hx
      · by_cases isY : z = y
        · rw [isY, exchange_right]; exact iff_of_true hx hy
        · rw [exchange_of_ne isX isY]
    have moved (z : V) : tradeOrder x y order z = order (exchange x y z) := by
      have inverse : (exchange x y).symm z = exchange x y z := by rw [Equiv.symm_apply_eq, exchange_exchange]
      simp [tradeOrder, inverse]
    have count : (K.filter fun j => tradeOrder x y order j < tradeOrder x y order x).card =
        (K.filter fun j => order j < order y).card := by
      refine Finset.card_bij (fun z _ => exchange x y z) (fun z inside => ?_) (fun a _ b _ same => ?_) fun z inside => ?_
      · obtain ⟨here, before⟩ := Finset.mem_filter.mp inside
        rw [moved, moved, exchange_left] at before
        exact Finset.mem_filter.mpr ⟨(stays z).mpr here, before⟩
      · exact (exchange x y).injective same
      · obtain ⟨here, before⟩ := Finset.mem_filter.mp inside
        refine ⟨exchange x y z, Finset.mem_filter.mpr ⟨(stays z).mpr here, ?_⟩, exchange_exchange x y z⟩
        rw [moved, moved, exchange_exchange, exchange_left]
        exact before
    simp only [firsts, Finset.mem_filter, hx, hy, true_and, count]
  have same (j : V) (hj : j ∈ K) :
      uniformOrder V {order | j ∈ firsts k order K} = uniformOrder V {order | i ∈ firsts k order K} := by
    rw [← (measurePreserving_uniformOrder (tradeOrder j i)).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    congr 1
    ext order
    exact trade hj member order
  have total : ∑ j ∈ K, uniformOrder V {order | j ∈ firsts k order K} = k := by
    calc ∑ j ∈ K, uniformOrder V {order | j ∈ firsts k order K}
        = ∑ j ∈ K, ∫⁻ order, {order | j ∈ firsts k order K}.indicator 1 order ∂uniformOrder V :=
          Finset.sum_congr rfl fun j _ => (lintegral_indicator_one MeasurableSet.of_discrete).symm
      _ = ∫⁻ order, ∑ j ∈ K, {order | j ∈ firsts k order K}.indicator 1 order ∂uniformOrder V :=
          (lintegral_finsetSum _ fun _ _ => Measurable.of_discrete).symm
      _ = ∫⁻ _order, k ∂uniformOrder V := by
          refine lintegral_congr fun order => ?_
          simp only [Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (firsts_subset order K),
            card_firsts order enough]
      _ = k := by simp
  rw [Finset.sum_congr rfl same, Finset.sum_const, nsmul_eq_mul] at total
  have positive : (K.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i, member⟩).ne'
  rw [← total, mul_comm (K.card : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel positive (ENNReal.natCast_ne_top _), mul_one]

end Firsts

/-! ## Public slots of which `k` count -/

section Slots

variable {ι : Type uI} [Fintype ι] {k s : ℕ}

/-- A single site and a law. -/
def Stays (i : ι) (law : Option ι) : Prop := law ≠ some i

theorem remaining_stays (laws : List (Option ι)) : remaining (Stays (ι := ι)) id laws = alive laws := by
  ext i
  rw [mem_remaining, mem_alive]
  constructor
  · rintro ⟨j, still, rfl⟩ told
    exact mem_possible.mp still _ told rfl
  · exact fun notTold => ⟨i, mem_possible.mpr fun law told same => notTold (same ▸ told), rfl⟩

/-- The slots that everybody sees: a site in each, as long as there are enough. -/
noncomputable abbrev siteSlots (s : ℕ) (laws : List (Option ι)) : Fin s → Option ι := slots (Stays (ι := ι)) id s laws

noncomputable abbrev slotsInUse (s : ℕ) (laws : List (Option ι)) : Finset (Fin s) := used (Stays (ι := ι)) id s laws

theorem card_slotsInUse (laws : List (Option ι)) : (slotsInUse s laws).card = min (alive laws).card s := by
  rw [slotsInUse, card_used, remaining_stays]

open Classical in
/-- **The agent relies on what the first `k` slots in use show**, in an order that only it knows. -/
noncomputable def sitesInSlots (k : ℕ) (order : Numberings (Fin s)) (laws : List (Option ι)) : Finset ι :=
  Finset.univ.filter fun p => ∃ i ∈ firsts k order (slotsInUse s laws), siteSlots s laws i = some p

theorem mem_sitesInSlots {order : Numberings (Fin s)} {laws : List (Option ι)} {p : ι} :
    p ∈ sitesInSlots k order laws ↔ ∃ i ∈ firsts k order (slotsInUse s laws), siteSlots s laws i = some p := by
  simp [sitesInSlots]

/-- It always relies on `k` sites that are left, as long as there are as many. -/
theorem sitesInSlots_spec (order : Numberings (Fin s)) {laws : List (Option ι)} (room : k ≤ s)
    (enough : k ≤ (alive laws).card) :
    sitesInSlots k order laws ⊆ alive laws ∧ (sitesInSlots k order laws).card = k := by
  classical
  have inUse : k ≤ (slotsInUse s laws).card := by rw [card_slotsInUse]; exact le_min enough room
  refine ⟨fun p member => ?_, ?_⟩
  · obtain ⟨i, _, here⟩ := mem_sitesInSlots.mp member
    rw [← remaining_stays]
    exact slots_possible laws i p here
  · refine Eq.trans (le_antisymm ?_ ?_) (card_firsts order inUse)
    · exact Finset.card_le_card_of_forall_subsingleton (fun p i => siteSlots s laws i = some p)
        (fun p member => mem_sitesInSlots.mp member) fun i _ p hp q hq => Option.some.inj (hp.2.symm.trans hq.2)
    · refine Finset.card_le_card_of_forall_subsingleton (fun i p => siteSlots s laws i = some p) (fun i member => ?_)
        fun p _ i hi j hj => slots_once laws i j p hi.2 hj.2
      obtain ⟨p, here⟩ := Option.ne_none_iff_exists'.mp (mem_used.mp (firsts_subset _ _ member))
      exact ⟨p, mem_sitesInSlots.mpr ⟨i, member, here⟩, here⟩

/-- A site is given up only if it is taken away. -/
theorem stays_of_alive (order : Numberings (Fin s)) {laws : List (Option ι)} {law : Option ι} {p : ι}
    (member : p ∈ sitesInSlots k order laws) (still : p ∈ alive (laws ++ [law])) :
    p ∈ sitesInSlots k order (laws ++ [law]) := by
  obtain ⟨i, inside, here⟩ := mem_sitesInSlots.mp member
  have there := (slots_concat laws law).keeps i p here (by rw [remaining_stays]; exact still)
  refine mem_sitesInSlots.mpr ⟨i, firsts_of_subset order (used_concat_subset laws law) inside ?_, there⟩
  exact mem_used.mpr (by rw [there]; simp)

open Classical in
/-- **What a law costs on average**: each of the sites that it takes away from the slots counts with probability
`k / min m s`. -/
theorem average_replaced_le {laws : List (Option ι)} (law : Option ι) (room : k ≤ s) (enough : k ≤ (alive laws).card) :
    ∫⁻ order, ((sitesInSlots k order laws \ sitesInSlots k order (laws ++ [law])).card : ℝ≥0∞) ∂uniformOrder (Fin s) ≤
      (((alive laws).card - (alive (laws ++ [law])).card : ℕ) : ℝ≥0∞) *
        (k * ((min (alive laws).card s : ℕ) : ℝ≥0∞)⁻¹) := by
  have inUse : k ≤ (slotsInUse s laws).card := by rw [card_slotsInUse]; exact le_min enough room
  have sub : alive (laws ++ [law]) ⊆ alive laws := by
    rw [← remaining_stays, ← remaining_stays]
    exact remaining_append_subset _ _ _ _
  let hit : Finset (Fin s) := (slotsInUse s laws).filter fun i => ∃ p ∈ alive laws \ alive (laws ++ [law]),
    siteSlots s laws i = some p
  have few : hit.card ≤ (alive laws).card - (alive (laws ++ [law])).card := by
    rw [← Finset.card_sdiff_of_subset sub]
    refine Finset.card_le_card_of_forall_subsingleton (fun i p => siteSlots s laws i = some p)
      (fun i member => (Finset.mem_filter.mp member).2) fun p _ i hi j hj => slots_once laws i j p hi.2 hj.2
  calc ∫⁻ order, ((sitesInSlots k order laws \ sitesInSlots k order (laws ++ [law])).card : ℝ≥0∞) ∂uniformOrder (Fin s)
      ≤ ∫⁻ order, ∑ i ∈ hit, {order | i ∈ firsts k order (slotsInUse s laws)}.indicator 1 order ∂uniformOrder (Fin s) := by
        refine lintegral_mono fun order => ?_
        simp only [Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]
        rw [Finset.sum_boole]
        refine Nat.cast_le.mpr ?_
        refine Finset.card_le_card_of_forall_subsingleton (fun p i => siteSlots s laws i = some p) (fun p member => ?_)
          fun i _ p hp q hq => Option.some.inj (hp.2.symm.trans hq.2)
        obtain ⟨before, after⟩ := Finset.mem_sdiff.mp member
        obtain ⟨i, inside, here⟩ := mem_sitesInSlots.mp before
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨firsts_subset _ _ inside, p, Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
          here⟩, inside⟩, here⟩
        · rw [← remaining_stays]
          exact slots_possible laws i p here
        · exact fun still => after (stays_of_alive order before still)
    _ = ∑ i ∈ hit, uniformOrder (Fin s) {order | i ∈ firsts k order (slotsInUse s laws)} := by
        rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
        exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one MeasurableSet.of_discrete
    _ = hit.card * (k * ((min (alive laws).card s : ℕ) : ℝ≥0∞)⁻¹) := by
        rw [Finset.sum_congr rfl fun i member => probability_firsts inUse (Finset.mem_filter.mp member).1, Finset.sum_const,
          nsmul_eq_mul, card_slotsInUse]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast few) _

open Classical in
/-- **The bound is attained**, also if every replaced site counts: whatever sites are taken away, one by one or several at
once, as long as `k` are left, the agent replaces at most `armedPrice k s n` sites on average. -/
theorem sitesInSlots_pay (room : k ≤ s) {L : ℕ → Option ι} (enough : ∀ n, k ≤ (alive (history L n)).card) :
    ∫⁻ order, ∑' n, ((sitesInSlots k order (history L n) \ sitesInSlots k order (history L (n + 1))).card : ℝ≥0∞)
        ∂uniformOrder (Fin s) ≤ armedPrice k s (Fintype.card ι) := by
  rw [lintegral_tsum fun n => Measurable.of_discrete.aemeasurable]
  have step (n : ℕ) : ∫⁻ order, ((sitesInSlots k order (history L n) \ sitesInSlots k order (history L (n + 1))).card :
      ℝ≥0∞) ∂uniformOrder (Fin s) + armedPrice k s (alive (history L (n + 1))).card ≤
        armedPrice k s (alive (history L n)).card := by
    have chance := average_replaced_le (L n) room (enough n)
    have next : history L (n + 1) = history L n ++ [L n] := history_succ L n
    rw [← next] at chance
    refine (add_le_add chance le_rfl).trans (lost_mul_add_armedPrice_le s (enough (n + 1)) ?_)
    rw [next, ← remaining_stays, ← remaining_stays]
    exact Finset.card_le_card (remaining_append_subset _ _ _ _)
  have total (K : ℕ) : ∑ n ∈ Finset.range K, ∫⁻ order, ((sitesInSlots k order (history L n) \
      sitesInSlots k order (history L (n + 1))).card : ℝ≥0∞) ∂uniformOrder (Fin s) +
        armedPrice k s (alive (history L K)).card ≤ armedPrice k s (Fintype.card ι) := by
    induction K with
    | zero =>
      have start : (alive (history L 0)) = Finset.univ := by ext i; simp [mem_alive]
      rw [start, Finset.card_univ]
      simp
    | succ K ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add le_rfl (step K)).trans ih
  exact ENNReal.tsum_le_of_sum_range_le fun K => le_self_add.trans (total K)

open Classical in
/-- What everybody can see leaves at most `s` sites open: those that the slots show. -/
theorem sitesInSlots_open (order : Numberings (Fin s)) (laws : List (Option ι)) :
    let shown : Finset ι := Finset.univ.filter fun p => ∃ i, siteSlots s laws i = some p
    sitesInSlots k order laws ⊆ shown ∧ shown.card ≤ s := by
  refine ⟨fun p member => ?_, ?_⟩
  · obtain ⟨i, _, here⟩ := mem_sitesInSlots.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, here⟩
  · have := Finset.card_le_card_of_forall_subsingleton (fun (p : ι) (i : Fin s) => siteSlots s laws i = some p)
      (s := Finset.univ.filter fun p => ∃ i, siteSlots s laws i = some p) (t := Finset.univ)
      (fun p member => by
        obtain ⟨i, here⟩ := (Finset.mem_filter.mp member).2
        exact ⟨i, Finset.mem_univ _, here⟩) fun i _ p hp q hq => Option.some.inj (hp.2.symm.trans hq.2)
    simpa using this

omit [Fintype ι] in
open Classical in
/-- Whoever changes the set replaces at least one site, so to count changes is no dearer than to count sites. -/
theorem changes_le_replaced {hold : List (Option ι) → Finset ι} (L : ℕ → Option ι)
    (same : ∀ n, (hold (history L n)).card = k) :
    ({n | hold (history L (n + 1)) ≠ hold (history L n)}.encard : ℝ≥0∞) ≤
      ∑' n, ((hold (history L n) \ hold (history L (n + 1))).card : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, tsum_subtype {n | hold (history L (n + 1)) ≠ hold (history L n)} fun _ => (1 : ℝ≥0∞)]
  refine tsum_le_tsum fun n => ?_
  by_cases changed : hold (history L (n + 1)) ≠ hold (history L n)
  · rw [Set.indicator_of_mem changed]
    refine Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr fun none => changed ?_)
    have sub : hold (history L n) ⊆ hold (history L (n + 1)) := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp none)
    exact (Finset.eq_of_subset_of_card_le sub (by rw [same, same])).symm
  · rw [Set.indicator_of_notMem changed]
    exact zero_le

end Slots

end Mettapedia.Logic.WorldModel.DefiniteViews
