module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Watched

/-!
# Anonymity is what makes coins useful

`Watched` proves what a source that sees something of an agent can always make it pay.  Here is an agent that pays no
more.  What it needs is not chance as such but that the pictures of a class can trade places (`Anonymous`): whatever
has happened, two possible pictures of the same class are held with the same probability, and the source sees no
difference.

* `Anonymous.averageWatched_add_one_le`: an anonymous agent that changes only when it must, and goes through the
  classes in a known order, pays at most `H n₁ + H n₂ + … - 1` on average, whatever the source does with what it sees.
  The source may exclude many pictures at once, wait, and use all that it has seen (`Blind`).
* `hiddenOrder`: each class is tried in a random order that nobody sees.
* `exact_price_of_being_watched`: so the price is exact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uW uL uP uK uT uO

variable {World : Type uW} {Law : Type uL} {α : Type uP} {κ : Type uK} {τ : Type uT}

/-- To lose some of `k` pictures at once is no dearer than to lose them one by one. -/
theorem lost_div_add_harmonicSum_le {k k' : ℕ} (le : k' ≤ k) :
    ((k - k' : ℕ) : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ + harmonicSum k' ≤ harmonicSum k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left, harmonicSum, harmonicSum, Finset.sum_range_add, add_comm]
  refine add_le_add le_rfl ?_
  calc (d : ℝ≥0∞) * ((k' + d : ℕ) : ℝ≥0∞)⁻¹ = ∑ _i ∈ Finset.range d, ((k' + d : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range d, ((k' + i + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun i member => ENNReal.inv_le_inv.mpr ?_
        have := Finset.mem_range.mp member
        exact_mod_cast (by omega : k' + i + 1 ≤ k' + d)

open Classical in
/-- `x` and `y` trade places, and everything else stays. -/
noncomputable def exchange (x y : α) : Equiv.Perm α := Equiv.swap x y

@[simp] theorem exchange_left (x y : α) : exchange x y x = y := by classical exact Equiv.swap_apply_left x y

@[simp] theorem exchange_right (x y : α) : exchange x y y = x := by classical exact Equiv.swap_apply_right x y

theorem exchange_of_ne {x y z : α} (hx : z ≠ x) (hy : z ≠ y) : exchange x y z = z := by
  classical exact Equiv.swap_apply_of_ne_of_ne hx hy

@[simp] theorem exchange_exchange (x y z : α) : exchange x y (exchange x y z) = z := by
  classical exact Equiv.swap_apply_self x y z

theorem exchange_comm (x y : α) : exchange x y = exchange y x := by classical exact Equiv.swap_comm x y

theorem exchange_same (x : α) : exchange x x = Equiv.refl α := by classical exact Equiv.swap_self x

section Anonymous

variable [Fintype α] {Ω : Type uO} [MeasurableSpace Ω] {Sat : World → Law → Prop} {picture : World → α}

/-- **An anonymous agent.**  It holds a possible picture and keeps it as long as it is possible.  The class of its
picture is the same for all outcomes of the coins.  And if two pictures of a class are possible, the outcomes in
which one of them is held correspond to those in which the other one is held. -/
structure Anonymous (Sat : World → Law → Prop) (picture : World → α) (cls : α → κ) (μ : Measure Ω)
    (hold : Ω → List Law → α) : Prop where
  honest : ∀ ω laws, (remaining Sat picture laws).Nonempty → hold ω laws ∈ remaining Sat picture laws
  keeps : ∀ ω laws law, hold ω laws ∈ remaining Sat picture (laws ++ [law]) → hold ω (laws ++ [law]) = hold ω laws
  known : ∀ ω ω' laws, (remaining Sat picture laws).Nonempty → cls (hold ω laws) = cls (hold ω' laws)
  trade : ∀ x y, cls x = cls y → ∃ s : Ω ≃ Ω, MeasurePreserving s μ μ ∧ ∀ ω laws,
    x ∈ remaining Sat picture laws → y ∈ remaining Sat picture laws → hold (s ω) laws = exchange x y (hold ω laws)

variable {cls : α → κ} {hold : List Law → α}

/-- What is held is held as long as it is possible. -/
theorem held_as_long_as_possible
    (keeps : ∀ laws law, hold laws ∈ remaining Sat picture (laws ++ [law]) → hold (laws ++ [law]) = hold laws)
    (laws more : List Law) (possible : hold laws ∈ remaining Sat picture (laws ++ more)) :
    hold (laws ++ more) = hold laws := by
  induction more using List.reverseRecOn with
  | nil => simp
  | append_singleton more law ih =>
    rw [← List.append_assoc] at possible ⊢
    have before := ih (remaining_append_subset Sat picture (laws ++ more) [law] possible)
    rw [keeps (laws ++ more) law (before.symm ▸ possible), before]

/-- If the picture held in the end is `x`, and `y` is possible too, the past consists of other pictures, and then of
`x` alone. -/
theorem heldDuring_shape
    (keeps : ∀ laws law, hold laws ∈ remaining Sat picture (laws ++ [law]) → hold (laws ++ [law]) = hold laws)
    {x y : α} {laws : List Law} : ∀ more, x ∈ remaining Sat picture (laws ++ more) →
      y ∈ remaining Sat picture (laws ++ more) → hold (laws ++ more) = x → y ≠ x →
      ∃ past k, heldDuring hold laws = past ++ List.replicate k x ∧ x ∉ past ∧ y ∉ past := by
  classical
  induction laws using List.reverseRecOn with
  | nil =>
    intro more hx hy last other
    have notY : hold [] ≠ y := fun equal => other (by
      rw [← last, ← equal]
      exact (held_as_long_as_possible keeps [] more (equal.symm ▸ hy)).symm)
    by_cases here : hold [] = x
    · exact ⟨[], 1, by simp [heldDuring, here], by simp, by simp⟩
    · exact ⟨[hold []], 0, by simp [heldDuring], by simpa using Ne.symm here, by simpa using Ne.symm notY⟩
  | append_singleton laws law ih =>
    intro more hx hy last other
    rw [List.append_assoc] at hx hy last
    obtain ⟨past, k, shape, noX, noY⟩ := ih ([law] ++ more) hx hy last other
    rw [← List.append_assoc] at hx hy last
    have notY : hold (laws ++ [law]) ≠ y := fun equal => other (by
      rw [← last, ← equal]
      exact (held_as_long_as_possible keeps (laws ++ [law]) more (equal.symm ▸ hy)).symm)
    rw [heldDuring_concat, shape]
    by_cases here : hold (laws ++ [law]) = x
    · exact ⟨past, k + 1, by rw [here, List.append_assoc, ← List.replicate_succ'], noX, noY⟩
    · -- before that `x` was not held either
      have zero : k = 0 := by
        by_contra positive
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive
        have present : hold laws = x := by
          have ends := congrArg List.getLast? shape
          rw [heldDuring_eq, List.getLast?_concat, List.replicate_succ', ← List.append_assoc,
            List.getLast?_concat] at ends
          exact Option.some.inj ends
        refine here ?_
        rw [keeps laws law (present.symm ▸ remaining_append_subset Sat picture (laws ++ [law]) more hx), present]
      subst zero
      refine ⟨past ++ [hold (laws ++ [law])], 0, by simp, ?_, ?_⟩
      · simpa [not_or] using ⟨noX, Ne.symm here⟩
      · simpa [not_or] using ⟨noY, Ne.symm notY⟩

/-- **Nobody notices the trade.**  Let two agents hold the same pictures at all times, except that `x` and `y` have
traded places, as long as both are possible.  If the first one holds `x` in the end, a source that cannot tell `x`
from `y` has seen the same of both. -/
theorem seenDuring_trade {see : List α → τ} (blind : Blind see cls)
    (keeps : ∀ laws law, hold laws ∈ remaining Sat picture (laws ++ [law]) → hold (laws ++ [law]) = hold laws)
    {x y : α} (same : cls x = cls y) {hold' : List Law → α}
    (trade : ∀ laws, x ∈ remaining Sat picture laws → y ∈ remaining Sat picture laws →
      hold' laws = exchange x y (hold laws))
    {laws more : List Law} (hx : x ∈ remaining Sat picture (laws ++ more))
    (hy : y ∈ remaining Sat picture (laws ++ more)) (last : hold (laws ++ more) = x) :
    seenDuring see hold' laws = seenDuring see hold laws := by
  classical
  by_cases equal : y = x
  · subst equal
    refine List.map_congr_left fun n member => ?_
    congr 1
    refine List.map_congr_left fun j _ => ?_
    have still : ∀ i, y ∈ remaining Sat picture (laws.take i) := fun i => by
      have := hx
      rw [← List.take_append_drop i laws, List.append_assoc] at this
      exact remaining_append_subset _ _ _ _ this
    rw [List.take_take, trade _ (still _) (still _), exchange_same]
    rfl
  refine List.map_congr_left fun n member => ?_
  -- the pictures up to stage `n`, and the same with `y` for `x`
  have cut : laws.take n ++ (laws.drop n ++ more) = laws ++ more := by
    rw [← List.append_assoc, List.take_append_drop]
  obtain ⟨past, k, shape, noX, noY⟩ := heldDuring_shape keeps (laws := laws.take n) (laws.drop n ++ more)
    (cut.symm ▸ hx) (cut.symm ▸ hy) (cut.symm ▸ last) equal
  have traded : heldDuring hold' (laws.take n) = past ++ List.replicate k y := by
    have each : heldDuring hold' (laws.take n) =
        (heldDuring hold (laws.take n)).map (exchange x y) := by
      rw [heldDuring, heldDuring, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      have still {p : α} (hp : p ∈ remaining Sat picture (laws ++ more)) :
          p ∈ remaining Sat picture ((laws.take n).take j) := by
        rw [← cut, ← List.take_append_drop j (laws.take n), List.append_assoc] at hp
        exact remaining_append_subset _ _ _ _ hp
      exact trade _ (still hx) (still hy)
    rw [each, shape, List.map_append, List.map_replicate]
    congr 1
    · conv_rhs => rw [← List.map_id past]
      refine List.map_congr_left fun z inside => ?_
      exact exchange_of_ne (fun h => noX (h ▸ inside)) fun h => noY (h ▸ inside)
    · rw [exchange_left]
  rw [traded, shape]
  exact (blind past x y same noX noY k).symm

/-- So the source tells both the same laws, up to the next one. -/
theorem play_trade {see : List α → τ} (blind : Blind see cls)
    (keeps : ∀ laws law, hold laws ∈ remaining Sat picture (laws ++ [law]) → hold (laws ++ [law]) = hold laws)
    {x y : α} (same : cls x = cls y) {hold' : List Law → α}
    (trade : ∀ laws, x ∈ remaining Sat picture laws → y ∈ remaining Sat picture laws →
      hold' laws = exchange x y (hold laws))
    (source : List Law → List τ → Law) {n : ℕ}
    (hx : x ∈ remaining Sat picture (play (fun laws => source laws (seenDuring see hold laws)) n))
    (hy : y ∈ remaining Sat picture (play (fun laws => source laws (seenDuring see hold laws)) n))
    (last : hold (play (fun laws => source laws (seenDuring see hold laws)) n) = x) :
    ∀ i ≤ n + 1, play (fun laws => source laws (seenDuring see hold' laws)) i =
      play (fun laws => source laws (seenDuring see hold laws)) i := by
  set reply : List Law → Law := fun laws => source laws (seenDuring see hold laws)
  intro i le
  induction i with
  | zero => rfl
  | succ i ih =>
    have cut : ∃ more, play reply n = play reply i ++ more := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ le)
      obtain ⟨more, equal⟩ := prefix_playFrom reply (playFrom reply [] i) d
      exact ⟨more, by rw [← playFrom_nil, ← playFrom_nil, playFrom_add, equal]⟩
    obtain ⟨more, equal⟩ := cut
    rw [equal] at hx hy last
    rw [play, play, ih (by omega), seenDuring_trade blind keeps same trade hx hy last]

open Classical in
/-- The harmonic numbers of the sizes of some classes, added up. -/
noncomputable def priceWithin (J : Finset κ) (cls : α → κ) (S : Finset α) : ℝ≥0∞ :=
  ∑ c ∈ J, harmonicSum (S.filter fun p => cls p = c).card

omit [Fintype α] in
theorem priceWithin_univ [Fintype κ] (cls : α → κ) (S : Finset α) :
    priceWithin Finset.univ cls S = classPrice cls S := rfl

omit [Fintype α] in
/-- What a class loses, relative to its size, is at most what its harmonic number loses. -/
theorem lost_add_priceWithin_le [DecidableEq α] [DecidableEq κ] {J : Finset κ} (cls : α → κ) {S S' : Finset α}
    (sub : S' ⊆ S) {v : α} (entered : cls v ∈ J) :
    (((S.filter fun q => cls q = cls v) \ S').card : ℝ≥0∞) *
        ((S.filter fun q => cls q = cls v).card : ℝ≥0∞)⁻¹ + priceWithin J cls S' ≤ priceWithin J cls S := by
  classical
  have inside : (S'.filter fun q => cls q = cls v) ⊆ S.filter fun q => cls q = cls v :=
    Finset.filter_subset_filter _ sub
  have lost : ((S.filter fun q => cls q = cls v) \ S').card =
      (S.filter fun q => cls q = cls v).card - (S'.filter fun q => cls q = cls v).card := by
    rw [← Finset.card_sdiff_of_subset inside]
    congr 1
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and]
    exact ⟨fun ⟨here, out⟩ => ⟨here, fun back => absurd back out⟩, fun ⟨here, out⟩ => ⟨here, fun back => out back here.2⟩⟩
  have terms (T : Finset α) : priceWithin J cls T = harmonicSum (T.filter fun q => cls q = cls v).card +
      ∑ c ∈ J.erase (cls v), harmonicSum (T.filter fun q => cls q = c).card := by
    rw [priceWithin, ← Finset.add_sum_erase _ _ entered]
    congr!
  rw [terms S, terms S', lost, ← add_assoc]
  refine add_le_add (lost_div_add_harmonicSum_le (Finset.card_le_card inside)) (Finset.sum_le_sum fun c _ => ?_)
  exact harmonicSum_mono (Finset.card_le_card (Finset.filter_subset_filter _ sub))

section Average

variable [DiscreteMeasurableSpace Ω] {μ : Measure Ω} {holds : Ω → List Law → α}

open Classical in
/-- **The chance to be hit.**  An anonymous agent loses its picture with the probability that a random picture of its
class is excluded. -/
theorem Anonymous.chance_lost {see : List α → τ} (blind : Blind see cls)
    (agent : Anonymous Sat picture cls μ holds) (source : List Law → List τ → Law)
    (soFar : ∀ ω n, (remaining Sat picture
      (play (fun laws => source laws (seenDuring see (holds ω) laws)) n)).Nonempty) (n : ℕ) :
    let now (ω : Ω) (n : ℕ) : List Law := play (fun laws => source laws (seenDuring see (holds ω) laws)) n
    let mates (ω : Ω) : Finset α :=
      (remaining Sat picture (now ω n)).filter fun q => cls q = cls (holds ω (now ω n))
    ∫⁻ ω, (if holds ω (now ω n) ∉ remaining Sat picture (now ω (n + 1)) then 1 else 0) ∂μ =
      ∫⁻ ω, ((mates ω \ remaining Sat picture (now ω (n + 1))).card : ℝ≥0∞) * ((mates ω).card : ℝ≥0∞)⁻¹ ∂μ := by
  intro now mates
  let v (ω : Ω) : α := holds ω (now ω n)
  let S' (ω : Ω) : Finset α := remaining Sat picture (now ω (n + 1))
  let f (x y : α) (ω : Ω) : ℝ≥0∞ := if v ω = x ∧ y ∈ mates ω ∧ x ∉ S' ω then ((mates ω).card : ℝ≥0∞)⁻¹ else 0
  let g (x y : α) (ω : Ω) : ℝ≥0∞ := if v ω = y ∧ x ∈ mates ω ∧ x ∉ S' ω then ((mates ω).card : ℝ≥0∞)⁻¹ else 0
  have here (ω : Ω) : v ω ∈ mates ω := Finset.mem_filter.mpr ⟨agent.honest ω _ (soFar ω n), rfl⟩
  have left (ω : Ω) : ∑ x, ∑ y, f x y ω = if v ω ∉ S' ω then 1 else 0 := by
    rw [Finset.sum_eq_single (v ω)]
    · by_cases out : v ω ∉ S' ω
      · have positive : ((mates ω).card : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr ⟨_, here ω⟩).ne'
        rw [ite_eq_left out]
        simp only [f, true_and, out, and_true, not_false_eq_true]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          ENNReal.mul_inv_cancel positive (ENNReal.natCast_ne_top _)]
      · rw [ite_eq_right out]
        exact Finset.sum_eq_zero fun y _ => ite_eq_right fun ⟨_, _, no⟩ => out no
    · exact fun x _ other => Finset.sum_eq_zero fun y _ => ite_eq_right fun ⟨equal, _⟩ => other equal.symm
    · exact fun none => absurd (Finset.mem_univ _) none
  have right (ω : Ω) : ∑ x, ∑ y, g x y ω =
      ((mates ω \ S' ω).card : ℝ≥0∞) * ((mates ω).card : ℝ≥0∞)⁻¹ := by
    have inner (x : α) : ∑ y, g x y ω = if x ∈ mates ω \ S' ω then ((mates ω).card : ℝ≥0∞)⁻¹ else 0 := by
      rw [Finset.sum_eq_single (v ω)]
      · simp only [g, true_and, Finset.mem_sdiff]
      · exact fun y _ other => ite_eq_right fun ⟨equal, _⟩ => other equal.symm
      · exact fun none => absurd (Finset.mem_univ _) none
    simp only [inner]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  -- `x` and `y` trade places
  have equal (x y : α) : ∫⁻ ω, f x y ω ∂μ = ∫⁻ ω, g x y ω ∂μ := by
    by_cases same : cls x = cls y
    · obtain ⟨s, preserving, trade⟩ := agent.trade x y same
      rw [← preserving.lintegral_comp (f := g x y) Measurable.of_discrete]
      refine lintegral_congr fun ω => ?_
      -- if the first one holds `x`, and `y` is possible, the other one holds `y`, and the laws are the same
      have moves {ω₁ ω₂ : Ω} {x y : α} (same : cls x = cls y)
          (trade : ∀ laws, x ∈ remaining Sat picture laws → y ∈ remaining Sat picture laws →
            holds ω₂ laws = exchange x y (holds ω₁ laws))
          (holding : v ω₁ = x) (hy : y ∈ mates ω₁) :
          v ω₂ = y ∧ x ∈ mates ω₂ ∧ mates ω₂ = mates ω₁ ∧ S' ω₂ = S' ω₁ := by
        have hx : x ∈ remaining Sat picture (now ω₁ n) := holding ▸ agent.honest ω₁ _ (soFar ω₁ n)
        have hy' : y ∈ remaining Sat picture (now ω₁ n) := (Finset.mem_filter.mp hy).1
        have laws := play_trade blind (agent.keeps ω₁) same trade source hx hy' holding
        have one : now ω₂ n = now ω₁ n := laws n (Nat.le_succ n)
        have two : now ω₂ (n + 1) = now ω₁ (n + 1) := laws (n + 1) le_rfl
        have value : v ω₂ = y := by
          change holds ω₂ (now ω₂ n) = y
          rw [one, trade _ hx hy', show holds ω₁ (now ω₁ n) = x from holding, exchange_left]
        have alike : mates ω₂ = mates ω₁ := by
          change (remaining Sat picture (now ω₂ n)).filter (fun q => cls q = cls (v ω₂)) =
            (remaining Sat picture (now ω₁ n)).filter fun q => cls q = cls (v ω₁)
          rw [one, value, holding, same]
        refine ⟨value, ?_, alike, ?_⟩
        · rw [alike]
          exact Finset.mem_filter.mpr ⟨hx, by rw [show holds ω₁ (now ω₁ n) = x from holding]⟩
        · change remaining Sat picture (now ω₂ (n + 1)) = remaining Sat picture (now ω₁ (n + 1))
          rw [two]
      by_cases holding : v ω = x ∧ y ∈ mates ω
      · obtain ⟨value, inside, alike, next⟩ := moves same (trade ω) holding.1 holding.2
        rw [alike] at inside
        simp only [f, g, holding, value, inside, alike, next, true_and]
      · have other : ¬ (v (s ω) = y ∧ x ∈ mates (s ω)) := fun back => holding (by
          obtain ⟨value, inside, _⟩ := moves (ω₁ := s ω) (ω₂ := ω) (x := y) (y := x) same.symm
            (fun laws hy hx => by rw [trade ω laws hx hy, exchange_comm y x, exchange_exchange]) back.1 back.2
          exact ⟨value, inside⟩)
        simp only [f, g]
        rw [ite_eq_right fun ⟨one, two, _⟩ => holding ⟨one, two⟩, ite_eq_right fun ⟨one, two, _⟩ => other ⟨one, two⟩]
    · have zero (ω : Ω) : f x y ω = 0 := ite_eq_right fun ⟨one, two, _⟩ => same (by
        rw [← one]; exact (Finset.mem_filter.mp two).2.symm)
      have zero' (ω : Ω) : g x y ω = 0 := ite_eq_right fun ⟨one, two, _⟩ => same (by
        rw [← one]; exact (Finset.mem_filter.mp two).2)
      simp only [zero, zero']
  calc ∫⁻ ω, (if v ω ∉ S' ω then 1 else 0) ∂μ = ∫⁻ ω, ∑ x, ∑ y, f x y ω ∂μ :=
        lintegral_congr fun ω => (left ω).symm
    _ = ∑ x, ∑ y, ∫⁻ ω, f x y ω ∂μ := by
        rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
        exact Finset.sum_congr rfl fun x _ => lintegral_finsetSum _ fun _ _ => Measurable.of_discrete
    _ = ∑ x, ∑ y, ∫⁻ ω, g x y ω ∂μ :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => equal x y
    _ = ∫⁻ ω, ∑ x, ∑ y, g x y ω ∂μ := by
        rw [lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
        exact (Finset.sum_congr rfl fun x _ => lintegral_finsetSum _ fun _ _ => Measurable.of_discrete).symm
    _ = _ := lintegral_congr right

/-- **An anonymous agent pays no more than the classes are worth that it enters**, whatever a source does with what it
sees. -/
theorem Anonymous.averageWatched_add_one_le_within [IsProbabilityMeasure μ] {see : List α → τ} (blind : Blind see cls)
    (agent : Anonymous Sat picture cls μ holds) (source : List Law → List τ → Law)
    (soFar : ∀ ω, SatisfiableSoFar Sat (watched see source (holds ω))) {J : Finset κ}
    (enters : ∀ ω n, cls (holds ω (history (watched see source (holds ω)) n)) ∈ J) :
    averageWatched μ see source holds + 1 ≤ priceWithin J cls (remaining Sat picture []) := by
  classical
  let now (ω : Ω) (n : ℕ) : List Law := play (fun laws => source laws (seenDuring see (holds ω) laws)) n
  have record (ω : Ω) (n : ℕ) : history (watched see source (holds ω)) n = now ω n := history_sourceOf _ n
  simp only [record] at enters
  have some (ω : Ω) (n : ℕ) : (remaining Sat picture (now ω n)).Nonempty := by
    obtain ⟨w, still⟩ := soFar ω n
    rw [record] at still
    exact ⟨picture w, mem_remaining.mpr ⟨w, still, rfl⟩⟩
  let lost (n : ℕ) : ℝ≥0∞ :=
    ∫⁻ ω, (if holds ω (now ω n) ∉ remaining Sat picture (now ω (n + 1)) then 1 else 0) ∂μ
  let worth (n : ℕ) : ℝ≥0∞ := ∫⁻ ω, priceWithin J cls (remaining Sat picture (now ω n)) ∂μ
  have step (n : ℕ) : lost n + worth (n + 1) ≤ worth n := by
    have chance := agent.chance_lost blind source some n
    simp only at chance
    change (∫⁻ ω, (if holds ω (now ω n) ∉ remaining Sat picture (now ω (n + 1)) then 1 else 0) ∂μ) + _ ≤ _
    rw [chance, ← lintegral_add_left Measurable.of_discrete]
    refine lintegral_mono fun ω => ?_
    refine lost_add_priceWithin_le cls ?_ (enters ω n)
    exact remaining_append_subset _ _ _ _
  have total (K : ℕ) : ∑ n ∈ Finset.range K, lost n + worth K ≤ worth 0 := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add le_rfl (step K)).trans ih
  have least (K : ℕ) : 1 ≤ worth K := by
    calc (1 : ℝ≥0∞) = ∫⁻ _ω, 1 ∂μ := by simp
      _ ≤ worth K := lintegral_mono fun ω => by
          have here : 0 < ((remaining Sat picture (now ω K)).filter fun q => cls q = cls (holds ω (now ω K))).card :=
            Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨agent.honest ω _ (some ω K), rfl⟩⟩
          calc (1 : ℝ≥0∞) = harmonicSum 1 := by simp [harmonicSum]
            _ ≤ harmonicSum _ := harmonicSum_mono here
            _ ≤ _ := by
                rw [priceWithin]
                refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (enters ω K))
                congr!
  have start : worth 0 = priceWithin J cls (remaining Sat picture []) := by
    change ∫⁻ _ω, priceWithin J cls (remaining Sat picture []) ∂μ = _
    simp
  have enough : 1 ≤ priceWithin J cls (remaining Sat picture []) := start ▸ least 0
  have bounded : ∑' n, lost n ≤ priceWithin J cls (remaining Sat picture []) - 1 :=
    ENNReal.tsum_le_of_sum_range_le fun K =>
      ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top
        ((add_le_add le_rfl (least K)).trans ((total K).trans start.le))
  have count : averageWatched μ see source holds ≤ ∑' n, lost n := by
    refine (lintegral_encard_le μ
      (E := fun n => {ω | holds ω (now ω n) ∉ remaining Sat picture (now ω (n + 1))})
      (fun n => MeasurableSet.of_discrete) fun ω n changed out => ?_).trans (le_of_eq ?_)
    · refine changed ?_
      rw [record, record]
      exact agent.keeps ω (now ω n) _ out
    · refine tsum_congr fun n => ?_
      change _ = ∫⁻ ω, (if holds ω (now ω n) ∉ remaining Sat picture (now ω (n + 1)) then 1 else 0) ∂μ
      rw [← lintegral_indicator_one MeasurableSet.of_discrete]
      refine lintegral_congr fun ω => ?_
      simp only [Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]
  calc averageWatched μ see source holds + 1 ≤ priceWithin J cls (remaining Sat picture []) - 1 + 1 :=
        add_le_add (count.trans bounded) le_rfl
    _ = _ := tsub_add_cancel_of_le enough

/-- **An anonymous agent pays no more than its classes are worth**, whatever a source does with what it sees. -/
theorem Anonymous.averageWatched_add_one_le [Fintype κ] [IsProbabilityMeasure μ] {see : List α → τ}
    (blind : Blind see cls) (agent : Anonymous Sat picture cls μ holds) (source : List Law → List τ → Law)
    (soFar : ∀ ω, SatisfiableSoFar Sat (watched see source (holds ω))) :
    averageWatched μ see source holds + 1 ≤ classPrice cls (remaining Sat picture []) :=
  agent.averageWatched_add_one_le_within blind source soFar (J := Finset.univ) fun _ _ => Finset.mem_univ _

end Average

end Anonymous

/-! ## Ways of watching that cannot tell two pictures of a class apart -/

section Ways

variable {cls : α → κ}

theorem blind_delayed (cls : α → κ) (d : ℕ) : Blind (delayed cls d) cls := by
  intro past x y same _ _ k
  simp only [delayed, List.reverse_append, List.reverse_replicate]
  rcases Nat.lt_or_ge d k with less | le
  · simp [List.getElem?_append_left, less, same]
  · rw [List.getElem?_append_right (by simpa using le), List.getElem?_append_right (by simpa using le)]
    simp

theorem blind_inTurn {κ' : Type*} (look : ℕ → α → κ') (cls : α → κ)
    (alike : ∀ x y, cls x = cls y → ∀ n, look n x = look n y) : Blind (inTurn look) cls := by
  intro past x y same _ _ k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [inTurn, List.replicate_succ', ← List.append_assoc, List.getLast?_concat, List.length_append,
      List.length_replicate, List.length_singleton, Option.map_some, alike x y same]

open Classical in
/-- Every picture that was given up, at the stage at which this happened. -/
noncomputable def givenUp : List α → List (Option α)
  | [] => []
  | [_] => []
  | p :: q :: more => (if p = q then none else some p) :: givenUp (q :: more)

/-- The source sees at every stage the class of the present picture, and it sees every picture that has been given
up. -/
noncomputable def classAndGivenUp (cls : α → κ) (pictures : List α) : List κ × List (Option α) :=
  (pictures.map cls, givenUp pictures)

theorem givenUp_rest (x y : α) (k : ℕ) : givenUp (List.replicate k x) = givenUp (List.replicate k y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.replicate_succ, List.replicate_succ, List.replicate_succ, List.replicate_succ, givenUp, givenUp,
        ← List.replicate_succ, ← List.replicate_succ, ih]
      simp

/-- **What has been given up may be told.** -/
theorem blind_classAndGivenUp (cls : α → κ) : Blind (classAndGivenUp cls) cls := by
  intro past x y same noX noY k
  refine Prod.ext (by simp [classAndGivenUp, same]) ?_
  change givenUp (past ++ List.replicate k x) = givenUp (past ++ List.replicate k y)
  induction past with
  | nil => simpa using givenUp_rest x y k
  | cons p past ih =>
    have next := ih (fun h => noX (List.mem_cons_of_mem _ h)) fun h => noY (List.mem_cons_of_mem _ h)
    cases past with
    | cons q past =>
      simp only [List.cons_append, givenUp] at next ⊢
      rw [next]
    | nil =>
      cases k with
      | zero => rfl
      | succ k =>
        have hx : p ≠ x := fun equal => noX (by simp [equal])
        have hy : p ≠ y := fun equal => noY (by simp [equal])
        simp only [List.nil_append] at next
        rw [List.replicate_succ, List.replicate_succ] at next ⊢
        simp only [List.cons_append, List.nil_append, givenUp, hx, hy, ite_false, next]

theorem findsOut_classAndGivenUp (cls : α → κ) : FindsOut (classAndGivenUp cls) cls := by
  refine fun s => ⟨0, fun past past' x y long long' same => ?_⟩
  have seen := congrArg (fun p : List κ × List (Option α) => p.1.getLast?) (same 0 le_rfl)
  simpa [classAndGivenUp] using seen

end Ways

/-! ## A hidden order in each class -/

section HiddenOrder

variable [Fintype α]

/-- First the place of the class; within the class the hidden order of the pictures. -/
noncomputable def rank (place : κ → ℕ) (cls : α → κ) (order : Numberings α) (p : α) :
    ℕ ×ₗ Fin (Fintype.card α) := toLex (place (cls p), order p)

theorem rank_injective (place : κ → ℕ) (cls : α → κ) (order : Numberings α) :
    Function.Injective (rank place cls order) := fun p q same => by
  have := congrArg (fun z => (ofLex z).2) same
  exact order.injective this

open Classical in
/-- The first member of a set. -/
noncomputable def leader [Nonempty α] (place : κ → ℕ) (cls : α → κ) (order : Numberings α) (S : Finset α) : α :=
  if some : S.Nonempty then (S.exists_min_image (rank place cls order) some).choose else Classical.arbitrary α

variable [Nonempty α] {place : κ → ℕ} {cls : α → κ} {order : Numberings α} {S : Finset α}

theorem leader_spec (some : S.Nonempty) :
    leader place cls order S ∈ S ∧
      ∀ q ∈ S, rank place cls order (leader place cls order S) ≤ rank place cls order q := by
  rw [leader, dite_eq_left some]
  exact (S.exists_min_image (rank place cls order) some).choose_spec

theorem leader_eq {p : α} (member : p ∈ S) (least : ∀ q ∈ S, rank place cls order p ≤ rank place cls order q) :
    leader place cls order S = p := by
  obtain ⟨inside, first⟩ := leader_spec (place := place) (cls := cls) (order := order) ⟨p, member⟩
  exact rank_injective place cls order (le_antisymm (first p member) (least _ inside))

omit [Nonempty α] in
theorem place_le_of_rank_le {p q : α} (le : rank place cls order p ≤ rank place cls order q) :
    place (cls p) ≤ place (cls q) := by
  rcases Prod.Lex.le_iff.mp le with less | ⟨same, _⟩
  · exact less.le
  · exact same.le

omit [Nonempty α] in
theorem measurePreserving_uniformOrder (s : Numberings α ≃ Numberings α) :
    MeasurePreserving s (uniformOrder α) (uniformOrder α) := by
  classical
  refine ⟨Measurable.of_discrete, Measure.ext fun A _ => ?_⟩
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, uniformOrder, uniformOn_univ, uniformOn_univ,
    ← Equiv.image_symm_eq_preimage, Measure.count_injective_image s.symm.injective]

/-- The order in which `x` and `y` have traded places. -/
noncomputable def tradeOrder (x y : α) : Numberings α ≃ Numberings α := Equiv.equivCongr (exchange x y) (Equiv.refl _)

/-- If `x` and `y` of one class trade places in the order, they trade places at the head of every set that contains
both. -/
theorem leader_tradeOrder {x y : α} (same : cls x = cls y) (hx : x ∈ S) (hy : y ∈ S) :
    leader place cls (tradeOrder x y order) S = exchange x y (leader place cls order S) := by
  have stays {z : α} (inside : z ∈ S) : exchange x y z ∈ S := by
    by_cases isX : z = x
    · rw [isX, exchange_left]; exact hy
    · by_cases isY : z = y
      · rw [isY, exchange_right]; exact hx
      · rwa [exchange_of_ne isX isY]
  have moved (z : α) : rank place cls (tradeOrder x y order) z = rank place cls order (exchange x y z) := by
    have class_eq : cls (exchange x y z) = cls z := by
      by_cases isX : z = x
      · rw [isX, exchange_left, same]
      · by_cases isY : z = y
        · rw [isY, exchange_right, same]
        · rw [exchange_of_ne isX isY]
    have inverse : (exchange x y).symm z = exchange x y z := by rw [Equiv.symm_apply_eq, exchange_exchange]
    simp [rank, tradeOrder, class_eq, inverse]
  obtain ⟨inside, first⟩ := leader_spec (place := place) (cls := cls) (order := order) ⟨x, hx⟩
  refine leader_eq (stays inside) fun q member => ?_
  rw [moved, moved, exchange_exchange]
  exact first _ (stays member)

/-- The agent holds the first possible picture: it goes through the classes in the order of their places, and within a
class in the hidden order. -/
noncomputable def hiddenOrder (Sat : World → Law → Prop) (picture : World → α) (place : κ → ℕ) (cls : α → κ)
    (order : Numberings α) (laws : List Law) : α := leader place cls order (remaining Sat picture laws)

/-- Nobody can tell the pictures of a class apart if their order is hidden. -/
theorem anonymous_hiddenOrder (Sat : World → Law → Prop) (picture : World → α) {place : κ → ℕ}
    (injective : Function.Injective place) (cls : α → κ) :
    Anonymous Sat picture cls (uniformOrder α) (hiddenOrder Sat picture place cls) where
  honest order laws some := (leader_spec some).1
  keeps order laws law still := by
    have sub := remaining_append_subset Sat picture laws [law]
    exact leader_eq still fun q inside => (leader_spec ⟨_, sub still⟩).2 q (sub inside)
  known order order' laws some := by
    have first := leader_spec (place := place) (cls := cls) (order := order) some
    have second := leader_spec (place := place) (cls := cls) (order := order') some
    exact injective (le_antisymm (place_le_of_rank_le (first.2 _ second.1)) (place_le_of_rank_le (second.2 _ first.1)))
  trade x y same := ⟨tradeOrder x y, measurePreserving_uniformOrder _, fun _ _ hx hy => leader_tradeOrder same hx hy⟩

end HiddenOrder

/-! ## The exact price -/

/-- **The exact price of being watched.**  Let a source see everything about the class of a picture at which somebody
rests, but nothing that tells two pictures of one class apart before they are given up.  Then one agent with coins
keeps its average number of changes at or below `H n₁ + H n₂ + … - 1`, whatever the source does; and every agent with
coins, whose picture is always possible, meets a source that makes it pay that much. -/
theorem exact_price_of_being_watched [Nonempty World] [Fintype α] [Fintype κ] {Sat : World → Law → Prop}
    {picture : World → α} {exclude : α → Law} {nothing : Law} (excludes : ∀ w p, Sat w (exclude p) ↔ picture w ≠ p)
    (idle : ∀ w, Sat w nothing) {see : List α → τ} {cls : α → κ} (blind : Blind see cls) (finds : FindsOut see cls) :
    (∃ hold : Numberings α → List Law → α,
      (∀ order laws, (remaining Sat picture laws).Nonempty → hold order laws ∈ remaining Sat picture laws) ∧
      ∀ source : List Law → List τ → Law, (∀ order, SatisfiableSoFar Sat (watched see source (hold order))) →
        averageWatched (uniformOrder α) see source hold + 1 ≤ classPrice cls (remaining Sat picture [])) ∧
    ∀ {Ω : Type uO} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hold : Ω → List Law → α),
      (∀ laws p, MeasurableSet {ω | hold ω laws = p}) →
      (∀ laws, (remaining Sat picture laws).Nonempty → ∀ᵐ ω ∂μ, hold ω laws ∈ remaining Sat picture laws) →
      ∃ source : List Law → List τ → Law, (∀ hold, Satisfiable Sat (watched see source hold)) ∧
        classPrice cls (remaining Sat picture []) ≤ averageWatched μ see source hold + 1 := by
  have : Nonempty α := ‹Nonempty World›.map picture
  have injective : Function.Injective fun c : κ => (Fintype.equivFin κ c : ℕ) :=
    Fin.val_injective.comp (Fintype.equivFin κ).injective
  have agent := anonymous_hiddenOrder Sat picture injective cls
  refine ⟨⟨_, agent.honest, fun source soFar => agent.averageWatched_add_one_le blind source soFar⟩, ?_⟩
  intro Ω _ μ _ hold measurable honest
  exact exists_source_for_watched excludes idle finds measurable honest

end Mettapedia.Logic.WorldModel.DefiniteViews
