module

public import Mettapedia.Logic.WorldModel.DefiniteViews.ExclusionGame
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp

/-!
# The game of exclusion for a crowd that hides nothing

`B` members hold pictures, and everybody can see which.  A fact that rules out a picture moves only those who hold it.

* `crowd_pays`: however the members choose, some source forces `⌈B/2⌉ + ⌈B/3⌉ + … + ⌈B/N⌉` changes altogether.  With `k`
  pictures left, some picture is held by `⌈B/k⌉` members or more, and the source rules out that one.
* `spread_pays_no_more`: a public rule attains this.  Whoever has to move goes where few are.
* `as_steady_as_hidden`: if `B` is a multiple of `2, …, N`, this is `H N - 1` for each member on average, exactly what a
  hidden toss costs somebody who is alone.  In any case it is at most `N` changes more for the whole crowd
  (`crowd_le`).
* `one_member_can_be_chased`: but it does not protect everybody.  One member that the source has chosen can be forced to
  change `N - 1` times.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews.ExclusionGame

open Finset

universe u v

variable {α : Type u} [Fintype α] [DecidableEq α] {β : Type v} [Fintype β] [DecidableEq β]

/-- How often the members of a crowd are forced to change, altogether. -/
def moves (hold : β → List (Finset α) → α) (plan : ℕ → Finset α) (rounds : ℕ) : ℕ :=
  ∑ member, forced (hold member) plan rounds

/-- `⌈B/k⌉`: so many members at least share one of `k` pictures. -/
def share (B k : ℕ) : ℚ := (⌈(B : ℚ) / k⌉₊ : ℚ)

/-- `⌈B/2⌉ + ⌈B/3⌉ + … + ⌈B/N⌉`. -/
def crowdPrice (B N : ℕ) : ℚ := descent (share B) N

theorem share_nonneg (B k : ℕ) : 0 ≤ share B k := Nat.cast_nonneg _

theorem share_rises (B j k : ℕ) (positive : 1 ≤ j) (le : j ≤ k) : share B k ≤ share B j := by
  refine Nat.cast_le.mpr (Nat.ceil_mono ?_)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast positive) (by exact_mod_cast le)

omit [Fintype α] [DecidableEq β] in
/-- All moves, round by round. -/
theorem moves_eq_sum (hold : β → List (Finset α) → α) (plan : ℕ → Finset α) (rounds : ℕ) :
    (moves hold plan rounds : ℚ) =
      ∑ n ∈ range rounds, (#{member | hold member (told plan n) ∈ plan n} : ℚ) := by
  rw [moves]
  simp only [forced_eq_sum]
  rw [sum_comm]
  push_cast
  refine sum_congr rfl fun n _ => ?_
  rw [← natCast_card_filter]

/-! ## No crowd pays less -/

omit [Fintype α] [DecidableEq β] in
/-- If all `B` members hold one of `k` pictures, some picture is held by `⌈B/k⌉` members or more. -/
theorem exists_crowded {S : Finset α} (some_left : S.Nonempty) (holds : β → α) :
    ∃ x ∈ S, (∀ member, holds member ∈ S) → share (Fintype.card β) #S ≤ (#{member | holds member = x} : ℚ) := by
  by_cases inside : ∀ member, holds member ∈ S
  · obtain ⟨x, member, most⟩ := exists_max_image S (fun x => #{member | holds member = x}) some_left
    refine ⟨x, member, fun _ => ?_⟩
    have split := card_eq_sum_card_fiberwise (s := (univ : Finset β)) (t := S) (f := holds) fun b _ => inside b
    have bound := sum_le_card_nsmul S (fun x => #{member | holds member = x}) _ most
    rw [← split, card_univ, smul_eq_mul] at bound
    refine Nat.cast_le.mpr (Nat.ceil_le.mpr ?_)
    rw [div_le_iff₀ (by exact_mod_cast some_left.card_pos)]
    rw [mul_comm] at bound
    exact_mod_cast bound
  · obtain ⟨x, member⟩ := some_left
    exact ⟨x, member, fun all => absurd all inside⟩

/-- Rule out a picture that most members hold, as long as another one is left. -/
noncomputable def pressOn (hold : β → List (Finset α) → α) (facts : List (Finset α)) : Finset α :=
  if more : 1 < #(possible facts) then
    {(exists_crowded (card_pos.mp (Nat.zero_lt_one.trans more)) fun member => hold member facts).choose}
  else ∅

omit [DecidableEq β] in
theorem oneByOne_pressOn (hold : β → List (Finset α) → α) : OneByOne (pressOn hold) where
  one facts more := ⟨_, (exists_crowded (card_pos.mp (Nat.zero_lt_one.trans more)) fun member =>
    hold member facts).choose_spec.1, by rw [pressOn, dite_eq_left more]⟩
  stop facts few := by rw [pressOn, dite_eq_right (not_lt.mpr few)]

omit [DecidableEq β] in
/-- **However a crowd holds its pictures, some source makes it pay.**  The source looks only at what is held now. -/
theorem crowd_pays [Nonempty α] {hold : β → List (Finset α) → α} (sound : ∀ member, Sound (hold member)) :
    ∃ plan, Consistent plan ∧
      crowdPrice (Fintype.card β) (Fintype.card α) ≤ moves hold plan (Fintype.card α - 1) := by
  refine ⟨planOf (pressOn hold), (oneByOne_pressOn hold).consistent, ?_⟩
  rw [moves_eq_sum]
  refine descent_le_sum fun n less => ?_
  have left := (oneByOne_pressOn hold).card_possible (n := n) (by omega)
  have more : 1 < #(possible (told (planOf (pressOn hold)) n)) := by omega
  have some_left := card_pos.mp (Nat.zero_lt_one.trans more)
  have crowded := (exists_crowded some_left fun member => hold member (told (planOf (pressOn hold)) n)).choose_spec.2
    fun member => sound member _ some_left
  rw [← left]
  refine crowded.trans (Nat.cast_le.mpr (card_le_card fun member held => ?_))
  rw [mem_filter] at held ⊢
  refine ⟨mem_univ _, ?_⟩
  rw [planOf, ← told_planOf, pressOn, dite_eq_left more, mem_singleton]
  exact held.2

/-! ## A crowd that pays no more -/

omit [Fintype α] in
/-- If there is room for all, those who have no place yet can be given one, and nobody else moves. -/
theorem exists_places {S : Finset α} {room : ℕ} (enough : Fintype.card β ≤ #S * room) (settled : Finset β)
    (before : β → α) (inside : ∀ member ∈ settled, before member ∈ S)
    (fits : ∀ x ∈ S, #{member ∈ settled | before member = x} ≤ room) :
    ∃ after : β → α, (∀ member, after member ∈ S) ∧ (∀ member ∈ settled, after member = before member) ∧
      ∀ x ∈ S, #{member | after member = x} ≤ room := by
  -- by induction on the number of members without a place
  induction n : #settledᶜ generalizing settled before with
  | zero =>
    have all : settled = univ := compl_eq_empty_iff _ |>.mp (card_eq_zero.mp n)
    subst all
    exact ⟨before, fun member => inside member (mem_univ _), fun _ _ => rfl, fits⟩
  | succ n ih =>
    obtain ⟨newcomer, outside⟩ := card_pos.mp (by omega : 0 < #settledᶜ)
    rw [mem_compl] at outside
    -- some picture is not full, since the newcomer has no place yet
    obtain ⟨x, hx, free⟩ : ∃ x ∈ S, #{member ∈ settled | before member = x} < room := by
      by_contra full
      push Not at full
      have some_places : #S * room ≤ #settled := by
        rw [card_eq_sum_card_fiberwise (s := settled) (t := S) (f := before) inside, ← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ full
      have fewer : #settled < Fintype.card β := (card_lt_iff_ne_univ _).mpr fun all => outside (all ▸ mem_univ _)
      omega
    have elsewhere {member : β} (mem : member ∈ settled) : Function.update before newcomer x member = before member :=
      Function.update_of_ne (fun same => outside (by rwa [← same])) _ _
    obtain ⟨after, inside', keeps, fits'⟩ := ih (insert newcomer settled) (Function.update before newcomer x)
      (by
        intro member mem
        rcases mem_insert.mp mem with rfl | mem
        · rwa [Function.update_self]
        · rw [elsewhere mem]
          exact inside member mem)
      (by
        intro y hy
        rw [filter_insert, Function.update_self,
          filter_congr fun member mem => by rw [elsewhere mem]]
        split_ifs with here
        · subst here
          exact (card_insert_le _ _).trans free
        · exact fits y hy)
      (by rw [card_compl, card_insert_of_notMem outside]; rw [card_compl] at n; omega)
    refine ⟨after, inside', fun member mem => ?_, fits'⟩
    rw [keeps member (mem_insert_of_mem mem), elsewhere mem]

/-- `B` members have room on `k` pictures, with `⌈B/k⌉` places on each. -/
theorem room_for_all {k : ℕ} (positive : 0 < k) (B : ℕ) : B ≤ k * ⌈(B : ℚ) / k⌉₊ := by
  have := Nat.le_ceil ((B : ℚ) / k)
  rw [div_le_iff₀ (by exact_mod_cast positive), mul_comm] at this
  exact_mod_cast this

open Classical in
/-- Those who are settled stay, the others take places that are free.  Each of `k` pictures has `⌈B/k⌉` places. -/
noncomputable def resettle (S : Finset α) (settled : Finset β) (before : β → α) : β → α :=
  if places : ∃ after : β → α, (∀ member, after member ∈ S) ∧ (∀ member ∈ settled, after member = before member) ∧
      ∀ x ∈ S, #{member | after member = x} ≤ ⌈(Fintype.card β : ℚ) / #S⌉₊ then places.choose
  else before

/-- The crowd spreads over the possible pictures, and a member moves only when it must.  The rule may be public. -/
noncomputable def spread [Nonempty α] : List (Finset α) → β → α
  | [] => resettle univ ∅ fun _ => Classical.arbitrary α
  | fact :: earlier =>
    resettle (possible (fact :: earlier)) {member | spread earlier member ∈ possible (fact :: earlier)}
      (spread earlier)

theorem resettle_spec {S : Finset α} (some_left : S.Nonempty) {settled : Finset β} {before : β → α}
    (inside : ∀ member ∈ settled, before member ∈ S)
    (fits : ∀ x ∈ S, #{member ∈ settled | before member = x} ≤ ⌈(Fintype.card β : ℚ) / #S⌉₊) :
    (∀ member, resettle S settled before member ∈ S) ∧
      (∀ member ∈ settled, resettle S settled before member = before member) ∧
        ∀ x ∈ S, #{member | resettle S settled before member = x} ≤ ⌈(Fintype.card β : ℚ) / #S⌉₊ := by
  have places := exists_places (room_for_all some_left.card_pos _) settled before inside fits
  rw [resettle, dite_eq_left places]
  exact places.choose_spec

/-- Every member holds a possible picture, and none of `k` possible pictures is held by more than `⌈B/k⌉` members. -/
theorem spread_spec [Nonempty α] {facts : List (Finset α)} (some_left : (possible facts).Nonempty) :
    (∀ member : β, spread facts member ∈ possible facts) ∧
      ∀ x ∈ possible facts, #{member : β | spread facts member = x} ≤ ⌈(Fintype.card β : ℚ) / #(possible facts)⌉₊ := by
  induction facts with
  | nil =>
    have spec := resettle_spec (S := (univ : Finset α)) (settled := (∅ : Finset β))
      (before := fun _ => Classical.arbitrary α) univ_nonempty (by simp) (by simp)
    exact ⟨spec.1, spec.2.2⟩
  | cons fact earlier ih =>
    have before := ih (some_left.mono sdiff_subset)
    have spec := resettle_spec (S := possible (fact :: earlier))
      (settled := {member : β | spread earlier member ∈ possible (fact :: earlier)}) (before := spread earlier)
      some_left
      (fun member mem => (mem_filter.mp mem).2) fun x mem =>
        (card_le_card (filter_subset_filter _ (subset_univ _))).trans ((before.2 x (sdiff_subset mem)).trans
          (Nat.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast some_left.card_pos)
            (by exact_mod_cast card_le_card sdiff_subset))))
    exact ⟨spec.1, spec.2.2⟩

/-- Whoever is not hit stays. -/
theorem spread_stays [Nonempty α] {fact : Finset α} {earlier : List (Finset α)}
    (some_left : (possible (fact :: earlier)).Nonempty) {member : β} (not_hit : spread earlier member ∉ fact) :
    spread (fact :: earlier) member = spread earlier member := by
  have before := spread_spec (β := β) (some_left.mono (sdiff_subset : possible (fact :: earlier) ⊆ possible earlier))
  refine (resettle_spec (S := possible (fact :: earlier)) some_left
    (fun member mem => (mem_filter.mp mem).2) fun x mem =>
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans ((before.2 x (sdiff_subset mem)).trans
      (Nat.ceil_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast some_left.card_pos)
        (by exact_mod_cast card_le_card sdiff_subset))))).2.1 member (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  exact mem_sdiff.mpr ⟨before.1 member, not_hit⟩

theorem sound_spread [Nonempty α] (member : β) : Sound fun facts : List (Finset α) => spread facts member :=
  fun _ some_left => (spread_spec some_left).1 member

/-- **A crowd that spreads out pays no more than it must**, whatever the source does and however much it sees. -/
theorem spread_pays_no_more [Nonempty α] {plan : ℕ → Finset α} (consistent : Consistent plan) (rounds : ℕ) :
    (moves (fun (member : β) facts => spread facts member) plan rounds : ℚ) ≤
      crowdPrice (Fintype.card β) (Fintype.card α) := by
  rw [moves_eq_sum]
  refine sum_le_descent (share_nonneg _) consistent (fun n => ?_) rounds
  obtain ⟨inside, fits⟩ := spread_spec (β := β) (consistent n)
  have hits : #{member : β | spread (told plan n) member ∈ plan n} ≤
      #(possible (told plan n) ∩ plan n) * ⌈(Fintype.card β : ℚ) / #(possible (told plan n))⌉₊ := by
    rw [card_eq_sum_card_fiberwise (s := {member : β | spread (told plan n) member ∈ plan n})
      (t := possible (told plan n) ∩ plan n) (f := spread (told plan n)) fun member mem =>
        mem_inter.mpr ⟨inside member, (mem_filter.mp mem).2⟩, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x mem =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (fits x (mem_inter.mp mem).1)
  have lost : #(possible (told plan n) ∩ plan n) =
      #(possible (told plan n)) - #(possible (told plan (n + 1))) := by
    rw [told_succ, possible_cons]
    have := card_sdiff_add_card_inter (possible (told plan n)) (plan n)
    omega
  rw [lost] at hits
  refine le_trans (b := ((#(possible (told plan n)) - #(possible (told plan (n + 1))) : ℕ) : ℚ) *
    share (Fintype.card β) #(possible (told plan n))) ?_ (mul_cost_le (share_rises _) _ _)
  rw [share]
  exact_mod_cast hits

/-! ## What it is for each member -/

/-- **As steady as a hidden toss.**  If `B` is a multiple of `2, …, N`, the crowd pays `H N - 1` for each member. -/
theorem as_steady_as_hidden {B N : ℕ} (positive : 0 < N) (divides : ∀ k ∈ Icc 2 N, k ∣ B) :
    crowdPrice B N = B * (harmonic N - 1) := by
  rw [← descent_inv positive, crowdPrice, descent, descent, mul_sum]
  refine sum_congr rfl fun k member => ?_
  obtain ⟨c, rfl⟩ := divides k member
  have nonzero : (k : ℚ) ≠ 0 := by
    rw [mem_Icc] at member
    exact_mod_cast (by omega : k ≠ 0)
  have whole : ((k * c : ℕ) : ℚ) / k = (c : ℕ) := by
    push_cast
    field_simp
  rw [share, whole, Nat.ceil_natCast, ← whole, div_eq_mul_inv]

/-- A crowd never pays less than hidden tosses of its members would cost. -/
theorem hidden_le_crowdPrice {B N : ℕ} (positive : 0 < N) : B * (harmonic N - 1) ≤ crowdPrice B N := by
  rw [← descent_inv positive, crowdPrice, descent, descent, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [share, ← div_eq_mul_inv]
  exact Nat.le_ceil _

/-- And however large it is, to hide nothing costs it at most `N - H N` changes more. -/
theorem crowd_le {B N : ℕ} (positive : 0 < N) : crowdPrice B N ≤ B * (harmonic N - 1) + (N - harmonic N) := by
  have ones : descent (fun k => 1 - (k : ℚ)⁻¹) N = N - harmonic N := by
    have split : descent (fun k => 1 - (k : ℚ)⁻¹) N = descent (fun _ => 1) N - descent (fun k => (k : ℚ)⁻¹) N :=
      sum_sub_distrib _ _
    rw [split, descent_one, descent_inv positive, Nat.cast_sub positive]
    push_cast
    ring
  rw [← ones, ← descent_inv positive, crowdPrice, descent, descent, descent, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k member => ?_
  rw [mem_Icc] at member
  have k_pos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  -- `⌈B/k⌉ * k ≤ B + k - 1`
  have whole : ⌈(B : ℚ) / k⌉₊ * k ≤ B + (k - 1) := by
    have least : ⌈(B : ℚ) / k⌉₊ ≤ (B + (k - 1)) / k := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ k_pos]
      have := Nat.lt_div_mul_add (a := B + (k - 1)) (b := k) (by omega)
      exact_mod_cast (by omega : B ≤ (B + (k - 1)) / k * k)
    exact (Nat.mul_le_mul_right k least).trans (Nat.div_mul_le_self _ _)
  have whole' : (⌈(B : ℚ) / k⌉₊ : ℚ) * k ≤ B + (k - 1) := by
    have : ((⌈(B : ℚ) / k⌉₊ * k : ℕ) : ℚ) ≤ ((B + (k - 1) : ℕ) : ℚ) := by exact_mod_cast whole
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
  rw [share, ← mul_le_mul_iff_left₀ k_pos]
  calc (⌈(B : ℚ) / k⌉₊ : ℚ) * k ≤ B + (k - 1) := whole'
    _ = (B * (k : ℚ)⁻¹ + (1 - (k : ℚ)⁻¹)) * k := by field_simp

omit [Fintype β] [DecidableEq β] in
/-- **But a crowd does not protect everybody.**  One member that the source has chosen can be forced to change `N - 1`
times. -/
theorem one_member_can_be_chased [Nonempty α] {hold : β → List (Finset α) → α} (sound : ∀ member, Sound (hold member))
    (member : β) : ∃ plan, Consistent plan ∧ forced (hold member) plan (Fintype.card α - 1) = Fintype.card α - 1 :=
  ⟨_, chase_forces (sound member)⟩

/-- Twelve members and four pictures: thirteen changes altogether, `13/12` for each. -/
theorem twelve_members : crowdPrice 12 4 = 13 ∧ crowdPrice 12 4 / 12 = harmonic 4 - 1 := by
  have price : crowdPrice 12 4 = ((12 : ℕ) : ℚ) * (harmonic 4 - 1) :=
    as_steady_as_hidden (by omega) (by decide)
  have number : harmonic 4 - 1 = 13 / 12 := by simpa using four_pictures.2
  rw [price, number]
  norm_num

end Mettapedia.Logic.WorldModel.DefiniteViews.ExclusionGame
