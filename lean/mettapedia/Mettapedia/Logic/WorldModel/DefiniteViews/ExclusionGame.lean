module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# A game of exclusion

Somebody holds one of `N` possible pictures of the world.  Facts come in one after the other.  A fact rules out some of
the pictures, and one picture at least stays possible.  Whoever holds a picture that is ruled out has to take another
one.  How often can the source of the facts force this?

* **Without chance the game never comes to rest.**  A source that knows the rule of the holder forces `N - 1` changes
  (`chase_forces`), and a holder who knows the plan of the source is never forced at all (`forced_knowing`).  So
  whichever of the two models the other gains by it, at every depth (`never_at_rest`, `ladder`).
* **A hidden toss brings it to rest.**  Whoever tries the pictures in a random order is forced to change at most
  `H N - 1` times on average, whatever the source knows about the method.  The source may even watch every change and
  see every picture that was given up, if only it does not see the present one (`watched_le`, and `hidden_order_le` for
  a plan made in advance).  If it does see the present one, coins gain nothing (`seen_coins_gain_nothing`).  A source
  that rules the pictures out in a random order forces every rule to change exactly `H N - 1` times on average
  (`random_facts`).  So neither side gains anything by a deeper model of the other one (`at_rest`), and no other toss
  does better (`no_toss_does_better`).

All these prices have one form.  Let it cost `cost k` to lose one of `k` possible pictures.  Then the whole way down
from `N` pictures to one costs `cost 2 + … + cost N` (`sum_le_descent`, `descent_le_sum`): `N - 1` if every loss hits,
and `1/2 + … + 1/N` if one loss in `k` does.

Only forced changes are counted.  A holder who also changes without need changes more often.

The number `H N - 1` and the source that watches are from W. Maass, *On-line learning with an oblivious environment and
the power of randomization*, COLT 1991, Theorem 2.1 and Remark 2.2.  `DefiniteViews.RandomPrice` treats one mind with
infinitely many questions and arbitrary laws; here everything is finite, and an average is a sum over the `N!` orders of
the pictures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews.ExclusionGame

open Finset

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

/-! ## The game -/

/-- What is still possible after these facts, the latest first.  A fact is the set of pictures that it rules out. -/
def possible : List (Finset α) → Finset α
  | [] => univ
  | fact :: earlier => possible earlier \ fact

/-- What a plan has told after `n` rounds, the latest fact first. -/
def told (plan : ℕ → Finset α) : ℕ → List (Finset α)
  | 0 => []
  | n + 1 => plan n :: told plan n

/-- At every time some picture is still possible. -/
def Consistent (plan : ℕ → Finset α) : Prop := ∀ n, (possible (told plan n)).Nonempty

/-- A rule says which picture to hold, given the facts so far.  It is sound if this picture is possible. -/
def Sound (rule : List (Finset α) → α) : Prop :=
  ∀ facts, (possible facts).Nonempty → rule facts ∈ possible facts

/-- How often, in this number of rounds, a fact rules out the picture that is held. -/
def forced (rule : List (Finset α) → α) (plan : ℕ → Finset α) (rounds : ℕ) : ℕ :=
  #{n ∈ range rounds | rule (told plan n) ∈ plan n}

omit [Fintype α] [DecidableEq α] in
@[simp] theorem told_zero (plan : ℕ → Finset α) : told plan 0 = [] := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem told_succ (plan : ℕ → Finset α) (n : ℕ) : told plan (n + 1) = plan n :: told plan n := rfl

@[simp] theorem possible_nil : possible ([] : List (Finset α)) = univ := rfl

@[simp] theorem possible_cons (fact : Finset α) (earlier : List (Finset α)) :
    possible (fact :: earlier) = possible earlier \ fact := rfl

theorem possible_succ_subset (plan : ℕ → Finset α) (n : ℕ) :
    possible (told plan (n + 1)) ⊆ possible (told plan n) := sdiff_subset

theorem possible_subset (plan : ℕ → Finset α) {m n : ℕ} (le : m ≤ n) :
    possible (told plan n) ⊆ possible (told plan m) := by
  induction n, le using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact (possible_succ_subset plan n).trans ih

/-- A picture is possible exactly if no fact so far has ruled it out. -/
theorem mem_possible_told {plan : ℕ → Finset α} {n : ℕ} {x : α} :
    x ∈ possible (told plan n) ↔ ∀ m < n, x ∉ plan m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [told_succ, possible_cons, mem_sdiff, ih]
    constructor
    · rintro ⟨before, now⟩ m less
      rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
      · exact before m less
      · exact now
    · intro never
      exact ⟨fun m less => never m (Nat.lt_succ_of_lt less), never n (Nat.lt_succ_self n)⟩

/-- If some picture is never ruled out, the plan is consistent. -/
theorem Consistent.of_survivor {plan : ℕ → Finset α} {x : α} (survives : ∀ n, x ∉ plan n) : Consistent plan :=
  fun _ => ⟨x, mem_possible_told.mpr fun m _ => survives m⟩

/-- Some picture survives a consistent plan. -/
theorem Consistent.exists_survivor {plan : ℕ → Finset α} (consistent : Consistent plan) : ∃ x, ∀ n, x ∉ plan n := by
  by_contra none
  push Not at none
  choose time falls using none
  obtain ⟨x, member⟩ := consistent (univ.sup time + 1)
  exact mem_possible_told.mp member (time x) (Nat.lt_succ_of_le (le_sup (mem_univ x))) (falls x)

omit [Fintype α] in
theorem forced_eq_sum (rule : List (Finset α) → α) (plan : ℕ → Finset α) (rounds : ℕ) :
    forced rule plan rounds = ∑ n ∈ range rounds, if rule (told plan n) ∈ plan n then 1 else 0 :=
  card_filter _ _

omit [Fintype α] in
theorem forced_mono (rule : List (Finset α) → α) (plan : ℕ → Finset α) {m n : ℕ} (le : m ≤ n) :
    forced rule plan m ≤ forced rule plan n :=
  card_le_card (filter_subset_filter _ (range_subset_range.mpr le))

/-! ## The way down from `N` pictures to one -/

/-- What it costs to come down from `N` possible pictures to one, if it costs `cost k` to lose one of `k`. -/
def descent (cost : ℕ → ℚ) (N : ℕ) : ℚ := ∑ k ∈ Icc 2 N, cost k

/-- If each round costs at most what it costs to lose its pictures one by one, all rounds together cost at most the way
down to one picture. -/
theorem sum_le_descent {cost : ℕ → ℚ} (nonneg : ∀ k, 0 ≤ cost k) {plan : ℕ → Finset α} (consistent : Consistent plan)
    {spent : ℕ → ℚ}
    (each : ∀ n, spent n ≤ ∑ k ∈ Ioc #(possible (told plan (n + 1))) #(possible (told plan n)), cost k) (rounds : ℕ) :
    ∑ n ∈ range rounds, spent n ≤ descent cost (Fintype.card α) := by
  have upTo (n : ℕ) : ∑ m ∈ range n, spent m ≤ ∑ k ∈ Ioc #(possible (told plan n)) (Fintype.card α), cost k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_comm]
      refine (add_le_add (each n) ih).trans (le_of_eq ?_)
      exact sum_Ioc_consecutive cost (card_le_card (possible_succ_subset plan n)) (card_le_univ _)
  refine (upTo rounds).trans (sum_le_sum_of_subset_of_nonneg (fun k member => ?_) fun k _ _ => nonneg k)
  have some_left := (consistent rounds).card_pos
  rw [mem_Ioc] at member
  exact mem_Icc.mpr ⟨by omega, member.2⟩

/-- Losing several of `k` pictures at the price for `k` is no dearer than losing them one by one, if the price rises
when fewer are left. -/
theorem mul_cost_le {cost : ℕ → ℚ} (rises : ∀ j k, 1 ≤ j → j ≤ k → cost k ≤ cost j) (low high : ℕ) :
    ((high - low : ℕ) : ℚ) * cost high ≤ ∑ k ∈ Ioc low high, cost k := by
  have := card_nsmul_le_sum (Ioc low high) cost (cost high) fun k member => by
    rw [mem_Ioc] at member
    exact rises k high (by omega) member.2
  simpa [nsmul_eq_mul] using this

/-- One picture after the other: first one of `N`, at last one of two. -/
theorem descent_eq_sum (cost : ℕ → ℚ) (N : ℕ) : descent cost N = ∑ n ∈ range (N - 1), cost (N - n) := by
  refine sum_nbij' (fun k => N - k) (fun n => N - n) ?_ ?_ ?_ ?_ ?_
  · intro k member
    rw [mem_Icc] at member
    exact mem_range.mpr (by omega)
  · intro n member
    rw [mem_range] at member
    exact mem_Icc.mpr (by omega)
  · intro k member
    rw [mem_Icc] at member
    omega
  · intro n member
    rw [mem_range] at member
    omega
  · intro k member
    rw [mem_Icc] at member
    congr 1
    omega

/-- If one picture is lost in every round, and each loss costs at least its price, the whole way is paid. -/
theorem descent_le_sum {cost : ℕ → ℚ} {N : ℕ} {spent : ℕ → ℚ} (each : ∀ n, n + 1 < N → cost (N - n) ≤ spent n) :
    descent cost N ≤ ∑ n ∈ range (N - 1), spent n := by
  rw [descent_eq_sum]
  exact sum_le_sum fun n member => each n (by rw [mem_range] at member; omega)

theorem descent_one (N : ℕ) : descent (fun _ => 1) N = (N - 1 : ℕ) := by
  simp [descent, Nat.card_Icc]

/-- `1/2 + … + 1/N = H N - 1`. -/
theorem descent_inv {N : ℕ} (positive : 0 < N) : descent (fun k => (k : ℚ)⁻¹) N = harmonic N - 1 := by
  induction N, positive using Nat.le_induction with
  | base => simp [descent]
  | succ N one_le ih =>
    rw [descent, sum_Icc_succ_top (by omega), ← descent, ih, harmonic_succ]
    ring

/-! ## A source that answers -/

/-- What a source has told after `n` rounds, if it answers what has been told so far. -/
def replies (reply : List (Finset α) → Finset α) : ℕ → List (Finset α)
  | 0 => []
  | n + 1 => reply (replies reply n) :: replies reply n

/-- The facts of a source that answers. -/
def planOf (reply : List (Finset α) → Finset α) (n : ℕ) : Finset α := reply (replies reply n)

omit [Fintype α] [DecidableEq α] in
theorem told_planOf (reply : List (Finset α) → Finset α) (n : ℕ) : told (planOf reply) n = replies reply n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [told_succ, ih, replies, planOf]

/-- A source that rules out one possible picture at a time, and stops when one is left. -/
structure OneByOne (reply : List (Finset α) → Finset α) : Prop where
  one : ∀ facts, 1 < #(possible facts) → ∃ x ∈ possible facts, reply facts = {x}
  stop : ∀ facts, #(possible facts) ≤ 1 → reply facts = ∅

theorem OneByOne.card_possible {reply : List (Finset α) → Finset α} (oneByOne : OneByOne reply) {n : ℕ}
    (less : n < Fintype.card α) : #(possible (told (planOf reply) n)) = Fintype.card α - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have before := ih (by omega)
    obtain ⟨x, member, eq⟩ := oneByOne.one (told (planOf reply) n) (by omega)
    rw [told_succ, possible_cons, planOf, ← told_planOf, eq, sdiff_singleton_eq_erase, card_erase_of_mem member, before]
    omega

theorem OneByOne.consistent [Nonempty α] {reply : List (Finset α) → Finset α} (oneByOne : OneByOne reply) :
    Consistent (planOf reply) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [told_succ, possible_cons, planOf, ← told_planOf]
    by_cases more : 1 < #(possible (told (planOf reply) n))
    · obtain ⟨x, member, eq⟩ := oneByOne.one _ more
      rw [eq, sdiff_singleton_eq_erase, ← card_pos, card_erase_of_mem member]
      omega
    · rwa [oneByOne.stop _ (not_lt.mp more), sdiff_empty]

/-! ## Without chance: whoever models the other one wins -/

/-- Rule out the picture that is held, as long as another one is left. -/
def chase (rule : List (Finset α) → α) (facts : List (Finset α)) : Finset α :=
  if 1 < #(possible facts) then {rule facts} else ∅

theorem oneByOne_chase {rule : List (Finset α) → α} (sound : Sound rule) : OneByOne (chase rule) where
  one facts more := ⟨rule facts, sound facts (card_pos.mp (by omega)), by simp [chase, more]⟩
  stop facts few := by simp [chase, not_lt.mpr few]

/-- **To be seen, or predicted, costs `N - 1` changes.**  The source needs only the picture that is held at present. -/
theorem chase_forces [Nonempty α] {rule : List (Finset α) → α} (sound : Sound rule) :
    Consistent (planOf (chase rule)) ∧
      forced rule (planOf (chase rule)) (Fintype.card α - 1) = Fintype.card α - 1 := by
  refine ⟨(oneByOne_chase sound).consistent, ?_⟩
  rw [forced, filter_true_of_mem, card_range]
  intro n member
  rw [mem_range] at member
  have left := (oneByOne_chase sound).card_possible (n := n) (by omega)
  rw [planOf, ← told_planOf, chase, ite_eq_left (by omega)]
  exact mem_singleton_self _

/-- **Coins that everybody sees gain nothing.**  One and the same way to react, to the facts so far and to the picture
that is held at present, forces `N - 1` changes on every rule.  So it does so for every outcome of a toss. -/
theorem seen_coins_gain_nothing [Nonempty α] : ∃ react : List (Finset α) → α → Finset α, ∀ rule : List (Finset α) → α,
    Sound rule → Consistent (planOf fun facts => react facts (rule facts)) ∧
      forced rule (planOf fun facts => react facts (rule facts)) (Fintype.card α - 1) = Fintype.card α - 1 :=
  ⟨fun facts held => if 1 < #(possible facts) then {held} else ∅, fun _ sound => chase_forces sound⟩

/-- It never costs more. -/
theorem forced_le {rule : List (Finset α) → α} (sound : Sound rule) {plan : ℕ → Finset α} (consistent : Consistent plan)
    (rounds : ℕ) : forced rule plan rounds ≤ Fintype.card α - 1 := by
  have bound := sum_le_descent (cost := fun _ => 1) (fun _ => zero_le_one) consistent
    (spent := fun n => if rule (told plan n) ∈ plan n then 1 else 0) (fun n => ?_) rounds
  · rw [descent_one] at bound
    rw [forced_eq_sum]
    exact_mod_cast bound
  · rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    split_ifs with hit
    · have smaller : #(possible (told plan (n + 1))) < #(possible (told plan n)) :=
        card_lt_card ((ssubset_iff_of_subset (possible_succ_subset plan n)).mpr
          ⟨_, sound _ (consistent n), fun member => (mem_sdiff.mp member).2 hit⟩)
      exact_mod_cast (by omega : 1 ≤ #(possible (told plan n)) - #(possible (told plan (n + 1))))
    · positivity

/-- Hold this picture as long as it is possible. -/
noncomputable def holdFast (x : α) (facts : List (Finset α)) : α :=
  if x ∈ possible facts then x else if some_left : (possible facts).Nonempty then some_left.choose else x

theorem sound_holdFast (x : α) : Sound (holdFast x) := by
  intro facts some_left
  rw [holdFast]
  split_ifs with here
  · exact here
  · exact some_left.choose_spec

/-- **Whoever knows the plan is never forced to change.** -/
theorem forced_knowing {plan : ℕ → Finset α} (consistent : Consistent plan) :
    ∃ rule, Sound rule ∧ ∀ rounds, forced rule plan rounds = 0 := by
  obtain ⟨x, survives⟩ := consistent.exists_survivor
  refine ⟨holdFast x, sound_holdFast x, fun rounds => ?_⟩
  rw [forced, card_eq_zero, filter_eq_empty_iff]
  intro n _
  rw [holdFast, ite_eq_left (mem_possible_told.mpr fun m _ => survives m)]
  exact survives n

/-- No consistent plan forces more on this rule. -/
def BestPlan (rule : List (Finset α) → α) (rounds : ℕ) (plan : ℕ → Finset α) : Prop :=
  Consistent plan ∧ ∀ other, Consistent other → forced rule other rounds ≤ forced rule plan rounds

/-- No sound rule is forced less by this plan. -/
def BestRule (plan : ℕ → Finset α) (rounds : ℕ) (rule : List (Finset α) → α) : Prop :=
  Sound rule ∧ ∀ other, Sound other → forced rule plan rounds ≤ forced other plan rounds

/-- The first fact of the chase already hits. -/
theorem forced_chase_pos (rule : List (Finset α) → α) (two : 1 < Fintype.card α) {rounds : ℕ}
    (some_round : 0 < rounds) : 0 < forced rule (planOf (chase rule)) rounds := by
  refine lt_of_lt_of_le ?_ (forced_mono rule _ some_round)
  rw [forced, card_pos]
  refine ⟨0, mem_filter.mpr ⟨mem_range.mpr one_pos, ?_⟩⟩
  rw [planOf, ← told_planOf, chase, ite_eq_left (by simpa using two)]
  exact mem_singleton_self _

/-- **Without chance the game never comes to rest.**  If two pictures are possible, no rule and no plan are best
answers to each other. -/
theorem never_at_rest [Nonempty α] (two : 1 < Fintype.card α) {rounds : ℕ} (some_round : 0 < rounds)
    (rule : List (Finset α) → α) (plan : ℕ → Finset α) :
    ¬(BestPlan rule rounds plan ∧ BestRule plan rounds rule) := by
  rintro ⟨⟨consistent, best⟩, sound, least⟩
  obtain ⟨other, otherSound, never⟩ := forced_knowing consistent
  have nothing := least other otherSound
  have something := best _ (chase_forces sound).1
  have := forced_chase_pos rule two some_round
  rw [never] at nothing
  omega

/-- **Second-guessing has no last step.**  Let the source answer every rule with a best plan, and the holder every plan
with a best rule, for as long as they like.  Then at every depth whoever has thought one step further wins everything:
`N - 1` changes after a step of the source, none after a step of the holder. -/
theorem ladder [Nonempty α] {rounds : ℕ} (enough : Fintype.card α - 1 ≤ rounds) {rules : ℕ → List (Finset α) → α}
    {plans : ℕ → ℕ → Finset α} (start : Sound (rules 0)) (source : ∀ k, BestPlan (rules k) rounds (plans k))
    (holder : ∀ k, BestRule (plans k) rounds (rules (k + 1))) (k : ℕ) :
    forced (rules k) (plans k) rounds = Fintype.card α - 1 ∧ forced (rules (k + 1)) (plans k) rounds = 0 := by
  have sound : Sound (rules k) := by
    cases k with
    | zero => exact start
    | succ k => exact (holder k).1
  constructor
  · refine le_antisymm (forced_le sound (source k).1 rounds) ?_
    obtain ⟨consistent, all⟩ := chase_forces sound
    calc Fintype.card α - 1 = forced (rules k) (planOf (chase (rules k))) (Fintype.card α - 1) := all.symm
      _ ≤ forced (rules k) (planOf (chase (rules k))) rounds := forced_mono _ _ enough
      _ ≤ forced (rules k) (plans k) rounds := (source k).2 _ consistent
  · obtain ⟨other, otherSound, never⟩ := forced_knowing (source k).1
    have := (holder k).2 other otherSound
    rw [never] at this
    omega

/-! ## With a hidden toss: a better model gains nothing -/

/-- An order of the pictures: each has its place. -/
abbrev Arrangement (α : Type u) [Fintype α] : Type u := α ≃ Fin (Fintype.card α)

/-- The average over all orders of the pictures. -/
def average (f : Arrangement α → ℚ) : ℚ := (∑ order, f order) / Fintype.card (Arrangement α)

theorem card_arrangement_pos : 0 < Fintype.card (Arrangement α) :=
  Fintype.card_pos_iff.mpr ⟨Fintype.equivFin α⟩

theorem average_sum {ι : Type*} (s : Finset ι) (f : ι → Arrangement α → ℚ) :
    average (fun order => ∑ i ∈ s, f i order) = ∑ i ∈ s, average (f i) := by
  simp only [average]
  rw [sum_comm, sum_div]

theorem average_mono {f g : Arrangement α → ℚ} (le : ∀ order, f order ≤ g order) : average f ≤ average g :=
  div_le_div_of_nonneg_right (sum_le_sum fun order _ => le order) (Nat.cast_nonneg _)

/-- Hold the possible picture that comes first in this order. -/
noncomputable def firstBy [Nonempty α] (order : Arrangement α) (facts : List (Finset α)) : α :=
  if some_left : (possible facts).Nonempty then (exists_min_image (possible facts) order some_left).choose
  else Classical.arbitrary α

theorem firstBy_eq_iff [Nonempty α] {order : Arrangement α} {facts : List (Finset α)}
    (some_left : (possible facts).Nonempty) {x : α} :
    firstBy order facts = x ↔ x ∈ possible facts ∧ ∀ y ∈ possible facts, order x ≤ order y := by
  have spec := (exists_min_image (possible facts) order some_left).choose_spec
  rw [firstBy, dite_eq_left some_left]
  constructor
  · rintro rfl
    exact spec
  · rintro ⟨member, least⟩
    exact order.injective (le_antisymm (spec.2 x member) (least _ spec.1))

theorem sound_firstBy [Nonempty α] (order : Arrangement α) : Sound (firstBy order) :=
  fun _ some_left => ((firstBy_eq_iff some_left).mp rfl).1

/-- If two possible pictures trade places, they trade roles. -/
theorem firstBy_swap [Nonempty α] (order : Arrangement α) {facts : List (Finset α)} {x y : α}
    (hx : x ∈ possible facts) (hy : y ∈ possible facts) :
    firstBy ((Equiv.swap x y).trans order) facts = Equiv.swap x y (firstBy order facts) := by
  have stays (z : α) : Equiv.swap x y z ∈ possible facts ↔ z ∈ possible facts := by
    rcases eq_or_ne z x with rfl | not_x
    · simp [hx, hy]
    rcases eq_or_ne z y with rfl | not_y
    · simp [hx, hy]
    rw [Equiv.swap_apply_of_ne_of_ne not_x not_y]
  obtain ⟨member, least⟩ := (firstBy_eq_iff (order := order) ⟨x, hx⟩).mp rfl
  refine (firstBy_eq_iff ⟨x, hx⟩).mpr ⟨(stays _).mpr member, fun z hz => ?_⟩
  simpa using least _ ((stays z).mpr hz)

/-- What a source may have seen: the facts that it told, the latest first, and with each fact the picture that was given
up for it, if there was one. -/
abbrev Seen (α : Type u) : Type u := List (Finset α × Option α)

/-- What this source has seen after `n` rounds.  It knows whether each fact hit, and it sees every picture that was
given up.  It does not see the picture that is held at present. -/
def seen (source : Seen α → Finset α) (rule : List (Finset α) → α) : ℕ → Seen α
  | 0 => []
  | n + 1 =>
    (source (seen source rule n), if rule ((seen source rule n).map Prod.fst) ∈ source (seen source rule n) then
      some (rule ((seen source rule n).map Prod.fst)) else none) :: seen source rule n

/-- What a source that watches tells in each round. -/
def against (source : Seen α → Finset α) (rule : List (Finset α) → α) (n : ℕ) : Finset α := source (seen source rule n)

omit [Fintype α] in
theorem told_against (source : Seen α → Finset α) (rule : List (Finset α) → α) (n : ℕ) :
    told (against source rule) n = (seen source rule n).map Prod.fst := by
  induction n with
  | zero => rfl
  | succ n ih => rw [told_succ, ih, seen, List.map_cons, against]

omit [Fintype α] in
theorem length_seen (source : Seen α → Finset α) (rule : List (Finset α) → α) (n : ℕ) :
    (seen source rule n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seen, List.length_cons, ih]

/-- As long as two pictures are possible, the source has seen nothing that tells them apart. -/
theorem seen_swap [Nonempty α] (source : Seen α → Finset α) (order : Arrangement α) {x y : α} {n : ℕ}
    (hx : x ∈ possible (told (against source (firstBy order)) n))
    (hy : y ∈ possible (told (against source (firstBy order)) n)) :
    seen source (firstBy ((Equiv.swap x y).trans order)) n = seen source (firstBy order) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [told_succ, possible_cons, mem_sdiff] at hx hy
    have before := ih hx.1 hy.1
    rw [told_against, against] at hx hy
    rw [seen, seen, before, firstBy_swap order hx.1 hy.1]
    congr 2
    rcases eq_or_ne (firstBy order ((seen source (firstBy order) n).map Prod.fst)) x with is_x | not_x
    · rw [is_x, Equiv.swap_apply_left, ite_eq_right hx.2, ite_eq_right hy.2]
    rcases eq_or_ne (firstBy order ((seen source (firstBy order) n).map Prod.fst)) y with is_y | not_y
    · rw [is_y, Equiv.swap_apply_right, ite_eq_right hx.2, ite_eq_right hy.2]
    rw [Equiv.swap_apply_of_ne_of_ne not_x not_y]

/-- So a fact hits a hidden choice in the share of the pictures that it rules out, whatever the source has seen.  For
the proof, let the picture that is held trade places with each possible picture. -/
theorem sum_hit [Nonempty α] (source : Seen α → Finset α) (n : ℕ)
    (some_left : ∀ order : Arrangement α, (possible (told (against source (firstBy order)) n)).Nonempty) :
    ∑ order : Arrangement α, (if firstBy order (told (against source (firstBy order)) n) ∈
        against source (firstBy order) n then (1 : ℚ) else 0) =
      ∑ order : Arrangement α, (#(possible (told (against source (firstBy order)) n) ∩
        against source (firstBy order) n) : ℚ) * (#(possible (told (against source (firstBy order)) n)) : ℚ)⁻¹ := by
  let left (order : Arrangement α) : Finset α := possible (told (against source (firstBy order)) n)
  let fact (order : Arrangement α) : Finset α := against source (firstBy order) n
  let held (order : Arrangement α) : α := firstBy order (told (against source (firstBy order)) n)
  let trade (pair : (_ : Arrangement α) × α) : (_ : Arrangement α) × α :=
    ⟨(Equiv.swap (held pair.1) pair.2).trans pair.1, held pair.1⟩
  have here (order : Arrangement α) : held order ∈ left order := sound_firstBy order _ (some_left order)
  have same {order : Arrangement α} {x : α} (hx : x ∈ left order) :
      seen source (firstBy ((Equiv.swap (held order) x).trans order)) n = seen source (firstBy order) n :=
    seen_swap source order (here order) hx
  have same_left {order : Arrangement α} {x : α} (hx : x ∈ left order) :
      left ((Equiv.swap (held order) x).trans order) = left order := by
    simp only [left, told_against, same hx]
  have same_fact {order : Arrangement α} {x : α} (hx : x ∈ left order) :
      fact ((Equiv.swap (held order) x).trans order) = fact order := by
    simp only [fact, against, same hx]
  have new_held {order : Arrangement α} {x : α} (hx : x ∈ left order) :
      held ((Equiv.swap (held order) x).trans order) = x := by
    have facts : told (against source (firstBy ((Equiv.swap (held order) x).trans order))) n =
        told (against source (firstBy order)) n := by rw [told_against, told_against, same hx]
    calc held ((Equiv.swap (held order) x).trans order)
        = firstBy ((Equiv.swap (held order) x).trans order) (told (against source (firstBy order)) n) :=
          congrArg (firstBy ((Equiv.swap (held order) x).trans order)) facts
      _ = Equiv.swap (held order) x (held order) := firstBy_swap order (here order) hx
      _ = x := Equiv.swap_apply_left _ _
  have stays (pair : (_ : Arrangement α) × α) (member : pair ∈ univ.sigma left) : trade pair ∈ univ.sigma left := by
    have hx := (mem_sigma.mp member).2
    refine mem_sigma.mpr ⟨mem_univ _, ?_⟩
    simp only [trade]
    rw [same_left hx]
    exact here pair.1
  have twice (pair : (_ : Arrangement α) × α) (member : pair ∈ univ.sigma left) : trade (trade pair) = pair := by
    have hx := (mem_sigma.mp member).2
    obtain ⟨order, x⟩ := pair
    simp only [trade, new_held hx]
    congr 1
    ext z
    simp [Equiv.swap_comm x]
  calc ∑ order : Arrangement α, (if held order ∈ fact order then (1 : ℚ) else 0)
      = ∑ order : Arrangement α, ∑ _x ∈ left order,
          (if held order ∈ fact order then (1 : ℚ) else 0) * (#(left order) : ℚ)⁻¹ := by
        refine sum_congr rfl fun order _ => ?_
        have positive : (#(left order) : ℚ) ≠ 0 := by exact_mod_cast (some_left order).card_pos.ne'
        rw [sum_const, nsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ positive, mul_one]
    _ = ∑ pair ∈ univ.sigma left, (if held pair.1 ∈ fact pair.1 then (1 : ℚ) else 0) * (#(left pair.1) : ℚ)⁻¹ := by
        rw [sum_sigma]
    _ = ∑ pair ∈ univ.sigma left, (if pair.2 ∈ fact pair.1 then (1 : ℚ) else 0) * (#(left pair.1) : ℚ)⁻¹ := by
        refine sum_nbij' trade trade stays stays twice twice fun pair member => ?_
        have hx := (mem_sigma.mp member).2
        simp only [trade]
        rw [same_left hx, same_fact hx]
    _ = ∑ order : Arrangement α, (#(left order ∩ fact order) : ℚ) * (#(left order) : ℚ)⁻¹ := by
        rw [sum_sigma]
        refine sum_congr rfl fun order _ => ?_
        change ∑ x ∈ left order, (if x ∈ fact order then (1 : ℚ) else 0) * (#(left order) : ℚ)⁻¹ = _
        rw [← sum_mul, sum_boole, filter_mem_eq_inter]

/-- To lose one of fewer pictures costs more. -/
theorem inv_rises (j k : ℕ) (positive : 1 ≤ j) (le : j ≤ k) : (k : ℚ)⁻¹ ≤ (j : ℚ)⁻¹ :=
  inv_anti₀ (by exact_mod_cast positive) (by exact_mod_cast le)

/-- The shares that the facts of a consistent plan rule out add up to `H N - 1` at most. -/
theorem shares_le [Nonempty α] {plan : ℕ → Finset α} (consistent : Consistent plan) (rounds : ℕ) :
    ∑ n ∈ range rounds, (#(possible (told plan n) ∩ plan n) : ℚ) * (#(possible (told plan n)) : ℚ)⁻¹ ≤
      harmonic (Fintype.card α) - 1 := by
  rw [← descent_inv (Fintype.card_pos (α := α))]
  refine sum_le_descent (fun k => by positivity) consistent (fun n => ?_) rounds
  have lost : #(possible (told plan n) ∩ plan n) =
      #(possible (told plan n)) - #(possible (told plan (n + 1))) := by
    rw [told_succ, possible_cons]
    have := card_sdiff_add_card_inter (possible (told plan n)) (plan n)
    omega
  rw [lost]
  exact mul_cost_le (cost := fun k => (k : ℚ)⁻¹) inv_rises _ _

/-- **A hidden toss.**  Whoever tries the pictures in a random order is forced to change at most `H N - 1` times on
average, as long as nobody sees the picture that is held at present.  The source may know the method.  It may watch
every change, see every picture that was given up, and choose its next fact by that. -/
theorem watched_le [Nonempty α] {source : Seen α → Finset α}
    (consistent : ∀ order : Arrangement α, Consistent (against source (firstBy order))) (rounds : ℕ) :
    average (fun order => (forced (firstBy order) (against source (firstBy order)) rounds : ℚ)) ≤
      harmonic (Fintype.card α) - 1 := by
  have all : (Fintype.card (Arrangement α) : ℚ) ≠ 0 := by exact_mod_cast card_arrangement_pos.ne'
  calc average (fun order => (forced (firstBy order) (against source (firstBy order)) rounds : ℚ))
      = average (fun order => ∑ n ∈ range rounds, if firstBy order (told (against source (firstBy order)) n) ∈
          against source (firstBy order) n then (1 : ℚ) else 0) := by
        congr 1
        ext order
        rw [forced_eq_sum]
        push_cast
        rfl
    _ = average (fun order => ∑ n ∈ range rounds, (#(possible (told (against source (firstBy order)) n) ∩
          against source (firstBy order) n) : ℚ) * (#(possible (told (against source (firstBy order)) n)) : ℚ)⁻¹) := by
        rw [average_sum, average_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [average, average, sum_hit source n fun order => consistent order n]
    _ ≤ average (fun _ : Arrangement α => harmonic (Fintype.card α) - 1) :=
        average_mono fun order => shares_le (consistent order) rounds
    _ = harmonic (Fintype.card α) - 1 := by
        rw [average, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ all]

/-- In particular this holds for every plan that was made in advance. -/
theorem hidden_order_le [Nonempty α] {plan : ℕ → Finset α} (consistent : Consistent plan) (rounds : ℕ) :
    average (fun order => (forced (firstBy order) plan rounds : ℚ)) ≤ harmonic (Fintype.card α) - 1 := by
  have blind (rule : List (Finset α) → α) : against (fun before => plan before.length) rule = plan :=
    funext fun n => by rw [against, length_seen]
  have := watched_le (source := fun before => plan before.length) (fun order => by rwa [blind]) rounds
  simpa only [blind] using this

/-! ## A source that tosses too -/

/-- Rule the pictures out in this order, and keep the last one. -/
def inOrder (order : Arrangement α) (n : ℕ) : Finset α := {x | (order x : ℕ) = n ∧ n + 1 < Fintype.card α}

omit [DecidableEq α] in
theorem mem_inOrder {order : Arrangement α} {n : ℕ} {x : α} :
    x ∈ inOrder order n ↔ (order x : ℕ) = n ∧ n + 1 < Fintype.card α := by simp [inOrder]

theorem consistent_inOrder [Nonempty α] (order : Arrangement α) : Consistent (inOrder order) := by
  have positive := Fintype.card_pos (α := α)
  refine Consistent.of_survivor (x := order.symm ⟨Fintype.card α - 1, by omega⟩) fun n member => ?_
  rw [mem_inOrder, Equiv.apply_symm_apply] at member
  dsimp only at member
  omega

theorem mem_possible_inOrder {order : Arrangement α} {n : ℕ} (less : n < Fintype.card α) {x : α} :
    x ∈ possible (told (inOrder order) n) ↔ n ≤ order x := by
  rw [mem_possible_told]
  constructor
  · intro never
    by_contra earlier
    exact never _ (not_le.mp earlier) (mem_inOrder.mpr ⟨rfl, by omega⟩)
  · intro later m earlier member
    have := (mem_inOrder.mp member).1
    omega

omit [Fintype α] [DecidableEq α] in
/-- What has been told depends on the rounds so far only. -/
theorem told_congr {plan plan' : ℕ → Finset α} {n : ℕ} (same : ∀ m < n, plan m = plan' m) :
    told plan n = told plan' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [told_succ, told_succ, same n (Nat.lt_succ_self n), ih fun m less => same m (Nat.lt_succ_of_lt less)]

/-- Whatever picture a rule holds, it stands at each of the later places in equally many orders: let two places trade
their pictures.  Nothing told so far shows the difference. -/
theorem card_held_at (rule : List (Finset α) → α) {n j : ℕ} (le : n ≤ j) (less : j < Fintype.card α) :
    #{order : Arrangement α | (order (rule (told (inOrder order) n)) : ℕ) = j} =
      #{order : Arrangement α | (order (rule (told (inOrder order) n)) : ℕ) = n} := by
  let here : Fin (Fintype.card α) := ⟨n, by omega⟩
  let there : Fin (Fintype.card α) := ⟨j, less⟩
  have unseen (order : Arrangement α) : told (inOrder (order.trans (Equiv.swap here there))) n =
      told (inOrder order) n := by
    refine told_congr fun m earlier => ?_
    ext x
    rw [mem_inOrder, mem_inOrder, Equiv.trans_apply]
    refine and_congr_left fun _ => ?_
    rcases eq_or_ne (order x) here with eq | not_here
    · rw [eq, Equiv.swap_apply_left]
      simp only [here, there]
      omega
    rcases eq_or_ne (order x) there with eq | not_there
    · rw [eq, Equiv.swap_apply_right]
      simp only [here, there]
      omega
    rw [Equiv.swap_apply_of_ne_of_ne not_here not_there]
  have place (order : Arrangement α) (a : Fin (Fintype.card α)) (k : ℕ) (less' : k < Fintype.card α) :
      (a : ℕ) = k ↔ a = ⟨k, less'⟩ := ⟨fun same => Fin.ext same, fun same => congrArg Fin.val same⟩
  refine card_nbij' (fun order => order.trans (Equiv.swap here there))
    (fun order => order.trans (Equiv.swap here there))
    ?_ ?_ ?_ ?_
  · intro order member
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have held := (mem_filter.mp member).2
    rw [place order _ j less] at held
    rw [unseen, Equiv.trans_apply, held]
    exact congrArg Fin.val (Equiv.swap_apply_right here there)
  · intro order member
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have held := (mem_filter.mp member).2
    rw [place order _ n (by omega)] at held
    rw [unseen, Equiv.trans_apply, held]
    exact congrArg Fin.val (Equiv.swap_apply_left here there)
  · intro order _
    ext z
    simp
  · intro order _
    ext z
    simp

/-- So the next fact hits one time in `k`, if `k` pictures are left, whatever the rule. -/
theorem average_hit_inOrder {rule : List (Finset α) → α} (sound : Sound rule) {n : ℕ} (less : n + 1 < Fintype.card α) :
    average (fun order => if rule (told (inOrder order) n) ∈ inOrder order n then 1 else 0) =
      ((Fintype.card α - n : ℕ) : ℚ)⁻¹ := by
  have nonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have all : (0 : ℚ) < Fintype.card (Arrangement α) := by exact_mod_cast card_arrangement_pos
  have left : (0 : ℚ) < ((Fintype.card α - n : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < Fintype.card α - n)
  have split := card_eq_sum_card_fiberwise (s := (univ : Finset (Arrangement α))) (t := Ico n (Fintype.card α))
    (f := fun order => (order (rule (told (inOrder order) n)) : ℕ)) fun order _ => by
      have held := sound _ (consistent_inOrder order n)
      rw [mem_possible_inOrder (by omega)] at held
      exact mem_coe.mpr (mem_Ico.mpr ⟨held, Fin.is_lt _⟩)
  rw [card_univ, sum_congr rfl fun j member => card_held_at rule (mem_Ico.mp member).1 (mem_Ico.mp member).2, sum_const,
    Nat.card_Ico, smul_eq_mul] at split
  have hits : #{order : Arrangement α | rule (told (inOrder order) n) ∈ inOrder order n} =
      #{order : Arrangement α | (order (rule (told (inOrder order) n)) : ℕ) = n} := by
    congr 1
    ext order
    simp [mem_inOrder, less]
  have split' : (Fintype.card (Arrangement α) : ℚ) = ((Fintype.card α - n : ℕ) : ℚ) *
      #{order : Arrangement α | (order (rule (told (inOrder order) n)) : ℕ) = n} := by exact_mod_cast split
  rw [average, ← natCast_card_filter, hits, div_eq_iff all.ne', split', ← mul_assoc, inv_mul_cancel₀ left.ne', one_mul]

/-- After the last fact nothing more is forced. -/
theorem forced_inOrder (rule : List (Finset α) → α) (order : Arrangement α) {rounds : ℕ}
    (enough : Fintype.card α - 1 ≤ rounds) :
    forced rule (inOrder order) rounds = forced rule (inOrder order) (Fintype.card α - 1) := by
  refine le_antisymm (card_le_card fun n member => ?_) (forced_mono _ _ enough)
  rw [mem_filter] at member ⊢
  have := (mem_inOrder.mp member.2).2
  exact ⟨mem_range.mpr (by omega), member.2⟩

/-- **Facts in a random order** force every rule to change exactly `H N - 1` times on average.  The rule may know that
the order is random, and everything told so far. -/
theorem random_facts [Nonempty α] {rule : List (Finset α) → α} (sound : Sound rule) {rounds : ℕ}
    (enough : Fintype.card α - 1 ≤ rounds) :
    average (fun order => (forced rule (inOrder order) rounds : ℚ)) = harmonic (Fintype.card α) - 1 := by
  rw [← descent_inv (Fintype.card_pos (α := α)), descent_eq_sum]
  have rounds_apart : average (fun order => (forced rule (inOrder order) rounds : ℚ)) =
      ∑ n ∈ range (Fintype.card α - 1),
        average (fun order => if rule (told (inOrder order) n) ∈ inOrder order n then 1 else 0) := by
    rw [← average_sum]
    congr 1
    ext order
    rw [forced_inOrder rule order enough, forced_eq_sum]
    push_cast
    rfl
  rw [rounds_apart]
  refine sum_congr rfl fun n member => ?_
  rw [mem_range] at member
  exact average_hit_inOrder sound (by omega)

/-- **Two hidden tosses are at rest.**  If the holder tries the pictures in a random order, no plan forces more than
`H N - 1` changes on average.  If the source rules them out in a random order, no rule is forced less.  So neither side
gains anything by a deeper model of the other. -/
theorem at_rest [Nonempty α] {rounds : ℕ} (enough : Fintype.card α - 1 ≤ rounds) :
    (∀ plan : ℕ → Finset α, Consistent plan →
      average (fun order => (forced (firstBy order) plan rounds : ℚ)) ≤ harmonic (Fintype.card α) - 1) ∧
    ∀ rule : List (Finset α) → α, Sound rule →
      harmonic (Fintype.card α) - 1 ≤ average (fun order => (forced rule (inOrder order) rounds : ℚ)) :=
  ⟨fun _ consistent => hidden_order_le consistent rounds, fun _ sound => (random_facts sound enough).ge⟩

/-- **No other toss does better.**  Let the holder draw a rule with any chances, that is, with weights that add up to
one.  Some order of the facts still forces `H N - 1` changes on average. -/
theorem no_toss_does_better [Nonempty α] {Ω : Type*} [Fintype Ω] {chance : Ω → ℚ} (total : ∑ o, chance o = 1)
    {rule : Ω → List (Finset α) → α} (sound : ∀ o, Sound (rule o)) :
    ∃ order : Arrangement α, harmonic (Fintype.card α) - 1 ≤
      ∑ o, chance o * forced (rule o) (inOrder order) (Fintype.card α - 1) := by
  by_contra none
  push Not at none
  have all : (0 : ℚ) < Fintype.card (Arrangement α) := by exact_mod_cast card_arrangement_pos
  have mean : average (fun order : Arrangement α =>
      ∑ o, chance o * (forced (rule o) (inOrder order) (Fintype.card α - 1) : ℚ)) = harmonic (Fintype.card α) - 1 := by
    rw [average_sum]
    calc ∑ o, average (fun order : Arrangement α =>
          chance o * (forced (rule o) (inOrder order) (Fintype.card α - 1) : ℚ))
        = ∑ o, chance o * (harmonic (Fintype.card α) - 1) := by
          refine sum_congr rfl fun o _ => ?_
          rw [← random_facts (sound o) le_rfl, average, average, ← mul_sum, mul_div_assoc]
      _ = harmonic (Fintype.card α) - 1 := by rw [← sum_mul, total, one_mul]
  have less : average (fun order : Arrangement α =>
      ∑ o, chance o * (forced (rule o) (inOrder order) (Fintype.card α - 1) : ℚ)) < harmonic (Fintype.card α) - 1 := by
    rw [average, div_lt_iff₀ all]
    calc ∑ order : Arrangement α, ∑ o, chance o * (forced (rule o) (inOrder order) (Fintype.card α - 1) : ℚ)
        < ∑ _order : Arrangement α, (harmonic (Fintype.card α) - 1) :=
          sum_lt_sum_of_nonempty ⟨Fintype.equivFin α, mem_univ _⟩ fun order _ => none order
      _ = (harmonic (Fintype.card α) - 1) * Fintype.card (Arrangement α) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  exact less.ne mean

/-! ## Four pictures -/

/-- Seen or predicted: three changes.  Hidden: a little more than one. -/
theorem four_pictures : Fintype.card (Fin 4) - 1 = 3 ∧ harmonic (Fintype.card (Fin 4)) - 1 = 13 / 12 := by
  refine ⟨by simp, ?_⟩
  simp only [Fintype.card_fin, harmonic, sum_range_succ, sum_range_zero]
  norm_num

end Mettapedia.Logic.WorldModel.DefiniteViews.ExclusionGame
