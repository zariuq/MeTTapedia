module

public import Mettapedia.Machines.ConstraintPropagation.RestingPoints
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Set.NAry
public import Mathlib.Tactic

/-!
# The corners of a box

For `z = f x y` with `x` and `y` from two intervals, the least interval that contains every `z` can
be read off the four corners of the box, as soon as `f` only rises or only falls along each side
(`OneWay`, `corners`). In which direction may depend on the other argument, as for a product. A
function that is not of this kind on the whole box is one on finitely many parts of it.

An interval may be unbounded. Its ends are integers, `⊥` or `⊤` (`Bound`), and `f` has to be
continued to these (`g`). The corners then give the exact answer (`hull_image2`) if two things hold.
The continued function is one-way along each side. And its value at an infinite end is where the
values on the way there go (`Near`). So one table of values at infinite ends is all that has to be
added to a function of integers. A number among the ends of the result is reached, and an infinite
end means that the values go on for ever (`isGLB_and_isLUB_image2`).

**Gaps in the sets of `x` and `y` change nothing** (`hull_image2_ends`): the interval between the corners is the
least one around the values for the sets themselves. So nothing is lost for `z` by looking at ends only,
as long as `z` is known by an interval.

For any law, the least interval that can be left for an unknown goes from the least to the greatest value
that it has in an open solution (`bounds_consistency`).

As a rule for the domain of `z` this has both halves whatever `f` is (`resultOnly_rests`): it loses
no solution, and at solved cases it passes the right value only. Narrowing `x` and `y` as well cannot
change this as long as it loses no solution (`operation_rests`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.IntervalHulls

open RestingPoints Set

section Corners

variable {α β γ : Type*} [Preorder α] [Preorder β] [LinearOrder γ]

/-- It only rises, or it only falls, from `a` to `b`. -/
def OneWay (g : α → γ) (a b : α) : Prop := MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b)

theorem OneWay.mem {g : α → γ} {a b x : α} (one : OneWay g a b) (here : x ∈ Icc a b) :
    g a ⊓ g b ≤ g x ∧ g x ≤ g a ⊔ g b := by
  have first := left_mem_Icc.mpr (here.1.trans here.2)
  have last := right_mem_Icc.mpr (here.1.trans here.2)
  rcases one with rises | falls
  · exact ⟨inf_le_left.trans (rises first here here.1), (rises here last here.2).trans le_sup_right⟩
  · exact ⟨inf_le_right.trans (falls here last here.2), (falls first here here.1).trans le_sup_left⟩

/-- The least value at the four corners. -/
def lowest (g : α → β → γ) (a b : α) (c d : β) : γ := (g a c ⊓ g a d) ⊓ (g b c ⊓ g b d)

/-- The greatest value at the four corners. -/
def highest (g : α → β → γ) (a b : α) (c d : β) : γ := (g a c ⊔ g a d) ⊔ (g b c ⊔ g b d)

/-- No value in the box lies outside what the corners give. -/
theorem corners {g : α → β → γ} {a b x : α} {c d y : β} (left : OneWay (g a) c d)
    (right : OneWay (g b) c d) (across : OneWay (g · y) a b) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc c d) : lowest g a b c d ≤ g x y ∧ g x y ≤ highest g a b c d :=
  ⟨(inf_le_inf (left.mem hy).1 (right.mem hy).1).trans (across.mem hx).1,
    (across.mem hx).2.trans (sup_le_sup (left.mem hy).2 (right.mem hy).2)⟩

end Corners

section Bounds

/-- An end of an interval: an integer, or `⊥` or `⊤` if there is none. -/
abbrev Bound := WithBot (WithTop ℤ)

@[match_pattern] def num (x : ℤ) : Bound := WithBot.some (WithTop.some x)

@[elab_as_elim] def Bound.cases {P : Bound → Sort*} (low : P ⊥) (number : ∀ n, P (num n))
    (high : P ⊤) : ∀ x, P x
  | ⊥ => low
  | num n => number n
  | ⊤ => high

variable {m n : ℤ} {a b c d z : Bound}

@[simp] theorem num_le_num : num m ≤ num n ↔ m ≤ n := by simp [num]
@[simp] theorem num_lt_num : num m < num n ↔ m < n := by simp [num]
@[simp] theorem num_inj : num m = num n ↔ m = n := by simp [num]
@[simp] theorem num_ne_bot : num m ≠ ⊥ := by simp [num]
@[simp] theorem num_ne_top : num m ≠ ⊤ := by
  intro same
  exact WithTop.coe_ne_top (WithBot.coe_injective same)
@[simp] theorem bot_lt_num : ⊥ < num m := WithBot.bot_lt_coe _
@[simp] theorem num_lt_top : num m < ⊤ := lt_top_iff_ne_top.mpr num_ne_top

/-- The integers from `l` to `h`. -/
def between (l h : Bound) : Set ℤ := {x | num x ∈ Icc l h}

/-- The least interval around a set. -/
def hull (A : Set ℤ) : Set ℤ := {v | ∃ s ∈ A, ∃ t ∈ A, s ≤ v ∧ v ≤ t}

theorem subset_hull (A : Set ℤ) : A ⊆ hull A := fun v here => ⟨v, here, v, here, le_rfl, le_rfl⟩

theorem hull_mono {A B : Set ℤ} (less : A ⊆ B) : hull A ⊆ hull B :=
  fun _ ⟨s, hs, t, ht, h⟩ => ⟨s, less hs, t, less ht, h⟩

theorem hull_singleton (v : ℤ) : hull {v} = {v} := by
  refine Subset.antisymm ?_ (subset_hull _)
  rintro x ⟨_, rfl, _, rfl, low, high⟩
  exact le_antisymm high low

theorem hull_hull (A : Set ℤ) : hull (hull A) = hull A := by
  refine Subset.antisymm ?_ (subset_hull _)
  rintro v ⟨s, ⟨s', hs, _, _, low, _⟩, t, ⟨_, _, t', ht, _, high⟩, le, ge⟩
  exact ⟨s', hs, t', ht, low.trans le, ge.trans high⟩

/-- The hull of a set is an interval, from its infimum to its supremum. -/
theorem hull_eq (A : Set ℤ) : hull A = between (⨅ x ∈ A, num x) (⨆ x ∈ A, num x) := by
  refine Set.ext fun v => ⟨?_, fun ⟨low, high⟩ => ?_⟩
  · rintro ⟨s, hs, t, ht, low, high⟩
    exact ⟨(iInf₂_le s hs).trans (num_le_num.mpr low), (num_le_num.mpr high).trans
      (le_iSup₂ (f := fun x (_ : x ∈ A) => num x) t ht)⟩
  · have small : ∃ s ∈ A, s ≤ v := by
      by_contra! all
      have : num (v + 1) ≤ num v := (le_iInf₂ fun x hx => num_le_num.mpr (all x hx)).trans low
      exact (lt_add_one v).not_ge (num_le_num.mp this)
    have large : ∃ t ∈ A, v ≤ t := by
      by_contra! all
      have : num v ≤ num (v - 1) := high.trans
        (iSup₂_le fun x hx => num_le_num.mpr (Int.le_sub_one_of_lt (all x hx)))
      exact (sub_one_lt v).not_ge (num_le_num.mp this)
    obtain ⟨s, hs, low⟩ := small
    obtain ⟨t, ht, high⟩ := large
    exact ⟨s, hs, t, ht, low, high⟩

/-- `p` is a number of `I`, or an infinite end towards which `I` goes on for ever. -/
def Toward (I : Set ℤ) (p : Bound) : Prop :=
  (∃ n ∈ I, p = num n) ∨ (p = ⊤ ∧ ∃ n, Ici n ⊆ I) ∨ (p = ⊥ ∧ ∃ n, Iic n ⊆ I)

theorem toward_low (full : (between a b).Nonempty) : Toward (between a b) a := by
  obtain ⟨x, low, high⟩ := full
  induction a using Bound.cases with
  | low => exact .inr (.inr ⟨rfl, x, fun y le => ⟨bot_le, (num_le_num.mpr le).trans high⟩⟩)
  | number n => exact .inl ⟨n, ⟨le_rfl, low.trans high⟩, rfl⟩
  | high => exact (num_lt_top.not_ge low).elim

theorem toward_high (full : (between a b).Nonempty) : Toward (between a b) b := by
  obtain ⟨x, low, high⟩ := full
  induction b using Bound.cases with
  | low => exact (bot_lt_num.not_ge high).elim
  | number n => exact .inl ⟨n, ⟨low.trans high, le_rfl⟩, rfl⟩
  | high => exact .inr (.inl ⟨rfl, x, fun y le => ⟨low.trans (num_le_num.mpr le), le_top⟩⟩)

/-- The value at `p` lies in the least interval around the values on `I`. -/
def Near (g : Bound → Bound) (I : Set ℤ) (p : Bound) : Prop :=
  ⨅ x ∈ I, g (num x) ≤ g p ∧ g p ≤ ⨆ x ∈ I, g (num x)

variable {g : Bound → Bound} {I : Set ℤ} {p : Bound}

theorem near_of_eq {x : ℤ} (here : x ∈ I) (same : g p = g (num x)) : Near g I p := by
  constructor <;> rw [same]
  exacts [iInf₂_le x here, le_iSup₂ (f := fun x (_ : x ∈ I) => g (num x)) x here]

theorem near_of_top (value : g p = ⊤) (far : ∀ N : ℤ, ∃ x ∈ I, num N ≤ g (num x)) : Near g I p := by
  refine ⟨value ▸ le_top, ?_⟩
  suffices ⨆ x ∈ I, g (num x) = ⊤ from this ▸ le_top
  have above (N : ℤ) : num N ≤ ⨆ x ∈ I, g (num x) := by
    obtain ⟨x, hx, le⟩ := far N
    exact le.trans (le_iSup₂ (f := fun x (_ : x ∈ I) => g (num x)) x hx)
  generalize (⨆ x ∈ I, g (num x)) = s at above
  induction s using Bound.cases with
  | low => exact (bot_lt_num.not_ge (above 0)).elim
  | number n => exact ((lt_add_one n).not_ge (num_le_num.mp (above (n + 1)))).elim
  | high => rfl

theorem near_of_bot (value : g p = ⊥) (far : ∀ N : ℤ, ∃ x ∈ I, g (num x) ≤ num N) : Near g I p := by
  refine ⟨?_, value ▸ bot_le⟩
  suffices ⨅ x ∈ I, g (num x) = ⊥ from this ▸ bot_le
  have below (N : ℤ) : ⨅ x ∈ I, g (num x) ≤ num N := by
    obtain ⟨x, hx, le⟩ := far N
    exact (iInf₂_le x hx).trans le
  generalize (⨅ x ∈ I, g (num x)) = s at below
  induction s using Bound.cases with
  | low => rfl
  | number n => exact ((sub_one_lt n).not_ge (num_le_num.mp (below (n - 1)))).elim
  | high => exact (num_lt_top.not_ge (below 0)).elim

end Bounds

section Images

variable {f : ℤ → ℤ → ℤ} {g : Bound → Bound → Bound} {a b c d : Bound}

/-- What has to be known about the table `g` that continues `f` to infinite ends. -/
structure Continues (f : ℤ → ℤ → ℤ) (g : Bound → Bound → Bound) (a b c d : Bound) : Prop where
  num_num : ∀ x ∈ between a b, ∀ y ∈ between c d, g (num x) (num y) = num (f x y)
  across : ∀ y ∈ between c d, OneWay (g · (num y)) a b
  along : ∀ p ∈ Icc a b, OneWay (g p) c d
  near_across : ∀ y ∈ between c d, ∀ p, Toward (between a b) p → Near (g · (num y)) (between a b) p
  near_along : ∀ p ∈ Icc a b, ∀ q, Toward (between c d) q → Near (g p) (between c d) q

/-- The corners are the greatest lower and the least upper bound of all values. -/
theorem isGLB_and_isLUB_image2 (table : Continues f g a b c d) (hI : (between a b).Nonempty)
    (hJ : (between c d).Nonempty) :
    lowest g a b c d = ⨅ z ∈ image2 f (between a b) (between c d), num z ∧
      highest g a b c d = ⨆ z ∈ image2 f (between a b) (between c d), num z := by
  have whole : a ≤ b := hI.elim fun x h => h.1.trans h.2
  have ends (p : Bound) (hp : p = a ∨ p = b) : p ∈ Icc a b ∧ Toward (between a b) p := by
    rcases hp with rfl | rfl
    · exact ⟨left_mem_Icc.mpr whole, toward_low hI⟩
    · exact ⟨right_mem_Icc.mpr whole, toward_high hI⟩
  have ends' (q : Bound) (hq : q = c ∨ q = d) : Toward (between c d) q := by
    rcases hq with rfl | rfl
    exacts [toward_low hJ, toward_high hJ]
  have inside {x y : ℤ} (hx : x ∈ between a b) (hy : y ∈ between c d) :
      lowest g a b c d ≤ num (f x y) ∧ num (f x y) ≤ highest g a b c d :=
    table.num_num x hx y hy ▸ corners (table.along a (ends a (.inl rfl)).1)
      (table.along b (ends b (.inr rfl)).1) (table.across y hy) hx hy
  have low (p q : Bound) (hp : p = a ∨ p = b) (hq : q = c ∨ q = d) :
      ⨅ z ∈ image2 f (between a b) (between c d), num z ≤ g p q := by
    refine le_trans (le_iInf₂ fun y hy => ?_) (table.near_along p (ends p hp).1 q (ends' q hq)).1
    refine le_trans (le_iInf₂ fun x hx => ?_) (table.near_across y hy p (ends p hp).2).1
    exact (iInf₂_le _ (mem_image2_of_mem hx hy)).trans_eq (table.num_num x hx y hy).symm
  have high (p q : Bound) (hp : p = a ∨ p = b) (hq : q = c ∨ q = d) :
      g p q ≤ ⨆ z ∈ image2 f (between a b) (between c d), num z := by
    refine (table.near_along p (ends p hp).1 q (ends' q hq)).2.trans (iSup₂_le fun y hy => ?_)
    refine (table.near_across y hy p (ends p hp).2).2.trans (iSup₂_le fun x hx => ?_)
    exact (table.num_num x hx y hy).le.trans (le_iSup₂
      (f := fun z (_ : z ∈ image2 f (between a b) (between c d)) => num z) _
      (mem_image2_of_mem hx hy))
  constructor
  · refine le_antisymm (le_iInf₂ ?_) (le_inf (le_inf (low a c (.inl rfl) (.inl rfl))
      (low a d (.inl rfl) (.inr rfl))) (le_inf (low b c (.inr rfl) (.inl rfl))
      (low b d (.inr rfl) (.inr rfl))))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (inside hx hy).1
  · refine le_antisymm (sup_le (sup_le (high a c (.inl rfl) (.inl rfl))
      (high a d (.inl rfl) (.inr rfl))) (sup_le (high b c (.inr rfl) (.inl rfl))
      (high b d (.inr rfl) (.inr rfl)))) (iSup₂_le ?_)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (inside hx hy).2

/-- The least interval that contains all results is the one between the corners. -/
theorem hull_image2 (table : Continues f g a b c d) (hI : (between a b).Nonempty)
    (hJ : (between c d).Nonempty) :
    hull (image2 f (between a b) (between c d)) =
      between (lowest g a b c d) (highest g a b c d) := by
  obtain ⟨low, high⟩ := isGLB_and_isLUB_image2 table hI hJ
  rw [hull_eq, low, high]

/-- If `f` is one-way along each side, every value of the box lies between two values for the sets themselves,
whatever gaps they have. -/
theorem hull_image2_gaps {A B : Set ℤ}
    (across : ∀ y ∈ hull B, MonotoneOn (f · y) (hull A) ∨ AntitoneOn (f · y) (hull A))
    (along : ∀ x ∈ A, MonotoneOn (f x) (hull B) ∨ AntitoneOn (f x) (hull B)) :
    hull (image2 f A B) = hull (image2 f (hull A) (hull B)) := by
  refine Subset.antisymm (hull_mono (image2_subset (subset_hull A) (subset_hull B))) ?_
  suffices inside : image2 f (hull A) (hull B) ⊆ hull (image2 f A B) from
    (hull_mono inside).trans (hull_hull _).subset
  have between_two {g : ℤ → ℤ} {C : Set ℤ} (one : MonotoneOn g (hull C) ∨ AntitoneOn g (hull C)) {x : ℤ}
      (hx : x ∈ hull C) : ∃ s ∈ C, ∃ t ∈ C, g s ≤ g x ∧ g x ≤ g t := by
    obtain ⟨s, hs, t, ht, low, high⟩ := id hx
    rcases one with rises | falls
    · exact ⟨s, hs, t, ht, rises (subset_hull C hs) hx low, rises hx (subset_hull C ht) high⟩
    · exact ⟨t, ht, s, hs, falls hx (subset_hull C ht) high, falls (subset_hull C hs) hx low⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨s, hs, t, ht, low, high⟩ := between_two (across y hy) hx
  obtain ⟨p, hp, _, _, low', _⟩ := between_two (along s hs) hy
  obtain ⟨_, _, q, hq, _, high'⟩ := between_two (along t ht) hy
  exact ⟨f s p, mem_image2_of_mem hs hp, f t q, mem_image2_of_mem ht hq, low'.trans low,
    high.trans high'⟩

/-- **The corners for sets with gaps.** `a` and `b` are the ends of `A`, and `c` and `d` those of `B`. The interval
between the corners is the least one around all values `f x y` with `x` in `A` and `y` in `B`. -/
theorem hull_image2_ends (table : Continues f g a b c d) {A B : Set ℤ} (first : hull A = between a b)
    (second : hull B = between c d) (hA : A.Nonempty) (hB : B.Nonempty) :
    hull (image2 f A B) = between (lowest g a b c d) (highest g a b c d) := by
  have box : hull (image2 f A B) = hull (image2 f (hull A) (hull B)) := by
    refine hull_image2_gaps (fun y hy => ?_) fun x hx => ?_
    · rw [second] at hy
      rw [first]
      exact (table.across y hy).imp
        (fun rises x hx x' hx' le => num_le_num.mp (by
          simpa only [table.num_num x hx y hy, table.num_num x' hx' y hy] using
            rises hx hx' (num_le_num.mpr le)))
        fun falls x hx x' hx' le => num_le_num.mp (by
          simpa only [table.num_num x hx y hy, table.num_num x' hx' y hy] using
            falls hx hx' (num_le_num.mpr le))
    · have hx : x ∈ between a b := first ▸ subset_hull A hx
      rw [second]
      exact (table.along (num x) hx).imp
        (fun rises y hy y' hy' le => num_le_num.mp (by
          simpa only [table.num_num x hx y hy, table.num_num x hx y' hy'] using
            rises hy hy' (num_le_num.mpr le)))
        fun falls y hy y' hy' le => num_le_num.mp (by
          simpa only [table.num_num x hx y hy, table.num_num x hx y' hy'] using
            falls hy hy' (num_le_num.mpr le))
  rw [box, first, second]
  exact hull_image2 table (first ▸ hA.mono (subset_hull A)) (second ▸ hB.mono (subset_hull B))

end Images

/-- **Bounds consistency.** The least interval around what the strongest propagator leaves for an unknown goes from
the least to the greatest value that it has in an open solution. -/
theorem bounds_consistency {Q : Type*} (law : Set (Q → ℤ)) (D : Domains fun _ : Q => ℤ) (q : Q) :
    hull (((common single law).apply D).ofDual q) =
      between (⨅ w ∈ Open single D ∩ law, num (w q)) (⨆ w ∈ Open single D ∩ law, num (w q)) := by
  have same : ((common single law).apply D).ofDual q = (· q) '' (Open single D ∩ law) := by
    refine Set.ext fun v => (domain_consistency law D q v).trans ⟨?_, ?_⟩
    · rintro ⟨w, solution, fits, value⟩
      exact ⟨w, ⟨mem_open.mpr fits, solution⟩, value⟩
    · rintro ⟨w, ⟨possible, solution⟩, value⟩
      exact ⟨w, solution, mem_open.mp possible, value⟩
  rw [same, hull_eq, iInf_image, iSup_image]

section Rules

variable {Q : Type*} {V : Q → Type*}

/-- A propagator given by a rule: which values can remain, by what is known about all unknowns. -/
def narrowing (rule : Domains V → ∀ q, Set (V q))
    (mono : ∀ ⦃D E⦄, D ≤ E → ∀ q, rule E q ⊆ rule D q) : Propagator (Domains V) where
  apply D := OrderDual.toDual fun q => D.ofDual q ∩ rule D q
  monotone_apply _ _ more q := inter_subset_inter (more q) (mono more q)
  le_apply _ _ := inter_subset_left

/-- To test a rule for a law, only solved cases are needed. The law is where the rule lets every
value pass. -/
theorem narrowing_rests {rule : Domains V → ∀ q, Set (V q)}
    (mono : ∀ ⦃D E⦄, D ≤ E → ∀ q, rule E q ⊆ rule D q) :
    rests single (narrowing rule mono).apply = {w | ∀ q, w q ∈ rule (single w) q} := by
  refine Set.ext fun w => ⟨fun quiet q => ?_,
    fun pass => le_antisymm ?_ ((narrowing rule mono).le_apply _)⟩
  · have here : w q ∈ ((narrowing rule mono).apply (single w)).ofDual q := by
      rw [show (narrowing rule mono).apply (single w) = single w from quiet]
      exact mem_singleton _
    exact here.2
  · rintro q _ rfl
    exact ⟨rfl, pass q⟩

/-- `z = f x y` for unknowns `0`, `1`, `2`, where the operation is defined on `dom` only. -/
def graph (dom : Set (ℤ × ℤ)) (f : ℤ → ℤ → ℤ) : Set (Fin 3 → ℤ) :=
  {w | (w 0, w 1) ∈ dom ∧ w 2 = f (w 0) (w 1)}

/-- The least interval of results that are possible for the ends of `x` and `y`. -/
def results (dom : Set (ℤ × ℤ)) (f : ℤ → ℤ → ℤ) (D : Domains fun _ : Fin 3 => ℤ) : Set ℤ :=
  hull ((fun p => f p.1 p.2) '' (dom ∩ hull (D.ofDual 0) ×ˢ hull (D.ofDual 1)))

theorem results_mono (dom : Set (ℤ × ℤ)) (f : ℤ → ℤ → ℤ) ⦃D E : Domains fun _ : Fin 3 => ℤ⦄
    (more : D ≤ E) : results dom f E ⊆ results dom f D :=
  hull_mono (image_mono (inter_subset_inter_right _
    (prod_mono (hull_mono (more 0)) (hull_mono (more 1)))))

/-- At a solved case the interval of results decides the law. -/
theorem mem_results_single {dom : Set (ℤ × ℤ)} {f : ℤ → ℤ → ℤ} {w : Fin 3 → ℤ} :
    w 2 ∈ results dom f (single w) ↔ w ∈ graph dom f := by
  have point : results dom f (single w) =
      hull ((fun p => f p.1 p.2) '' (dom ∩ {(w 0, w 1)})) := by
    rw [results, show (single w).ofDual 0 = {w 0} from rfl,
      show (single w).ofDual 1 = {w 1} from rfl, hull_singleton, hull_singleton, singleton_prod_singleton]
  rw [point]
  by_cases defined : (w 0, w 1) ∈ dom
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr defined), image_singleton, hull_singleton]
    exact ⟨fun same => ⟨defined, same⟩, fun h => h.2⟩
  · rw [inter_singleton_eq_empty.mpr defined, image_empty]
    exact ⟨fun ⟨_, no, _⟩ => no.elim, fun h => (defined h.1).elim⟩

/-- The propagator of an operation. At solved cases its result lies in the interval of results; elsewhere it may
say less. For the arguments there may be any further rule. If none of them loses a solution, the whole
has the right law. -/
theorem operation_rests {dom : Set (ℤ × ℤ)} {f : ℤ → ℤ → ℤ}
    {rule : (Domains fun _ : Fin 3 => ℤ) → Fin 3 → Set ℤ}
    (mono : ∀ ⦃D E⦄, D ≤ E → ∀ q, rule E q ⊆ rule D q)
    (result : ∀ w, rule (single w) 2 ⊆ results dom f (single w))
    (keeps : ∀ w ∈ graph dom f, ∀ q, w q ∈ rule (single w) q) :
    rests single (narrowing rule mono).apply = graph dom f := by
  rw [narrowing_rests mono]
  exact Subset.antisymm (fun w pass => mem_results_single.mp (result _ (pass 2))) keeps

/-- Without any rule for the arguments the law is right already. -/
def resultOnly (dom : Set (ℤ × ℤ)) (f : ℤ → ℤ → ℤ) : Propagator (Domains fun _ : Fin 3 => ℤ) :=
  narrowing (fun D q => if q = 2 then results dom f D else univ) fun D E more q => by
    by_cases h : q = 2
    · simpa only [h, ite_true] using results_mono dom f more
    · simp only [h, ite_false, Subset.rfl]

theorem resultOnly_rests (dom : Set (ℤ × ℤ)) (f : ℤ → ℤ → ℤ) :
    rests single (resultOnly dom f).apply = graph dom f := by
  refine operation_rests _ (fun w => by simp) fun w solution q => ?_
  by_cases h : q = 2
  · subst h
    simpa using mem_results_single.mpr solution
  · simp [h]

end Rules

end Mettapedia.Machines.ConstraintPropagation.IntervalHulls
