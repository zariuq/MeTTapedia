module

public import Mettapedia.Machines.Order.RentOrBuy
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Keeping what was derived, or deriving it again

A process works in steps. For step `t` it needs a finite set `need t` of facts
that follow from what it has observed but are not written there. If it keeps
nothing of its own work it derives `need t` afresh at every step; if it keeps
its derivations it makes each of them once. A reasoner that is shown its
observations and actions, but not its earlier reasoning, is of the first kind.

**What keeping saves.** Without keeping, a fact is derived once for every step
that uses it (`redone_eq_sum_uses`), so keeping saves exactly the repeated uses
(`redone_eq_kept_add`). It saves nothing precisely when no fact serves two steps
(`kept_eq_redone_iff`, `kept_eq_redone_iff_disjoint`). A line of reasoning in
which every step builds on all earlier ones costs `(n + 1) / 2` times as much
without keeping (`line_of_reasoning`): quadratic instead of linear work.

**How long to keep.** A kept fact is read again at every step. Let deriving it
cost `w` and holding it for one step cost `r`. Keeping everything for ever, and
keeping nothing, can both be arbitrarily worse than the best choice
(`always_unbounded`, `never_unbounded`). Letting a fact go after `w / r` steps
without use costs at most twice the best choice made with knowledge of the
future (`patient_le_two_mul_best`, `patient_total`), and two cannot be improved
for this rule (`patient_two_sharp`). Where reading a fact again is two
hundred times cheaper than deriving it, the rule holds it for two hundred steps
without use. This is the rent-or-buy argument of Karlin,
Manasse, Rudolph and Sleator (*Competitive snoopy caching*, 1988), as it stands
in `Machines.Order.RentOrBuy`, with the rent paid by the step. If the source may
be edited, and a kept fact has to be repaired then, the best factors stay what
they are without edits: `Machines.Resources.RepairedDerivations`.

**What can be reached.** Let one step allow `b` derivations. Keeping for `t`
steps reaches exactly what a single thought of `t * b` derivations reaches
(`thoughts_iff`), also when observations arrive between the steps
(`nothing_lost_but_time`). So forgetting loses no conclusion in principle, only
the length of thought needed for it; but with `b` fixed the loss is absolute:
for every `b` there is a fact that a forgetful process never holds, at any step,
and a keeping one holds at its second step (`forgetful_never`,
`keeping_at_second`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Resources.KeptDerivations

open Finset

/-! ## What keeping saves -/

section Work

variable {Fact : Type*} [DecidableEq Fact]

/-- Derivations made in the first `n` steps when none is kept. -/
def redone (need : ℕ → Finset Fact) (n : ℕ) : ℕ := ∑ t ∈ range n, (need t).card

/-- The facts needed by one of the first `n` steps. -/
def everNeeded (need : ℕ → Finset Fact) (n : ℕ) : Finset Fact := (range n).biUnion need

/-- Derivations made in the first `n` steps when every one is kept. -/
def kept (need : ℕ → Finset Fact) (n : ℕ) : ℕ := (everNeeded need n).card

/-- How many of the first `n` steps need the fact `x`. -/
def uses (need : ℕ → Finset Fact) (n : ℕ) (x : Fact) : ℕ := #{t ∈ range n | x ∈ need t}

variable (need : ℕ → Finset Fact) (n : ℕ)

theorem mem_everNeeded {x : Fact} : x ∈ everNeeded need n ↔ ∃ t < n, x ∈ need t := by
  simp [everNeeded]

theorem uses_pos {x : Fact} : 0 < uses need n x ↔ x ∈ everNeeded need n := by
  rw [mem_everNeeded, uses, card_pos]
  constructor
  · rintro ⟨t, ht⟩
    simp only [mem_filter, mem_range] at ht
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by simpa using ht⟩

/-- Without keeping, a fact is derived once for every step that uses it. -/
theorem redone_eq_sum_uses : redone need n = ∑ x ∈ everNeeded need n, uses need n x := by
  have size : ∀ t ∈ range n, (need t).card = ∑ x ∈ everNeeded need n, if x ∈ need t then 1 else 0 := by
    intro t ht
    have inside : need t ⊆ everNeeded need n := subset_biUnion_of_mem need ht
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, inter_eq_right.mpr inside]
  rw [redone, sum_congr rfl size, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [uses, card_eq_sum_ones, sum_filter]

/-- Keeping saves the repeated uses, and nothing else. -/
theorem redone_eq_kept_add :
    redone need n = kept need n + ∑ x ∈ everNeeded need n, (uses need n x - 1) := by
  rw [redone_eq_sum_uses, kept, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have := (uses_pos need n).mpr hx
  omega

theorem kept_le_redone : kept need n ≤ redone need n := by
  rw [redone_eq_kept_add]; exact Nat.le_add_right _ _

/-- Keeping saves nothing precisely when every fact serves one step only. -/
theorem kept_eq_redone_iff :
    kept need n = redone need n ↔ ∀ x ∈ everNeeded need n, uses need n x = 1 := by
  rw [redone_eq_kept_add]
  constructor
  · intro equal x hx
    have none : ∑ x ∈ everNeeded need n, (uses need n x - 1) = 0 := by omega
    have := (sum_eq_zero_iff.mp none) x hx
    have := (uses_pos need n).mpr hx
    omega
  · intro once
    have none : ∑ x ∈ everNeeded need n, (uses need n x - 1) = 0 :=
      sum_eq_zero fun x hx => by simp [once x hx]
    omega

/-- The same in terms of the steps: no two of them need a common fact. -/
theorem kept_eq_redone_iff_disjoint :
    kept need n = redone need n ↔ ∀ s < n, ∀ t < n, s ≠ t → Disjoint (need s) (need t) := by
  rw [kept_eq_redone_iff]
  constructor
  · intro once s hs t ht different
    rw [disjoint_left]
    intro x inS inT
    have one := once x ((mem_everNeeded need n).mpr ⟨s, hs, inS⟩)
    obtain ⟨u, hu⟩ := card_eq_one.mp one
    have su : s ∈ ({u} : Finset ℕ) := hu ▸ by simp [hs, inS]
    have tu : t ∈ ({u} : Finset ℕ) := hu ▸ by simp [ht, inT]
    exact different ((mem_singleton.mp su).trans (mem_singleton.mp tu).symm)
  · intro apart x hx
    obtain ⟨s, hs, inS⟩ := (mem_everNeeded need n).mp hx
    refine card_eq_one.mpr ⟨s, ?_⟩
    ext t
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨ht, inT⟩
      by_contra different
      exact disjoint_left.mp (apart t ht s hs different) inT inS
    · rintro rfl
      exact ⟨hs, inS⟩

/-- When every step builds on all that went before, adding `c` facts each time,
forgetting multiplies the work by `(n + 1) / 2`. -/
theorem line_of_reasoning (c : ℕ) (builds : Monotone need)
    (grows : ∀ t, (need t).card = c * (t + 1)) : 2 * redone need n = (n + 1) * kept need n := by
  have total : 2 * redone need n = c * (n * (n + 1)) := by
    have : redone need n = ∑ t ∈ range n, c * (t + 1) := sum_congr rfl fun t _ => grows t
    rw [this, ← mul_sum]
    have gauss : ∀ m : ℕ, 2 * ∑ t ∈ range m, (t + 1) = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
    calc 2 * (c * ∑ t ∈ range n, (t + 1)) = c * (2 * ∑ t ∈ range n, (t + 1)) := by ring
      _ = c * (n * (n + 1)) := by rw [gauss n]
  have last : kept need n = c * n := by
    cases n with
    | zero => simp [kept, everNeeded]
    | succ m =>
      have : everNeeded need (m + 1) = need m := by
        apply Subset.antisymm
        · intro x hx
          obtain ⟨t, ht, inT⟩ := (mem_everNeeded need (m + 1)).mp hx
          exact builds (Nat.lt_succ_iff.mp ht) inT
        · exact subset_biUnion_of_mem need (self_mem_range_succ m)
      rw [kept, this, grows]
  rw [total, last]; ring

/-- A task where nothing is needed twice: keeping buys nothing. -/
example : kept (fun t => ({t} : Finset ℕ)) 5 = redone (fun t => ({t} : Finset ℕ)) 5 := by decide

/-- A line of reasoning of five steps: fifteen derivations instead of five. -/
example : kept (fun t => range (t + 1)) 5 = 5 ∧ redone (fun t => range (t + 1)) 5 = 15 := by decide

end Work

/-! ## How long to keep

`w` is the cost of deriving a fact again, `r` that of holding it for one step,
and `g` the number of steps until it is next used. -/

section Patience

open Order.RentOrBuy

/-- The cheaper of holding a fact until its next use and deriving it again. -/
abbrev best (w r g : ℕ) : ℕ := opt (r * g) w

/-- Hold a fact for at most `T` steps without use, then let it go. -/
abbrev patient (w r T g : ℕ) : ℕ := breakEven (r * g) (r * T) w

/-- Waiting `w / r` steps costs at most twice the best choice. -/
theorem patient_le_two_mul_best (w r g : ℕ) (costs : 0 < r) :
    patient w r (w / r) g ≤ 2 * best w r g := by
  refine le_trans ?_ (breakEven_le_two_opt (r * g) w)
  have low : r * (w / r) ≤ w := Nat.mul_div_le w r
  have same : r * g ≤ r * (w / r) ↔ r * g ≤ w := by
    rw [Nat.mul_le_mul_left_iff costs, Nat.le_div_iff_mul_le costs, Nat.mul_comm]
  simp only [patient, breakEven, same]
  split_ifs <;> omega

/-- The same over a whole history of uses, with the gaps between them. -/
theorem patient_total (w r : ℕ) (costs : 0 < r) (gaps : List ℕ) :
    (gaps.map (patient w r (w / r))).sum ≤ 2 * (gaps.map (best w r)).sum := by
  induction gaps with
  | nil => simp
  | cons g rest ih =>
    have := patient_le_two_mul_best w r g costs
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Two is attained: the next use comes just after the fact was let go. -/
theorem patient_two_sharp (r k : ℕ) (costs : 0 < r) :
    patient (r * k) r (r * k / r) (k + 1) = 2 * best (r * k) r (k + 1) := by
  have : r * k / r = k := Nat.mul_div_cancel_left k costs
  have more : r * k < r * (k + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self k) costs
  rw [patient, best, this, breakEven, opt, ite_eq_right (not_le.mpr more), min_eq_right more.le, two_mul]

/-- Holding every fact for ever exceeds the best choice by any factor. -/
theorem always_unbounded (w r m : ℕ) (costs : 0 < r) (worth : 0 < w) :
    ∃ g, 0 < best w r g ∧ m * best w r g ≤ r * g := by
  refine ⟨(m + 1) * w, ?_, ?_⟩
  · exact lt_min (Nat.mul_pos costs (Nat.mul_pos (Nat.succ_pos m) worth)) worth
  · calc m * best w r ((m + 1) * w) ≤ m * w := Nat.mul_le_mul_left m (min_le_right _ _)
      _ ≤ (m + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ m)
      _ ≤ r * ((m + 1) * w) := Nat.le_mul_of_pos_left _ costs

/-- Holding nothing exceeds the best choice by any factor too, when deriving is
dear enough. -/
theorem never_unbounded (r m : ℕ) (costs : 0 < r) :
    ∃ w, 0 < best w r 1 ∧ m * best w r 1 ≤ w := by
  refine ⟨(m + 1) * r, ?_, ?_⟩
  · exact lt_min (by simpa using costs) (Nat.mul_pos (Nat.succ_pos m) costs)
  · calc m * best ((m + 1) * r) r 1 ≤ m * r := Nat.mul_le_mul_left m ((min_le_left _ _).trans (by simp))
      _ ≤ (m + 1) * r := Nat.mul_le_mul_right r (Nat.le_succ m)

end Patience

/-! ## What can be reached

`Infer K x` says that `x` follows from the facts `K` in one derivation. -/

section Reach

variable {Fact : Type*} [DecidableEq Fact]

/-- `Think Infer K b L`: from `K`, exactly `b` derivations lead to `L`. -/
inductive Think (Infer : Finset Fact → Fact → Prop) : Finset Fact → ℕ → Finset Fact → Prop
  | rest (K : Finset Fact) : Think Infer K 0 K
  | derive {K L : Finset Fact} {b : ℕ} {x : Fact} :
      Think Infer K b L → Infer L x → Think Infer K (b + 1) (insert x L)

variable {Infer : Finset Fact → Fact → Prop}

/-- Thoughts one after the other, each from what the one before it left. -/
inductive Thoughts (Infer : Finset Fact → Fact → Prop) (b : ℕ) :
    Finset Fact → ℕ → Finset Fact → Prop
  | start (K : Finset Fact) : Thoughts Infer b K 0 K
  | next {K L M : Finset Fact} {t : ℕ} :
      Thoughts Infer b K t L → Think Infer L b M → Thoughts Infer b K (t + 1) M

theorem Think.trans {K L M : Finset Fact} {a b : ℕ} (first : Think Infer K a L)
    (second : Think Infer L b M) : Think Infer K (a + b) M := by
  induction second with
  | rest => exact first
  | derive _ follows ih => exact ih.derive follows

theorem Think.split {K M : Finset Fact} {a b : ℕ} (whole : Think Infer K (a + b) M) :
    ∃ L, Think Infer K a L ∧ Think Infer L b M := by
  induction b generalizing M with
  | zero => exact ⟨M, whole, .rest M⟩
  | succ b ih =>
    cases whole with
    | derive shorter follows =>
      obtain ⟨L, before, after⟩ := ih shorter
      exact ⟨L, before, after.derive follows⟩

/-- Keeping for `t` steps is being able to think `t` times as long at once. -/
theorem thoughts_iff {K M : Finset Fact} {b t : ℕ} :
    Thoughts Infer b K t M ↔ Think Infer K (t * b) M := by
  induction t generalizing M with
  | zero =>
    rw [zero_mul]
    constructor
    · rintro ⟨⟩; exact .rest _
    · rintro ⟨⟩; exact .start _
  | succ t ih =>
    rw [Nat.succ_mul]
    constructor
    · rintro (_ | ⟨before, last⟩)
      exact (ih.mp before).trans last
    · intro whole
      obtain ⟨L, before, last⟩ := whole.split
      exact .next (ih.mpr before) last

/-- More to start from never hurts when more premises never do. -/
theorem Think.mono (grows : ∀ (K L : Finset Fact) (x : Fact), K ⊆ L → Infer K x → Infer L x)
    {K L M : Finset Fact} {b : ℕ} (thought : Think Infer K b M) (more : K ⊆ L) :
    ∃ N, Think Infer L b N ∧ M ⊆ N := by
  induction thought with
  | rest => exact ⟨L, .rest L, more⟩
  | derive _ follows ih =>
    obtain ⟨N, reached, inside⟩ := ih
    exact ⟨insert _ N, reached.derive (grows _ _ _ inside follows), insert_subset_insert _ inside⟩

/-- A keeping process that also observes something before each step. -/
inductive Work (Infer : Finset Fact → Fact → Prop) (b : ℕ) (seen : ℕ → Finset Fact) :
    ℕ → Finset Fact → Prop
  | start : Work Infer b seen 0 ∅
  | next {K L : Finset Fact} {t : ℕ} :
      Work Infer b seen t K → Think Infer (K ∪ seen t) b L → Work Infer b seen (t + 1) L

/-- Whatever a keeping process holds after `t` steps, a forgetful one reaches
from the observations alone, with a thought `t` times as long. -/
theorem nothing_lost_but_time
    (grows : ∀ (K L : Finset Fact) (x : Fact), K ⊆ L → Infer K x → Infer L x)
    {b t : ℕ} {seen : ℕ → Finset Fact} {K : Finset Fact} (work : Work Infer b seen t K) :
    ∃ N, Think Infer ((range t).biUnion seen) (t * b) N ∧ K ⊆ N := by
  induction work with
  | start => exact ⟨∅, by simpa using Think.rest (Infer := Infer) ∅, Subset.refl _⟩
  | @next K L t _ thought ih =>
    obtain ⟨N, reached, inside⟩ := ih
    have wider : (range t).biUnion seen ⊆ (range (t + 1)).biUnion seen :=
      biUnion_subset_biUnion_of_subset_left _ (range_subset_range.mpr (Nat.le_succ t))
    obtain ⟨N', reached', inside'⟩ := reached.mono grows wider
    have new : seen t ⊆ (range (t + 1)).biUnion seen :=
      subset_biUnion_of_mem seen (self_mem_range_succ t)
    have held : ∀ {K b M}, Think Infer K b M → K ⊆ M := by
      intro K b M thought
      induction thought with
      | rest => exact Subset.refl _
      | derive _ _ ih => exact ih.trans (subset_insert _ _)
    have all : K ∪ seen t ⊆ N' :=
      union_subset (inside.trans inside') (new.trans (held reached'))
    obtain ⟨M, last, whole⟩ := thought.mono grows all
    exact ⟨M, by rw [Nat.succ_mul]; exact reached'.trans last, whole⟩

/-- A chain: `0` is free, and every other number follows from the one before. -/
def Chain (K : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ ∃ y ∈ K, x = y + 1

theorem chain_bound {b : ℕ} {M : Finset ℕ} (thought : Think Chain ∅ b M) : ∀ x ∈ M, x < b := by
  induction thought with
  | rest => simp
  | derive _ follows ih =>
    intro x hx
    rcases mem_insert.mp hx with rfl | old
    · rcases follows with rfl | ⟨y, hy, rfl⟩
      · exact Nat.succ_pos _
      · exact Nat.succ_lt_succ (ih y hy)
    · exact (ih x old).trans (Nat.lt_succ_self _)

theorem chain_reached (b : ℕ) : Think Chain ∅ b (range b) := by
  induction b with
  | zero => exact .rest _
  | succ b ih =>
    rw [range_add_one]
    refine ih.derive ?_
    cases b with
    | zero => exact .inl rfl
    | succ b => exact .inr ⟨b, by simp, rfl⟩

/-- A process that starts every step from its observations alone never holds the
fact `b`, however many steps it takes: each of them is one thought from there. -/
theorem forgetful_never (b : ℕ) {M : Finset ℕ} (anyStep : Think Chain ∅ b M) : b ∉ M :=
  fun held => lt_irrefl b (chain_bound anyStep b held)

/-- One that keeps its derivations holds it at its second step. -/
theorem keeping_at_second (b : ℕ) (thinks : 0 < b) : ∃ M, Thoughts Chain b ∅ 2 M ∧ b ∈ M :=
  ⟨range (2 * b), thoughts_iff.mpr (chain_reached (2 * b)), by simp; omega⟩

end Reach

end Mettapedia.Machines.Resources.KeptDerivations
