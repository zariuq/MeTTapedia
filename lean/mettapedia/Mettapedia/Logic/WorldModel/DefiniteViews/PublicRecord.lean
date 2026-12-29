module

public import Mettapedia.Logic.WorldModel.DefiniteViews.RandomOrder
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# The least public record

For finite sets of possible accounts, consider the cost
  ∑ (over public marks) H(number of accounts bearing the mark) − 1.
For a nonempty set this is the revision price in the adaptive observation game.

We prove the optimal partition for this cost. The game value itself is a
separate result. Each account determines a unique answer to each question.
No assumption is made that the answer identifies the account.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews.PublicRecord

open Finset
variable {X Mark Q A : Type*}

def H (n : ℕ) : ℚ := ∑ i ∈ range n, ((i : ℚ) + 1)⁻¹

/-- The rational expression used in the examples agrees with the harmonic
sum used to count changes of view under a hidden order. -/
theorem H_eq (n : ℕ) : (H n : ℝ) = (harmonicSum n).toReal := by
  induction n with
  | zero => simp [H, harmonicSum]
  | succ n ih =>
    have step : H (n + 1) = H n + ((n : ℚ) + 1)⁻¹ := sum_range_succ _ _
    rw [step, harmonicSum_succ, ENNReal.toReal_add (harmonicSum_ne_top n)
      (ENNReal.inv_ne_top.mpr (by positivity))]
    simp [ih, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top]

variable [Fintype Mark] [DecidableEq Mark]

def cost (v : X → Mark) (s : Finset X) : ℚ :=
  (∑ m, H (s.filter fun x => v x = m).card) - 1

/-- Adding an account to a class of size n costs 1/(n+1). -/
theorem insert_cost [DecidableEq X] (v : X → Mark) {s : Finset X} {x : X} (hx : x ∉ s) :
    cost v (insert x s) = cost v s + (((s.filter fun y => v y = v x).card : ℚ) + 1)⁻¹ := by
  let d := (((s.filter fun y => v y = v x).card : ℚ) + 1)⁻¹
  have term (m : Mark) :
      H ((insert x s).filter fun z => v z = m).card =
        H (s.filter fun z => v z = m).card + if m = v x then d else 0 := by
    rw [filter_insert]
    by_cases h : v x = m
    · subst m
      have h' : x ∉ s.filter (fun z => v z = v x) := fun h => hx (mem_filter.mp h).1
      simp only [ite_true, card_insert_of_notMem h', H, sum_range_succ, d]
    · simp [h, Ne.symm h]
  unfold cost
  simp_rw [term]
  rw [sum_add_distrib, add_sub_right_comm]
  simp [d]

omit [Fintype Mark] [DecidableEq Mark] in
/-- If there is a single visible class, the cost is the familiar hidden-order price. -/
theorem hidden (s : Finset X) :
    (cost (fun _ => ()) s : ℝ) = (harmonicSum s.card).toReal - 1 := by
  simp [cost, H_eq]

section Questions

variable [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
variable (answer : X → Q → A) (showToAll : X → Mark)
variable (read : Mark → Q → A) (sufficient : ∀ x q, read (showToAll x) q = answer x q)
include sufficient

omit [Fintype Mark] [DecidableEq Q] [Fintype A] in
private theorem contained (s : Finset X) (x : X) :
    s.filter (fun z => showToAll z = showToAll x) ⊆ s.filter (fun z => answer z = answer x) := by
  intro z hz
  obtain ⟨inside, same⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨inside, funext fun q => by rw [← sufficient z q, same, sufficient]⟩

/-- Publishing the answers themselves attains this lower bound. -/
theorem minimum (s : Finset X) : cost answer s ≤ cost showToAll s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cost, H]
  | @insert x s hx ih =>
    rw [insert_cost _ hx, insert_cost _ hx]
    refine add_le_add ih ?_
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (card_le_card (contained answer showToAll read sufficient s x))) _)

/-- Splitting even one class of live accounts on an extra distinction
strictly increases cost. -/
theorem strict {s : Finset X} {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (same : ∀ q, answer y q = answer x q) (extra : showToAll y ≠ showToAll x) :
    cost answer s < cost showToAll s := by
  classical
  have different : y ≠ x := fun h => extra (congrArg showToAll h)
  have fewer : (s.erase x).filter (fun z => showToAll z = showToAll x) ⊂
      (s.erase x).filter (fun z => answer z = answer x) := by
    refine ⟨contained answer showToAll read sufficient _ _, fun sub => extra ?_⟩
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_erase.mpr ⟨different, hy⟩, funext same⟩))).2
  rw [← insert_erase hx, insert_cost _ (notMem_erase _ _), insert_cost _ (notMem_erase _ _)]
  refine add_lt_add_of_le_of_lt (minimum answer showToAll read sufficient _) ?_
  rw [← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left (Nat.cast_lt.mpr (card_lt_card fewer)) _)

/-- Equality holds exactly when no pair that agrees on all answers is split.
Thus the cheapest sufficient partition is unique up to relabelling. -/
theorem minimum_iff (s : Finset X) :
    cost showToAll s = cost answer s ↔
      ∀ x ∈ s, ∀ y ∈ s, (∀ q, answer x q = answer y q) → showToAll x = showToAll y := by
  classical
  constructor
  · intro price x hx y hy same
    by_contra split
    exact (strict answer showToAll read sufficient hy hx same split).ne price.symm
  · intro noExtra
    induction s using Finset.induction_on with
    | empty => simp [cost, H]
    | @insert x s hx ih =>
      have equal : s.filter (fun z => showToAll z = showToAll x) = s.filter (fun z => answer z = answer x) := by
        refine Subset.antisymm (contained answer showToAll read sufficient _ _) ?_
        intro z hz
        obtain ⟨inside, same⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨inside, noExtra z (mem_insert_of_mem inside) x
          (mem_insert_self _ _) (congrFun same)⟩
      have smaller := ih fun p hp q hq => noExtra p (mem_insert_of_mem hp) q (mem_insert_of_mem hq)
      rw [insert_cost _ hx, insert_cost _ hx, smaller, equal]

end Questions

section Bridge

/-- The first coordinate records who testified. The second says whether
the report was written. Removing the sole witness removes all support. -/
abbrev Account := Bool × Bool

def supported (story : Account) (withdraw : Bool) : Bool := story.1 != withdraw

theorem sentence_only : cost (fun _ : Account => ()) univ = 13 / 12 := by decide +kernel
theorem source_visible : cost (fun x : Account => x.1) univ = 2 := by decide +kernel
theorem full_account : cost (fun x : Account => x) univ = 3 := by decide +kernel

/-- The answers to withdrawals distinguish exactly the two sources. -/
theorem withdrawal_answers (x y : Account) :
    (∀ q, supported x q = supported y q) ↔ x.1 = y.1 := by
  constructor
  · intro h
    simpa [supported] using h false
  · intro same q
    simp [supported, same]

/-- Even an interface that only answers withdrawals reveals this much. -/
theorem answer_price : cost supported univ = 2 := by
  let read (w q : Bool) := w != q
  have suff : ∀ (x : Account) q, read x.1 q = supported x q := fun _ _ => rfl
  have price := (minimum_iff supported (fun x => x.1) read suff univ).mpr
    (fun x _ y _ same => (withdrawal_answers x y).mp same)
  exact price.symm.trans source_visible

end Bridge

end Mettapedia.Logic.WorldModel.DefiniteViews.PublicRecord
