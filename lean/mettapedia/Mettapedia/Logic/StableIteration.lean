module

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Monotone.Basic

/-!
# Bounded ascent: an ascending iteration stops within its height bound

An iteration `p, f p, f (f p), …` that only climbs (`Ascends`), whose strict steps raise a natural measure bounded
by `B`, is fixed at stage `B` (`fixed_of_boundedAscent`) and constant from there on (`stable_of_boundedAscent`).
Once a stage is fixed, every later stage is that one (`stable_of_fixed`). A monotone iteration from a post-fixed start
ascends (`ascends_of_monotone`); so does an inflationary one from anywhere (`ascends_of_inflationary`), with no
monotonicity needed.

On finite sets the measure is the cardinality: an ascending iteration that stays inside `H` is fixed after `|H|`
steps (`finset_fixed`), and one that only adds elements of `H` above a fixed base is fixed after `|H|` steps
whatever the base (`finset_fixed_above`).

Controls: a strictly growing iteration of `ℕ` is never fixed, so the bound is needed; the iteration `x ↦ 1 - x` on
`{0, 1}` never stabilizes, so ascent is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.StableIteration

variable {α : Type*}

/-- If consecutive stages use the same endomap, a fixed stage is every later stage. -/
theorem stages_constant_of_fixed {f : α → α} (stage : ℕ → α)
    (next : ∀ k, stage (k + 1) = f (stage k))
    {n : ℕ} (fixed : stage (n + 1) = stage n) :
    ∀ m, n ≤ m → stage m = stage n := by
  intro m le
  induction m, le using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [next, ih, ← next, fixed]

/-- A fixed iterate is every later iterate. -/
theorem stable_of_fixed (f : α → α) {p : α} {n : ℕ} (fixed : f (f^[n] p) = f^[n] p) :
    ∀ m, n ≤ m → f^[m] p = f^[n] p :=
  stages_constant_of_fixed (fun k => f^[k] p)
    (fun k => Function.iterate_succ_apply' f k p)
    (by simpa only [Function.iterate_succ_apply'] using fixed)

/-- The iteration only climbs. -/
def Ascends [Preorder α] (f : α → α) (p : α) : Prop := ∀ k, f^[k] p ≤ f^[k + 1] p

theorem ascends_of_monotone [Preorder α] {f : α → α} (mono : Monotone f) {p : α} (start : p ≤ f p) :
    Ascends f p := by
  intro k
  induction k with
  | zero => exact start
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f (k + 1)]
      exact mono ih

theorem ascends_of_inflationary [Preorder α] {f : α → α} (inflationary : ∀ x, x ≤ f x) (p : α) : Ascends f p :=
  fun k => by rw [Function.iterate_succ_apply']; exact inflationary _

/-- **Bounded ascent**: an ascending iteration whose strict steps raise a measure bounded by `B` is fixed at `B`. -/
theorem fixed_of_boundedAscent [PartialOrder α] {f : α → α} {p : α} (ascends : Ascends f p) (μ : α → ℕ) (B : ℕ)
    (grows : ∀ k, f^[k] p < f^[k + 1] p → μ (f^[k] p) < μ (f^[k + 1] p))
    (bound : ∀ k, μ (f^[k] p) ≤ B) : f (f^[B] p) = f^[B] p := by
  have next (k : ℕ) : f^[k + 1] p = f (f^[k] p) := Function.iterate_succ_apply' f k p
  have climbs : ∀ k, f (f^[k] p) = f^[k] p ∨ k + 1 ≤ μ (f^[k + 1] p) := by
    intro k
    induction k with
    | zero =>
        by_cases fixed : f (f^[0] p) = f^[0] p
        · exact .inl fixed
        · have := grows 0 (lt_of_le_of_ne (ascends 0) fun same => fixed (by rw [← next, same]))
          exact .inr (by omega)
    | succ k ih =>
        by_cases fixed : f (f^[k + 1] p) = f^[k + 1] p
        · exact .inl fixed
        · rcases ih with before | count
          · exact absurd (by rw [next, before, before]) fixed
          · have := grows (k + 1) (lt_of_le_of_ne (ascends (k + 1)) fun same => fixed (by rw [← next, same]))
            exact .inr (by omega)
  rcases climbs B with fixed | count
  · exact fixed
  · exact absurd (bound (B + 1)) (by omega)

/-- **Bounded ascent, constant from the bound on.** -/
theorem stable_of_boundedAscent [PartialOrder α] {f : α → α} {p : α} (ascends : Ascends f p) (μ : α → ℕ) (B : ℕ)
    (grows : ∀ k, f^[k] p < f^[k + 1] p → μ (f^[k] p) < μ (f^[k + 1] p))
    (bound : ∀ k, μ (f^[k] p) ≤ B) : ∀ m, B ≤ m → f^[m] p = f^[B] p :=
  stable_of_fixed f (fixed_of_boundedAscent ascends μ B grows bound)

/-- Each unfinished step in a tail iteration consumes at least one unit of rank. -/
theorem tail_run_reachesWithin (run : ℕ → α → α) (tick : α → α)
    (complete : α → Bool) (rank : α → ℕ)
    (zero : ∀ s, run 0 s = s) (next : ∀ n s, run (n + 1) s = run n (tick s))
    (decreases : ∀ s, complete s = false → rank (tick s) < rank s)
    (start : α) : ∃ n, n ≤ rank start ∧ complete (run n start) = true := by
  suffices ∀ k (s : α), rank s = k → ∃ n, n ≤ k ∧ complete (run n s) = true from
    this (rank start) start rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k smaller =>
    intro s atRank
    by_cases finished : complete s = true
    · exact ⟨0, Nat.zero_le _, by simpa only [zero] using finished⟩
    · have down := decreases s (Bool.eq_false_iff.mpr finished)
      obtain ⟨n, within, settled⟩ := smaller _ (atRank ▸ down) (tick s) rfl
      exact ⟨n + 1, by omega, by simpa only [next] using settled⟩

/-- An exact unit debit gives the remaining work after any fuel allowance. -/
theorem tail_run_remaining (run : ℕ → α → α) (tick : α → α) (work : α → ℕ)
    (zero : ∀ s, run 0 s = s) (next : ∀ n s, run (n + 1) s = run n (tick s))
    (debit : ∀ s, work (tick s) = work s - 1) (fuel : ℕ) (start : α) :
    work (run fuel start) = work start - fuel := by
  induction fuel generalizing start with
  | zero => simp only [zero, Nat.sub_zero]
  | succ fuel ih =>
    rw [next, ih, debit]
    omega

/-- A list of strictly positive tasks has zero work exactly when empty. -/
theorem sum_work_eq_zero (work : α → ℕ) (positive : ∀ task, 0 < work task) (tasks : List α) :
    (tasks.map work).sum = 0 ↔ tasks = [] := by
  cases tasks with
  | nil => simp
  | cons task later =>
    have := positive task
    simp only [List.map_cons, List.sum_cons, List.cons_ne_nil, iff_false]
    omega

/-! ## Finite sets -/

section Finset

variable [DecidableEq α]

omit [DecidableEq α] in
/-- **An ascending iteration inside a finite set `H` is fixed after `|H|` steps.** -/
theorem finset_fixed {f : Finset α → Finset α} {p : Finset α} (ascends : Ascends f p) (H : Finset α)
    (inside : ∀ k, f^[k] p ⊆ H) : f (f^[H.card] p) = f^[H.card] p :=
  fixed_of_boundedAscent ascends Finset.card H.card (fun _ strict => Finset.card_lt_card strict)
    fun k => Finset.card_le_card (inside k)

/-- **An ascending iteration that adds only elements of `H` above a base is fixed after `|H|` steps**, however large
the base. -/
theorem finset_fixed_above {f : Finset α → Finset α} {p : Finset α} (ascends : Ascends f p) (base H : Finset α)
    (above : ∀ k, base ⊆ f^[k] p) (inside : ∀ k, f^[k] p \ base ⊆ H) : f (f^[H.card] p) = f^[H.card] p := by
  refine fixed_of_boundedAscent ascends (fun s => (s \ base).card) H.card (fun k strict => ?_)
    fun k => Finset.card_le_card (inside k)
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset_sdiff strict.1 subset_rfl, fun back => strict.2 fun x hx => ?_⟩
  by_cases inBase : x ∈ base
  · exact above k inBase
  · exact (Finset.mem_sdiff.mp (back (Finset.mem_sdiff.mpr ⟨hx, inBase⟩))).1

/-- Once the bound on new elements is exhausted, adding again is redundant. -/
theorem finset_union_stable (add : Finset α → Finset α) (bound : Finset α)
    (inside : ∀ set, add set ⊆ bound) (start : Finset α) {n : ℕ} (fuel : bound.card ≤ n) :
    add ((fun set => set ∪ add set)^[n] start) ⊆ (fun set => set ∪ add set)^[n] start := by
  set f : Finset α → Finset α := fun set => set ∪ add set with f_def
  have ascends : Ascends f start := ascends_of_inflationary (fun _ => Finset.subset_union_left) start
  have above : ∀ k, start ⊆ f^[k] start := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih => exact ih.trans (ascends k)
  have added : ∀ k, f^[k] start \ start ⊆ bound := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro x hx
        obtain ⟨member, notStart⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp member with old | new
        · exact ih (Finset.mem_sdiff.mpr ⟨old, notStart⟩)
        · exact inside _ new
  have fixed := finset_fixed_above ascends start bound above added
  rw [stable_of_fixed f fixed n fuel]
  exact Finset.union_eq_left.mp fixed

end Finset

/-! ## Controls -/

namespace Controls

/-- Without a bound, an ascending iteration need never be fixed. -/
example (n : ℕ) : Nat.succ (Nat.succ^[n] 0) ≠ Nat.succ^[n] 0 := Nat.succ_ne_self _

/-- Without ascent, a bounded iteration need never be fixed: `x ↦ 1 - x` on `{0, 1}` swaps forever. -/
example (n : ℕ) : (fun x : ℕ => 1 - x)^[n + 1] 0 ≠ (fun x : ℕ => 1 - x)^[n] 0 := by
  have period : ∀ n, (fun x : ℕ => 1 - x)^[n] 0 = n % 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; omega
  rw [period, period]
  omega

end Controls

end Mettapedia.Logic.StableIteration
