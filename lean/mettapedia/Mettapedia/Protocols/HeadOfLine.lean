module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring

/-!
# One item that cannot be taken in, and all that waits behind it

Somebody takes in what arrives, one item after the other, in the order in which it arrived. Taking
an item in can fail, and then it is tried again, since nothing may get lost. If it fails every time,
everything behind it waits for ever: a letter that its reader cannot read stops the reader.

The repair is a second way to tell an item, one that can do less and so fails less often: its plain
words instead of the whole. After `k` failures in a row at the same item it is told that way. This
file proves what that gives, in every environment, and what it costs.

## Model

* `Env`: whether the attempt at time `t` to tell the item `x` in the way `w` fails. It may depend on
  the item (a letter that cannot be read), on the time (an outage), and on both.
* `Queue`: what waits, how often the attempt at its head has failed in a row, and what was told, with
  the way in which it was told.
* `step e k t`: one attempt. `k = 0` would tell everything plainly; `stubborn` never does.

## Results

* `stubborn_blocks`: without the second way, one item that always fails keeps everything that stands
  behind it from being told, for ever.
* `run_conserves`: with it, in every environment and at every time, what was told and what still
  waits are together exactly what arrived, in its order. Nothing is lost, told twice or overtaken,
  whether a failure was the item's fault or that of an outage.
* `run_told`: an item is told in plain words only after `k` failures at it, and told whole only
  where that succeeded.
* `run_empties`: if telling an item plainly does not fail, everything that waits is told after at most
  `k + 1` attempts for each item. What stands behind waits for each item before it that long and no
  longer (`run_reaches`).
* `waits_le`: with a wait after each failure that doubles, `0, 1, 3, 7, …`, the `k` waits at one item
  take `2 ^ k - 1 - k` together: four, if it is given up after three.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Protocols.HeadOfLine

universe u

variable {α : Type u}

/-- The two ways to tell an item: the whole of it, or only its plain words. -/
inductive Way where
  | whole
  | plain
  deriving DecidableEq

/-- Whether the attempt at a time to tell an item in some way fails. -/
abbrev Env (α : Type u) := ℕ → α → Way → Bool

/-- What waits, the failures in a row at its head, and what was told, oldest first. -/
structure Queue (α : Type u) where
  waiting : List α
  fails : ℕ
  told : List (α × Way)

/-- How the head is told after `f` failures at it, if it is given up after `k`. -/
def way (k f : ℕ) : Way := if f < k then .whole else .plain

/-- One attempt at the head of what waits. -/
def step (e : Env α) (k t : ℕ) : Queue α → Queue α
  | ⟨[], f, told⟩ => ⟨[], f, told⟩
  | ⟨x :: xs, f, told⟩ =>
    if e t x (way k f) then ⟨x :: xs, f + 1, told⟩ else ⟨xs, 0, told ++ [(x, way k f)]⟩

/-- `n` attempts, the first of them at time `t`. -/
def run (e : Env α) (k : ℕ) : ℕ → ℕ → Queue α → Queue α
  | _, 0, q => q
  | t, n + 1, q => run e k (t + 1) n (step e k t q)

theorem run_add (e : Env α) (k t m n : ℕ) (q : Queue α) :
    run e k t (m + n) q = run e k (t + m) n (run e k t m q) := by
  induction m generalizing t q with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.add_right_comm, run, ih, run]
    congr 1
    omega

/-! ## Without the second way -/

/-- One attempt of somebody who always tells the whole. -/
def stubborn (e : Env α) (t : ℕ) : Queue α → Queue α
  | ⟨[], f, told⟩ => ⟨[], f, told⟩
  | ⟨x :: xs, f, told⟩ =>
    if e t x .whole then ⟨x :: xs, f + 1, told⟩ else ⟨xs, 0, told ++ [(x, .whole)]⟩

/-- **One item that always fails stops everything behind it**, however long one tries. -/
theorem stubborn_blocks (e : Env α) (x : α) (hx : ∀ t, e t x .whole = true) (xs : List α)
    (told : List (α × Way)) (n : ℕ) :
    ∃ f, (List.range n).foldl (fun q t => stubborn e t q) ⟨x :: xs, 0, told⟩ =
      ⟨x :: xs, f, told⟩ := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f + 1, ?_⟩
    rw [List.range_succ, List.foldl_append, hf]
    simp [stubborn, hx]

/-! ## Nothing is lost, in any environment -/

theorem step_conserves (e : Env α) (k t : ℕ) (q : Queue α) :
    (step e k t q).told.map Prod.fst ++ (step e k t q).waiting =
      q.told.map Prod.fst ++ q.waiting := by
  obtain ⟨_ | ⟨x, xs⟩, f, told⟩ := q
  · rfl
  · by_cases h : e t x (way k f) <;> simp [step, h]

/-- **What was told and what waits are what arrived, in its order**, at every time and whatever
fails. -/
theorem run_conserves (e : Env α) (k t n : ℕ) (q : Queue α) :
    (run e k t n q).told.map Prod.fst ++ (run e k t n q).waiting =
      q.told.map Prod.fst ++ q.waiting := by
  induction n generalizing t q with
  | zero => rfl
  | succ n ih => rw [run, ih, step_conserves]

/-! ## How each item was told -/

/-- What holds of everything that was told, and of the failures at the head. -/
structure Honest (e : Env α) (k : ℕ) (q : Queue α) : Prop where
  whole : ∀ x, (x, Way.whole) ∈ q.told → ∃ t, e t x .whole = false
  plain : ∀ x, (x, Way.plain) ∈ q.told → ∃ s, ∀ j < k, e (s + j) x .whole = true

/-- The failures at the head that are counted took place, one after the other, before time `t`. -/
def Counted (e : Env α) (k t : ℕ) (q : Queue α) : Prop :=
  ∀ x xs, q.waiting = x :: xs → q.fails ≤ t ∧ ∀ j < q.fails, e (t - q.fails + j) x (way k j) = true

theorem step_honest (e : Env α) (k t : ℕ) (q : Queue α) (h : Honest e k q) (hc : Counted e k t q) :
    Honest e k (step e k t q) ∧ Counted e k (t + 1) (step e k t q) := by
  obtain ⟨_ | ⟨x, xs⟩, f, told⟩ := q
  · exact ⟨h, fun _ _ hw => by simp [step] at hw⟩
  obtain ⟨hft, hj⟩ := hc x xs rfl
  simp only at hft hj
  by_cases he : e t x (way k f)
  · refine ⟨⟨by simpa [step, he] using h.whole, by simpa [step, he] using h.plain⟩, ?_⟩
    intro y ys hy
    simp only [step, he, ite_true, List.cons.injEq] at hy ⊢
    obtain ⟨rfl, rfl⟩ := hy
    refine ⟨by omega, fun j hj' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
    · have := hj j hlt
      rwa [show t + 1 - (f + 1) + j = t - f + j by omega]
    · rwa [show t + 1 - (j + 1) + j = t by omega]
  · refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, ?_⟩
    · simp only [step, he, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton,
        Prod.mk.injEq] at hy
      rcases hy with hy | ⟨rfl, hw⟩
      · exact h.whole y hy
      · exact ⟨t, by rw [hw]; simpa using he⟩
    · simp only [step, he, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton,
        Prod.mk.injEq] at hy
      rcases hy with hy | ⟨rfl, hw⟩
      · exact h.plain y hy
      · have hk : k ≤ f := by
          by_contra hlt
          simp [way, not_le.mp hlt] at hw
        refine ⟨t - f, fun j hjk => ?_⟩
        have := hj j (lt_of_lt_of_le hjk hk)
        simpa [way, hjk] using this
    · intro y ys hy
      simp [step, he]

/-- **An item is told plainly only after `k` failures in a row at it, and whole only where that
succeeded.** -/
theorem run_told (e : Env α) (k t n : ℕ) (xs : List α) :
    Honest e k (run e k t n ⟨xs, 0, []⟩) := by
  suffices ∀ n t q, Honest e k q → Counted e k t q → Honest e k (run e k t n q) from
    this n t _ ⟨by simp, by simp⟩ fun _ _ _ => by simp
  intro n
  induction n with
  | zero => exact fun _ _ h _ => h
  | succ n ih =>
    intro t q h hc
    obtain ⟨h', hc'⟩ := step_honest e k t q h hc
    exact ih (t + 1) _ h' hc'

/-! ## How long it takes -/

/-- If telling it plainly does not fail, the head is told after at most `k + 1 - f` more attempts. -/
theorem head_told (e : Env α) (k : ℕ) (hp : ∀ t x, e t x .plain = false) (x : α) (xs : List α)
    (told : List (α × Way)) :
    ∀ r f t, f + r = k →
      ∃ m ≤ r + 1, ∃ w, run e k t m ⟨x :: xs, f, told⟩ = ⟨xs, 0, told ++ [(x, w)]⟩ := by
  intro r
  induction r with
  | zero =>
    intro f t hf
    have hw : way k f = .plain := by simp [way, show ¬ f < k by omega]
    exact ⟨1, le_rfl, .plain, by simp [run, step, hw, hp]⟩
  | succ r ih =>
    intro f t hf
    by_cases he : e t x (way k f)
    · obtain ⟨m, hm, w, hrun⟩ := ih (f + 1) (t + 1) (by omega)
      exact ⟨m + 1, by omega, w, by simpa [run, step, he] using hrun⟩
    · exact ⟨1, by omega, way k f, by simp [run, step, he]⟩

/-- **What stands behind some items is reached after at most `k + 1` attempts for each of them.** -/
theorem run_reaches (e : Env α) (k : ℕ) (hp : ∀ t x, e t x .plain = false) (before behind : List α) :
    ∀ t told, ∃ m ≤ (k + 1) * before.length, ∃ told',
      run e k t m ⟨before ++ behind, 0, told⟩ = ⟨behind, 0, told'⟩ := by
  induction before with
  | nil => exact fun t told => ⟨0, by simp, told, rfl⟩
  | cons x xs ih =>
    intro t told
    obtain ⟨m, hm, w, hrun⟩ := head_told e k hp x (xs ++ behind) told k 0 t (by omega)
    obtain ⟨m', hm', told', hrun'⟩ := ih (t + m) (told ++ [(x, w)])
    refine ⟨m + m', ?_, told', ?_⟩
    · rw [List.length_cons, Nat.mul_succ]
      omega
    · rw [run_add, List.cons_append, hrun, hrun']

/-- **Everything that waits is told**, after at most `k + 1` attempts for each item. -/
theorem run_empties (e : Env α) (k : ℕ) (hp : ∀ t x, e t x .plain = false) (xs : List α) (t : ℕ) :
    ∃ m ≤ (k + 1) * xs.length,
      (run e k t m ⟨xs, 0, []⟩).waiting = [] ∧
        (run e k t m ⟨xs, 0, []⟩).told.map Prod.fst = xs := by
  obtain ⟨m, hm, told, hrun⟩ := run_reaches e k hp xs [] t []
  rw [List.append_nil] at hrun
  refine ⟨m, hm, by rw [hrun], ?_⟩
  have := run_conserves e k t m ⟨xs, 0, []⟩
  rw [hrun] at this ⊢
  simpa using this

/-- The wait after the failure that follows `j` others in a row. -/
def wait (j : ℕ) : ℕ := 2 ^ j - 1

/-- **What the waits at one item take together**, if it is given up after `k` failures. -/
theorem waits_le (k : ℕ) : ((List.range k).map wait).sum + k + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [List.range_succ, List.map_append, List.sum_append, pow_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wait]
    omega

/-- After three failures: four seconds, if the waits are seconds. -/
example : ((List.range 3).map wait).sum = 4 := by decide

end Mettapedia.Protocols.HeadOfLine
