module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Long-poll intake: retrying over a stuck transport stalls, rebuilding recovers

A messaging transport receives updates by long polling. Each poll is a request
with a client deadline `D`. A poll that times out lasts `D`; a successful one
lasts at most `D` and delivers the updates pending when it began. After a
success the intake polls again at once. After a timeout preceded by `f`
consecutive timeouts it waits `backoff f`; with `expBackoff Bmax f =
min (2 ^ f) Bmax` the waits are 1, 2, 4, … seconds, capped at `Bmax`.

Polls reuse the transport's state (a pooled connection, a worker), which is
healthy or stuck. A poll on a stuck state times out. A poll on a healthy state
succeeds or times out, as the environment chooses, and before any poll the
environment may stick the state. A stuck state stays stuck until the intake
rebuilds it. The environment is a choice function per poll (`Env`).

Two policies (`Intake`):
* `Intake.plain D backoff`: after a timeout, back off and poll again over the
  same state;
* `Intake.repair D backoff k`: the same, but every timeout that leaves `k` or
  more consecutive timeouts also rebuilds the state and reports degradation.

The one assumption, made for the repair, is fairness (`Fair`): after a rebuild
the environment neither sticks the fresh state before its first poll nor fails
that poll. It constrains only rebuilds among the `k` polls considered. Some
such assumption is needed: an environment that sticks the state before every
poll defeats every intake (`no_recovery_without_fairness`).

Results:
* The plain rule never leaves a stuck state: once a poll meets it, every later
  poll times out, in every environment (`plain_stuck_forever`). From a stuck
  state it never delivers an update (`plain_never_delivers`), and its time
  without a success is unbounded (`plain_stall_unbounded`). Fairness holds for
  it vacuously (`fair_plain`): it lacks the rebuild, not a fair environment.
* Under fairness the repair succeeds from any configuration after at most `k`
  consecutive timeouts, within `k * D + (the backoffs waited) + D`, which is
  at most `k * (D + Bmax) + D`; that success delivers every update already
  pending at the start (`repair_recovers`, `repair_delivers`).
* In an environment that answers every poll on a healthy state, from a stuck
  state the plain rule never succeeds while the repair does (`separation`).
* The repair reports every stall, with no fairness needed: `k` consecutive
  timeouts end in a report, and so does every stall lasting `k * (D + Bmax)`
  (`repair_reports`, `repair_reports_long_stall`).
* The repair costs nothing when healthy: it runs exactly as the plain rule
  until a timeout leaves `k` consecutive timeouts; without timeouts it never
  rebuilds (`repair_agrees_with_plain`, `repair_eq_plain_of_no_timeout`).
* With `D = 30` s, backoff `min (2 ^ f) 64` s and `k = 3`, the repair succeeds
  within 127 s of any configuration, a bound that a fair environment attains;
  the general bound gives 312 s (`repair30_recovers_within_127`,
  `repair30_bound_attained`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Protocols.PollRecovery

/-- The transport's reusable state: a pooled connection, a worker. -/
inductive Health where
  | healthy
  | stuck
  deriving DecidableEq, Repr

/-- The intake just before a poll. -/
structure Config where
  /-- Consecutive timed-out polls since the last success. -/
  failures : ℕ
  /-- The transport state the next poll reuses. -/
  health : Health
  deriving DecidableEq, Repr

/-- The environment's choices, by poll number. -/
structure Env where
  /-- The environment sticks the state just before poll `n`. -/
  stick : ℕ → Bool
  /-- Poll `n` succeeds if its state is healthy. -/
  answer : ℕ → Bool
  /-- How long poll `n` takes if it succeeds; the deadline cuts it. -/
  latency : ℕ → ℕ

/-- An environment that never sticks the state and answers every poll on a
healthy state after `t` seconds. -/
def Env.perfect (t : ℕ) : Env := ⟨fun _ => false, fun _ => true, fun _ => t⟩

/-- The state poll `n` meets: the configuration's, unless the environment
sticks it. -/
def meets (e : Env) (n : ℕ) (c : Config) : Health :=
  if e.stick n then .stuck else c.health

/-- Poll `n` from `c` succeeds: its state is healthy and the environment
answers. -/
def pollOk (e : Env) (n : ℕ) (c : Config) : Bool :=
  match meets e n c with
  | .healthy => e.answer n
  | .stuck => false

/-- An intake: the poll deadline; `backoff f`, the wait after a timeout
preceded by `f` consecutive timeouts; and `rebuild f`, whether a timeout that
leaves `f` consecutive timeouts rebuilds the state. -/
structure Intake where
  deadline : ℕ
  backoff : ℕ → ℕ
  rebuild : ℕ → Bool

/-- Exponential backoff capped at `Bmax`: 1, 2, 4, … -/
def expBackoff (Bmax f : ℕ) : ℕ := min (2 ^ f) Bmax

namespace Intake

/-- The plain rule: back off and poll again over the same state. -/
def plain (D : ℕ) (backoff : ℕ → ℕ) : Intake := ⟨D, backoff, fun _ => false⟩

/-- The repair: also rebuild the state, and report degradation, at every
timeout that leaves `k` or more consecutive timeouts. -/
def repair (D : ℕ) (backoff : ℕ → ℕ) (k : ℕ) : Intake :=
  ⟨D, backoff, fun f => decide (k ≤ f)⟩

/-- The configuration after poll `n` from `c`. A success resets the count. A
timeout raises it and, when the rule says so, leaves a fresh, healthy state. -/
def step (I : Intake) (e : Env) (n : ℕ) (c : Config) : Config :=
  if pollOk e n c then ⟨0, .healthy⟩
  else if I.rebuild (c.failures + 1) then ⟨c.failures + 1, .healthy⟩
  else ⟨c.failures + 1, meets e n c⟩

/-- The configuration before poll `n`, from `c` before poll `0`. -/
def run (I : Intake) (e : Env) (c : Config) : ℕ → Config
  | 0 => c
  | n + 1 => I.step e n (run I e c n)

/-- Poll `n` of the run succeeds. -/
def ok (I : Intake) (e : Env) (c : Config) (n : ℕ) : Bool := pollOk e n (I.run e c n)

/-- At poll `n` of the run the intake rebuilds its state and reports
degradation. -/
def rebuildsAt (I : Intake) (e : Env) (c : Config) (n : ℕ) : Bool :=
  !I.ok e c n && I.rebuild ((I.run e c n).failures + 1)

/-- How long poll `n` lasts: the deadline on a timeout, at most the deadline
on a success. -/
def duration (I : Intake) (e : Env) (c : Config) (n : ℕ) : ℕ :=
  if I.ok e c n then min (e.latency n) I.deadline else I.deadline

/-- The wait after poll `n`: none after a success, the backoff after a
timeout. -/
def pause (I : Intake) (e : Env) (c : Config) (n : ℕ) : ℕ :=
  if I.ok e c n then 0 else I.backoff (I.run e c n).failures

/-- When poll `n` starts; poll `0` starts at time `0`. -/
def start (I : Intake) (e : Env) (c : Config) : ℕ → ℕ
  | 0 => 0
  | n + 1 => start I e c n + I.duration e c n + I.pause e c n

/-- When poll `n` ends. -/
def finish (I : Intake) (e : Env) (c : Config) (n : ℕ) : ℕ :=
  I.start e c n + I.duration e c n

/-- Poll `m` delivers an update that arrived at time `u`: the poll succeeds,
and the update was pending when it began. -/
def Delivers (I : Intake) (e : Env) (c : Config) (u m : ℕ) : Prop :=
  I.ok e c m = true ∧ u ≤ I.start e c m

end Intake

open Intake

/-- Fairness for the `k` polls from poll `n`: after a rebuild among them, the
environment neither sticks the fresh state before its first poll nor fails
that poll. -/
def Fair (I : Intake) (e : Env) (c : Config) (n k : ℕ) : Prop :=
  ∀ m, n ≤ m → m < n + k → I.rebuildsAt e c m = true →
    e.stick (m + 1) = false ∧ e.answer (m + 1) = true

/-- How long `j` consecutive timeouts take after `f` earlier ones: each lasts
`D` and is followed by its backoff. -/
def stallTime (D : ℕ) (backoff : ℕ → ℕ) (f j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (D + backoff (f + i))

/-- How many consecutive timeouts the repair takes to rebuild after `f`
earlier ones. -/
def timeoutsToRebuild (k f : ℕ) : ℕ := max (k - f) 1

/-! ### Basic facts about runs -/

theorem meets_of_stuck (e : Env) (n : ℕ) (c : Config) (h : c.health = .stuck) :
    meets e n c = .stuck := by
  unfold meets
  split <;> simp_all

theorem pollOk_of_stuck (e : Env) (n : ℕ) (c : Config) (h : meets e n c = .stuck) :
    pollOk e n c = false := by
  simp [pollOk, h]

namespace Intake

section Basics

variable (I : Intake) (e : Env) (c : Config)

@[simp] theorem plain_rebuild (D : ℕ) (b : ℕ → ℕ) (f : ℕ) : (plain D b).rebuild f = false :=
  rfl

@[simp] theorem repair_rebuild (D : ℕ) (b : ℕ → ℕ) (k f : ℕ) :
    (repair D b k).rebuild f = decide (k ≤ f) :=
  rfl

@[simp] theorem run_zero : I.run e c 0 = c := rfl

theorem run_succ (n : ℕ) : I.run e c (n + 1) = I.step e n (I.run e c n) := rfl

@[simp] theorem start_zero : I.start e c 0 = 0 := rfl

theorem start_succ (n : ℕ) :
    I.start e c (n + 1) = I.start e c n + I.duration e c n + I.pause e c n := rfl

/-- A timeout that does not rebuild keeps the state the poll met. -/
theorem step_of_timeout_keep (n : ℕ) (c : Config) (h : pollOk e n c = false)
    (hr : I.rebuild (c.failures + 1) = false) :
    I.step e n c = ⟨c.failures + 1, meets e n c⟩ := by
  simp [step, h, hr]

theorem failures_of_timeout (n : ℕ) (h : I.ok e c n = false) :
    (I.run e c (n + 1)).failures = (I.run e c n).failures + 1 := by
  simp only [ok] at h
  rw [run_succ]
  unfold step
  split_ifs with h1
  · simp [h] at h1
  · rfl
  · rfl

theorem run_of_rebuild (n : ℕ) (h : I.rebuildsAt e c n = true) :
    I.run e c (n + 1) = ⟨(I.run e c n).failures + 1, .healthy⟩ := by
  obtain ⟨h1, h2⟩ : I.ok e c n = false ∧ I.rebuild ((I.run e c n).failures + 1) = true := by
    simpa [rebuildsAt] using h
  simp only [ok] at h1
  rw [run_succ, step]
  simp [h1, h2]

theorem duration_le (n : ℕ) : I.duration e c n ≤ I.deadline := by
  unfold duration
  split
  · exact min_le_right _ _
  · exact le_rfl

theorem duration_of_timeout (n : ℕ) (h : I.ok e c n = false) :
    I.duration e c n = I.deadline := by
  simp [duration, h]

theorem pause_of_timeout (n : ℕ) (h : I.ok e c n = false) :
    I.pause e c n = I.backoff (I.run e c n).failures := by
  simp [pause, h]

theorem pause_le (Bmax : ℕ) (hb : ∀ f, I.backoff f ≤ Bmax) (n : ℕ) :
    I.pause e c n ≤ Bmax := by
  unfold pause
  split
  · exact Nat.zero_le _
  · exact hb _

theorem start_mono : Monotone (I.start e c) :=
  monotone_nat_of_le_succ fun n => by rw [start_succ]; omega

theorem finish_le_start_succ (n : ℕ) : I.finish e c n ≤ I.start e c (n + 1) := by
  rw [start_succ, finish]
  omega

theorem finish_mono : Monotone (I.finish e c) :=
  monotone_nat_of_le_succ fun n =>
    (I.finish_le_start_succ e c n).trans (by rw [finish]; omega)

/-- Any `j` polls, whatever their outcomes, take at most `j * (D + Bmax)`. -/
theorem start_add_le (Bmax : ℕ) (hb : ∀ f, I.backoff f ≤ Bmax) (n j : ℕ) :
    I.start e c (n + j) ≤ I.start e c n + j * (I.deadline + Bmax) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, start_succ]
    have h1 := I.duration_le e c (n + j)
    have h2 := I.pause_le e c Bmax hb (n + j)
    have hmul : (j + 1) * (I.deadline + Bmax) = j * (I.deadline + Bmax) + (I.deadline + Bmax) := by
      ring
    omega

/-- After `j` consecutive timeouts from poll `n`, the count has grown by `j`. -/
theorem failures_of_timeouts (n j : ℕ) (h : ∀ i < j, I.ok e c (n + i) = false) :
    (I.run e c (n + j)).failures = (I.run e c n).failures + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, I.failures_of_timeout e c _ (h j (Nat.lt_succ_self j)),
      ih fun i hi => h i (Nat.lt_succ_of_lt hi)]
    omega

/-- Consecutive timeouts from poll `n` take exactly their stall time. -/
theorem start_of_timeouts (n j : ℕ) (h : ∀ i < j, I.ok e c (n + i) = false) :
    I.start e c (n + j) =
      I.start e c n + stallTime I.deadline I.backoff (I.run e c n).failures j := by
  induction j with
  | zero => simp [stallTime]
  | succ j ih =>
    have h' : ∀ i < j, I.ok e c (n + i) = false := fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hj : I.ok e c (n + j) = false := h j (Nat.lt_succ_self j)
    rw [← Nat.add_assoc, start_succ, ih h', I.duration_of_timeout e c _ hj,
      I.pause_of_timeout e c _ hj, I.failures_of_timeouts e c n j h']
    unfold stallTime
    rw [Finset.sum_range_succ]
    omega

end Basics

end Intake

/-! ### Stall time and the rebuild count -/

theorem stallTime_succ (D : ℕ) (b : ℕ → ℕ) (f j : ℕ) :
    stallTime D b f (j + 1) = stallTime D b f j + (D + b (f + j)) := by
  unfold stallTime
  rw [Finset.sum_range_succ]

/-- The stall time is the timeouts' deadlines plus the backoffs waited. -/
theorem stallTime_eq (D : ℕ) (b : ℕ → ℕ) (f j : ℕ) :
    stallTime D b f j = j * D + ∑ i ∈ Finset.range j, b (f + i) := by
  unfold stallTime
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem stallTime_mono (D : ℕ) (b : ℕ → ℕ) (f : ℕ) : Monotone (stallTime D b f) :=
  monotone_nat_of_le_succ fun j => by rw [stallTime_succ]; omega

theorem stallTime_le (D Bmax : ℕ) (b : ℕ → ℕ) (hb : ∀ f, b f ≤ Bmax) (f j : ℕ) :
    stallTime D b f j ≤ j * (D + Bmax) := by
  induction j with
  | zero => simp [stallTime]
  | succ j ih =>
    rw [stallTime_succ]
    have := hb (f + j)
    have hmul : (j + 1) * (D + Bmax) = j * (D + Bmax) + (D + Bmax) := by ring
    omega

theorem one_le_timeoutsToRebuild (k f : ℕ) : 1 ≤ timeoutsToRebuild k f :=
  le_max_right _ _

theorem timeoutsToRebuild_le (k f : ℕ) (hk : 1 ≤ k) : timeoutsToRebuild k f ≤ k :=
  max_le (Nat.sub_le k f) hk

theorem le_add_timeoutsToRebuild (k f : ℕ) : k ≤ f + timeoutsToRebuild k f := by
  have := le_max_left (k - f) 1
  unfold timeoutsToRebuild
  omega

theorem expBackoff_le (Bmax f : ℕ) : expBackoff Bmax f ≤ Bmax := min_le_right _ _

/-! ### The plain rule stalls forever -/

/-- The plain rule never rebuilds. -/
@[simp] theorem plain_rebuildsAt (D : ℕ) (b : ℕ → ℕ) (e : Env) (c : Config) (n : ℕ) :
    (plain D b).rebuildsAt e c n = false := by
  simp [rebuildsAt]

/-- Under the plain rule a stuck state stays stuck: once a poll meets it,
every later poll meets it and times out, whatever the environment does. -/
theorem plain_stuck_forever (D : ℕ) (b : ℕ → ℕ) (e : Env) (c : Config) (n : ℕ)
    (h : meets e n ((plain D b).run e c n) = .stuck) (m : ℕ) (hm : n ≤ m) :
    meets e m ((plain D b).run e c m) = .stuck ∧ (plain D b).ok e c m = false := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨h, pollOk_of_stuck e n _ h⟩
  | succ m _ ih =>
    have hstep : ((plain D b).run e c (m + 1)).health = .stuck := by
      rw [run_succ, step_of_timeout_keep _ _ _ _ (pollOk_of_stuck e m _ ih.1) rfl]
      exact ih.1
    have hmeets := meets_of_stuck e (m + 1) _ hstep
    exact ⟨hmeets, pollOk_of_stuck e (m + 1) _ hmeets⟩

/-- From a stuck state the plain rule never succeeds, in any environment. -/
theorem plain_never_succeeds (D : ℕ) (b : ℕ → ℕ) (e : Env) (c : Config)
    (hc : c.health = .stuck) (m : ℕ) : (plain D b).ok e c m = false :=
  (plain_stuck_forever D b e c 0 (meets_of_stuck e 0 c hc) m (Nat.zero_le m)).2

/-- From a stuck state the plain rule never delivers an update, however long
it runs. -/
theorem plain_never_delivers (D : ℕ) (b : ℕ → ℕ) (e : Env) (c : Config)
    (hc : c.health = .stuck) (u m : ℕ) : ¬ (plain D b).Delivers e c u m := by
  rintro ⟨hok, -⟩
  rw [plain_never_succeeds D b e c hc m] at hok
  exact Bool.false_ne_true hok

/-- Polls that all time out: poll `n` starts no earlier than `n * D`. -/
theorem start_ge_of_timeouts (I : Intake) (e : Env) (c : Config) (n : ℕ)
    (h : ∀ m < n, I.ok e c m = false) : n * I.deadline ≤ I.start e c n := by
  have := I.start_of_timeouts e c 0 n (by simpa using h)
  rw [Nat.zero_add, start_zero, Nat.zero_add, stallTime_eq] at this
  omega

/-- From a stuck state the plain rule's time without a success is unbounded:
every poll times out, and poll `T` starts no earlier than time `T`. -/
theorem plain_stall_unbounded (D : ℕ) (b : ℕ → ℕ) (hD : 0 < D) (e : Env) (c : Config)
    (hc : c.health = .stuck) :
    (∀ m, (plain D b).ok e c m = false) ∧ ∀ T, T ≤ (plain D b).start e c T := by
  refine ⟨plain_never_succeeds D b e c hc, fun T => ?_⟩
  have h := start_ge_of_timeouts (plain D b) e c T fun m _ => plain_never_succeeds D b e c hc m
  have hT : T ≤ T * D := Nat.le_mul_of_pos_right T hD
  exact hT.trans h

/-- Fairness constrains only polls after a rebuild, so the plain rule
satisfies it in every environment. -/
theorem fair_plain (D : ℕ) (b : ℕ → ℕ) (e : Env) (c : Config) (n k : ℕ) :
    Fair (plain D b) e c n k := by
  intro m _ _ h
  simp at h

/-- An environment that answers every poll on a healthy state is fair. -/
theorem fair_perfect (I : Intake) (t : ℕ) (c : Config) (n k : ℕ) :
    Fair I (Env.perfect t) c n k :=
  fun _ _ _ _ => ⟨rfl, rfl⟩

/-- An environment that sticks the state before every poll. -/
def Env.alwaysStuck : Env := ⟨fun _ => true, fun _ => true, fun _ => 0⟩

/-- Some assumption on the environment is needed: if it sticks the state
before every poll, no intake ever succeeds, the repair included. -/
theorem no_recovery_without_fairness (I : Intake) (c : Config) (m : ℕ) :
    I.ok Env.alwaysStuck c m = false :=
  pollOk_of_stuck _ _ _ (by simp [meets, Env.alwaysStuck])

/-! ### The repair recovers within a bound -/

/-- Recovery for any intake that rebuilds once `k` consecutive polls have
timed out: under fairness, a success comes within `timeoutsToRebuild k f ≤ k`
timeouts, where `f` is the starting count. -/
theorem recovers_of_rebuild (I : Intake) (k Bmax : ℕ) (hk : 1 ≤ k)
    (hrule : ∀ f, k ≤ f → I.rebuild f = true) (hb : ∀ f, I.backoff f ≤ Bmax)
    (e : Env) (c : Config) (n : ℕ) (fair : Fair I e c n k) :
    ∃ m, n ≤ m ∧ m ≤ n + timeoutsToRebuild k (I.run e c n).failures ∧
      I.ok e c m = true ∧ (∀ i, n ≤ i → i < m → I.ok e c i = false) ∧
      I.finish e c m ≤ I.start e c n +
        stallTime I.deadline I.backoff (I.run e c n).failures
          (timeoutsToRebuild k (I.run e c n).failures) + I.deadline ∧
      I.finish e c m ≤ I.start e c n + k * (I.deadline + Bmax) + I.deadline := by
  set f := (I.run e c n).failures
  set t := timeoutsToRebuild k f
  have ht1 : 1 ≤ t := one_le_timeoutsToRebuild k f
  have htk : t ≤ k := timeoutsToRebuild_le k f hk
  have hkt : k ≤ f + t := le_add_timeoutsToRebuild k f
  -- Some poll among `n, …, n + t` succeeds: if the first `t` time out, the
  -- last of them rebuilds, and fairness lets the next poll succeed.
  have hex : ∃ j, j ≤ t ∧ I.ok e c (n + j) = true := by
    by_contra hno
    have hall : ∀ i < t, I.ok e c (n + i) = false := fun i hi => by
      cases hi' : I.ok e c (n + i) with
      | false => rfl
      | true => exact absurd ⟨i, hi.le, hi'⟩ hno
    have hlast : I.ok e c (n + (t - 1)) = false := hall (t - 1) (by omega)
    have hcount : (I.run e c (n + (t - 1))).failures = f + (t - 1) :=
      I.failures_of_timeouts e c n (t - 1) fun i hi => hall i (by omega)
    have hreb : I.rebuildsAt e c (n + (t - 1)) = true := by
      simp only [rebuildsAt, hlast, hcount, Bool.not_false, Bool.true_and]
      exact hrule _ (by omega)
    obtain ⟨hstick, hanswer⟩ := fair (n + (t - 1)) (by omega) (by omega) hreb
    have hrun := I.run_of_rebuild e c (n + (t - 1)) hreb
    have hsucc : I.ok e c (n + t) = true := by
      have heq : n + t = n + (t - 1) + 1 := by omega
      rw [heq, ok, hrun]
      simp [pollOk, meets, hstick, hanswer]
    exact hno ⟨t, le_rfl, hsucc⟩
  -- Take the first success.
  have hex' : ∃ j, I.ok e c (n + j) = true := hex.imp fun _ h => h.2
  obtain ⟨j, hj, hjt, hbefore⟩ : ∃ j, I.ok e c (n + j) = true ∧ j ≤ t ∧
      ∀ i < j, I.ok e c (n + i) = false := by
    refine ⟨Nat.find hex', Nat.find_spec hex', ?_, fun i hi => ?_⟩
    · obtain ⟨j, hjt, hj⟩ := hex
      exact (Nat.find_min' hex' hj).trans hjt
    · simpa using Nat.find_min hex' hi
  have hstart : I.start e c (n + j) = I.start e c n + stallTime I.deadline I.backoff f j :=
    I.start_of_timeouts e c n j hbefore
  have hdur := I.duration_le e c (n + j)
  have hmono : stallTime I.deadline I.backoff f j ≤ stallTime I.deadline I.backoff f t :=
    stallTime_mono I.deadline I.backoff f hjt
  have hstall : stallTime I.deadline I.backoff f t ≤ t * (I.deadline + Bmax) :=
    stallTime_le I.deadline Bmax I.backoff hb f t
  have hmul : t * (I.deadline + Bmax) ≤ k * (I.deadline + Bmax) := Nat.mul_le_mul_right _ htk
  refine ⟨n + j, Nat.le_add_right _ _, by omega, hj, fun i hi1 hi2 => ?_, ?_, ?_⟩
  · have := hbefore (i - n) (by omega)
    rwa [Nat.add_sub_of_le hi1] at this
  · unfold finish
    omega
  · unfold finish
    omega

/-- **Recovery.** From any configuration, under fairness, the repair succeeds
after at most `k` consecutive timeouts, within `k * D + (the backoffs waited)
+ D ≤ k * (D + Bmax) + D`. The exact middle term is the `stallTime` of
`timeoutsToRebuild k f` timeouts from the starting count `f`: their deadlines
plus their backoffs (`stallTime_eq`). -/
theorem repair_recovers (D Bmax k : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) (hb : ∀ f, b f ≤ Bmax)
    (e : Env) (c : Config) (n : ℕ) (fair : Fair (repair D b k) e c n k) :
    ∃ m, n ≤ m ∧ m ≤ n + k ∧ (repair D b k).ok e c m = true ∧
      (∀ i, n ≤ i → i < m → (repair D b k).ok e c i = false) ∧
      (repair D b k).finish e c m ≤ (repair D b k).start e c n +
        stallTime D b ((repair D b k).run e c n).failures
          (timeoutsToRebuild k ((repair D b k).run e c n).failures) + D ∧
      (repair D b k).finish e c m ≤ (repair D b k).start e c n + k * (D + Bmax) + D := by
  obtain ⟨m, h1, h2, h3, h4, h5, h6⟩ := recovers_of_rebuild (repair D b k) k Bmax hk
    (fun _ hf => decide_eq_true hf) hb e c n fair
  exact ⟨m, h1, h2.trans (Nat.add_le_add_left (timeoutsToRebuild_le k _ hk) n), h3, h4, h5, h6⟩

/-- The recovering success delivers every update pending when poll `n`
began. -/
theorem repair_delivers (D Bmax k : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) (hb : ∀ f, b f ≤ Bmax)
    (e : Env) (c : Config) (n : ℕ) (fair : Fair (repair D b k) e c n k)
    (u : ℕ) (hu : u ≤ (repair D b k).start e c n) :
    ∃ m, n ≤ m ∧ m ≤ n + k ∧ (repair D b k).Delivers e c u m ∧
      (repair D b k).finish e c m ≤ (repair D b k).start e c n + k * (D + Bmax) + D := by
  obtain ⟨m, h1, h2, h3, -, -, h6⟩ := repair_recovers D Bmax k b hk hb e c n fair
  exact ⟨m, h1, h2, ⟨h3, hu.trans ((repair D b k).start_mono e c h1)⟩, h6⟩

/-- **Separation.** In an environment that answers every poll on a healthy
state, which is fair, from a stuck state the plain rule never succeeds, while
the repair with the same deadline and backoff succeeds after at most `k`
timeouts, within `k * (D + Bmax) + D`. -/
theorem separation (D Bmax k : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) (hb : ∀ f, b f ≤ Bmax)
    (t f : ℕ) :
    (∀ m, (plain D b).ok (Env.perfect t) ⟨f, .stuck⟩ m = false) ∧
      ∃ m ≤ k, (repair D b k).ok (Env.perfect t) ⟨f, .stuck⟩ m = true ∧
        (repair D b k).finish (Env.perfect t) ⟨f, .stuck⟩ m ≤ k * (D + Bmax) + D := by
  refine ⟨plain_never_succeeds D b _ _ rfl, ?_⟩
  obtain ⟨m, -, h2, h3, -, -, h6⟩ :=
    repair_recovers D Bmax k b hk hb (Env.perfect t) ⟨f, .stuck⟩ 0 (fair_perfect _ t _ 0 k)
  exact ⟨m, by simpa using h2, h3, by simpa using h6⟩

/-! ### The repair reports every stall -/

/-- **Reporting.** `k` consecutive timeouts end in a rebuild and a degradation
report, at the `k`-th of them, in any environment. -/
theorem repair_reports (D k : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) (e : Env) (c : Config) (n : ℕ)
    (h : ∀ i, n ≤ i → i < n + k → (repair D b k).ok e c i = false) :
    (repair D b k).rebuildsAt e c (n + (k - 1)) = true := by
  have hcount := (repair D b k).failures_of_timeouts e c n (k - 1)
    fun i hi => h (n + i) (by omega) (by omega)
  have hlast : (repair D b k).ok e c (n + (k - 1)) = false := h _ (by omega) (by omega)
  simp only [rebuildsAt, hlast, hcount, Bool.not_false, Bool.true_and]
  exact decide_eq_true (by omega)

/-- **Reporting in time.** A stall from poll `n` lasting `k * (D + Bmax)`, in
which no poll that ends succeeds, contains a rebuild with a degradation
report, in any environment. -/
theorem repair_reports_long_stall (D Bmax k : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k)
    (hb : ∀ f, b f ≤ Bmax) (e : Env) (c : Config) (n T : ℕ)
    (long : (repair D b k).start e c n + k * (D + Bmax) ≤ T)
    (stall : ∀ m, n ≤ m → (repair D b k).finish e c m ≤ T → (repair D b k).ok e c m = false) :
    (repair D b k).rebuildsAt e c (n + (k - 1)) = true ∧
      (repair D b k).finish e c (n + (k - 1)) ≤ T := by
  have hlast : (repair D b k).finish e c (n + (k - 1)) ≤ T := by
    have h1 := (repair D b k).start_add_le e c Bmax hb n (k - 1)
    have h2 := (repair D b k).duration_le e c (n + (k - 1))
    have hmul : (k - 1) * (D + Bmax) + (D + Bmax) = k * (D + Bmax) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    unfold finish
    change (repair D b k).start e c (n + (k - 1)) + (repair D b k).duration e c (n + (k - 1)) ≤ T
    change _ ≤ (repair D b k).start e c n + (k - 1) * (D + Bmax) at h1
    change _ ≤ D at h2
    omega
  refine ⟨repair_reports D k b hk e c n fun i hi1 hi2 => stall i hi1 ?_, hlast⟩
  exact ((repair D b k).finish_mono e c (by omega : i ≤ n + (k - 1))).trans hlast

/-! ### The repair costs nothing when healthy -/

/-- **No cost when healthy.** Until a timeout leaves `k` consecutive timeouts,
the repair runs exactly as the plain rule: the same configurations, the same
timing, and no rebuild. -/
theorem repair_agrees_with_plain (D k : ℕ) (b : ℕ → ℕ) (e : Env) (c : Config) (N : ℕ)
    (h : ∀ i < N, (plain D b).ok e c i = false → ((plain D b).run e c i).failures + 1 < k) :
    (∀ i ≤ N, (repair D b k).run e c i = (plain D b).run e c i ∧
      (repair D b k).start e c i = (plain D b).start e c i) ∧
    ∀ i < N, (repair D b k).rebuildsAt e c i = false := by
  have hrun : ∀ i ≤ N, (repair D b k).run e c i = (plain D b).run e c i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run_succ, run_succ, ih (by omega)]
      unfold step
      by_cases hok : pollOk e i ((plain D b).run e c i) = true
      · simp [hok]
      · have hlt := h i (by omega) (by simpa [ok] using hok)
        simp [hok, Nat.not_le.mpr hlt]
  have hok : ∀ i ≤ N, (repair D b k).ok e c i = (plain D b).ok e c i := fun i hi => by
    simp only [ok, hrun i hi]
  have hstart : ∀ i ≤ N, (repair D b k).start e c i = (plain D b).start e c i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [start_succ, start_succ, ih (by omega)]
      simp only [duration, pause, hok i (by omega), hrun i (by omega)]
      rfl
  refine ⟨fun i hi => ⟨hrun i hi, hstart i hi⟩, fun i hi => ?_⟩
  cases hp : (plain D b).ok e c i with
  | false =>
    have hlt := h i hi hp
    simp only [rebuildsAt, hok i hi.le, hp, hrun i hi.le]
    simp [Nat.not_le.mpr hlt]
  | true =>
    simp [rebuildsAt, hok i hi.le, hp]

/-- If no poll times out, the repair never rebuilds and runs exactly as the
plain rule. -/
theorem repair_eq_plain_of_no_timeout (D k : ℕ) (b : ℕ → ℕ) (e : Env) (c : Config)
    (h : ∀ i, (plain D b).ok e c i = true) (i : ℕ) :
    (repair D b k).run e c i = (plain D b).run e c i ∧
      (repair D b k).start e c i = (plain D b).start e c i ∧
      (repair D b k).rebuildsAt e c i = false := by
  have := repair_agrees_with_plain D k b e c (i + 1) fun j _ hj => by simp [h j] at hj
  exact ⟨(this.1 i (by omega)).1, (this.1 i (by omega)).2, this.2 i (by omega)⟩

/-! ### An instance: 30 s deadline, backoff capped at 64 s, rebuild after 3 -/

/-- The repair with a 30 s deadline, backoff `min (2 ^ f) 64` s (1, 2, 4, …,
64) and a rebuild after 3 consecutive timeouts. -/
def repair30 : Intake := repair 30 (expBackoff 64) 3

/-- From any configuration, under fairness, `repair30` succeeds within 127 s,
after at most 3 timeouts. The general bound `3 * (30 + 64) + 30` is 312 s. -/
theorem repair30_recovers_within_127 (e : Env) (c : Config) (n : ℕ)
    (fair : Fair repair30 e c n 3) :
    ∃ m, n ≤ m ∧ m ≤ n + 3 ∧ repair30.ok e c m = true ∧
      repair30.finish e c m ≤ repair30.start e c n + 127 := by
  obtain ⟨m, h1, h2, h3, -, h5, -⟩ :=
    repair_recovers 30 64 3 (expBackoff 64) (by norm_num) (expBackoff_le 64) e c n fair
  have key : ∀ f, stallTime 30 (expBackoff 64) f (timeoutsToRebuild 3 f) ≤ 97 := by
    intro f
    rcases f with _ | _ | _ | f
    · decide
    · decide
    · decide
    · have h1 : timeoutsToRebuild 3 (f + 3) = 1 := by
        unfold timeoutsToRebuild
        omega
      rw [h1]
      unfold stallTime
      rw [Finset.sum_range_one]
      have := expBackoff_le 64 (f + 1 + 1 + 1 + 0)
      omega
  have := key ((repair 30 (expBackoff 64) 3).run e c n).failures
  refine ⟨m, h1, h2, h3, ?_⟩
  change (repair 30 (expBackoff 64) 3).finish e c m ≤
    (repair 30 (expBackoff 64) 3).start e c n + 127
  omega

/-- The 127 s bound is attained: started stuck with no earlier timeouts, in a
fair environment that answers each poll on a healthy state after 30 s,
`repair30` times out three times and first succeeds at 127 s. -/
theorem repair30_bound_attained :
    Fair repair30 (Env.perfect 30) ⟨0, .stuck⟩ 0 3 ∧
      (∀ i < 3, repair30.ok (Env.perfect 30) ⟨0, .stuck⟩ i = false) ∧
      repair30.ok (Env.perfect 30) ⟨0, .stuck⟩ 3 = true ∧
      repair30.finish (Env.perfect 30) ⟨0, .stuck⟩ 3 = 127 := by
  refine ⟨fair_perfect _ _ _ _ _, ?_, ?_, ?_⟩ <;> decide

/-- In that environment the plain rule with the same deadline and backoff
never succeeds. -/
theorem plain30_never_succeeds (m : ℕ) :
    (plain 30 (expBackoff 64)).ok (Env.perfect 30) ⟨0, .stuck⟩ m = false :=
  plain_never_succeeds 30 _ _ _ rfl m

end Mettapedia.Protocols.PollRecovery
