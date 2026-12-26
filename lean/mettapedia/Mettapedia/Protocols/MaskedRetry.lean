module

public import Mettapedia.Protocols.PollRecovery
public import Mettapedia.Protocols.ProviderFallback

/-!
# Retrying behind a fallback: losses that every cycle repeats and no outcome shows

An agent works in cycles. Beside its own work, a cycle may attempt a piece of maintenance that is
pending, such as a summary of old history. An attempt has a limit `L`: if it needs longer, it is
cut after `L`, or it is refused sooner, and it leaves nothing behind. The cycle then goes on without
it. A fallback stands in, the rest of the cycle succeeds, and that success is the outcome the cycle
shows. The next cycle finds the same work pending.

If nothing carries over from one attempt to the next, this can go on for ever: every cycle loses
a whole attempt, the work never advances, and every outcome shown is a success. This file says
exactly when that happens, proves a repair with its bounds, and proves that no part of the repair
can be left out.

## Model

* An environment (`Env`) says how long an attempt of each cycle needs at each level, when a failed
  one is refused if before the limit, how long the rest of each cycle takes and whether it succeeds.
  A higher level asks for less: a smaller part of the work, or a longer wait. Nothing is assumed of
  an environment beyond the hypotheses of a theorem.
* A rule (`Rule`) keeps records. From the time and a record it decides whether to attempt and at
  which level, what a failed attempt writes, and whether the failure is reported.
* A filing (`Filing`) says under which name each cycle looks its record up and files it again, and
  whether a cycle that shows a success clears the records. Records are lost here: a name computed
  from something that changes at every cycle is never looked up again, and a record of outcomes is
  cleared by the success of the rest. `Forgets` covers both.
* A run (`trace`) says of each cycle what it lost, whether the work advanced, whether the loss was
  reported, and the outcome shown. `Endless x c`: every cycle loses at least `c`, none advances
  the work, none reports, and every one shows a success.

The repair (`repaired b k`) keeps one record for the piece of work until the work advances (`Kept`):
how many attempts have failed, when the first began and when the last ended. It waits after a
failure as long again as the trouble has lasted, and at least `b`. It makes the next attempt one
level higher, and reports the `k`-th failure and every later one.

## Results

The failure.
* `endless_iff`: where nothing filed is found again, the endless loop runs if and only if every
  first attempt needs more than the limit, none fails before `c`, the rest of every cycle succeeds
  and one failure alone is not reported. What else the rule does with its record is of no effect
  (`record_fresh`). Then every cycle loses its whole attempt (`forgetful_loses`).
* `outcomes_blind`: no detector that sees only the outcomes shown can tell that run from a healthy
  one.
* `longer_limit`: where attempts last to the limit, a longer one ends the loop only if some first
  attempt passes within it. Otherwise every cycle loses the longer limit.

The repair.
* `quiet_lost_le_names`: where outcomes clear nothing and the `k`-th failure under a name is
  reported, at most `(k - 1) * L` is lost per name before progress or a report. One kept name
  bounds the loss (`kept_quietLossLe`, attained by `kept_bound_attained`), and an endless loop
  needs an endless supply of names (`endless_needs_names`).
* `paced_lost_log`: the loss grows with the logarithm of the time, in every environment. If no
  attempt fails before `c`, then `m` failed attempts in a row take at least `(2 ^ m - 1) * c`;
  however soon they fail, they take at least `2 ^ m * b / 4 - b`.
* `paced_recovers`: if every attempt from time `τ` on passes, one does by `2 * (τ + L) + b + w`,
  where the rest of a cycle takes at most `w`.
* `repaired_advances`, `repaired_advances_loss`: if attempts at level `J` or higher pass, the work
  advances after at most `J` failed attempts, whether or not anyone reads a report. The next attempt
  then comes at once, at level `0` (`repaired_after_progress`).
* `repaired_tells_by`: if no attempt passes, the second failure is reported, and that attempt
  begins by `2 * L + w`, if `b ≤ L`.
* `repaired_sent_le`: if each level halves the batch that an attempt sends, the failed attempts of a
  stretch without progress send at most twice the first batch, however many they are.
* `healthy_same`: until an attempt fails, the repair does what every rule does that attempts
  pending work at once, at the same times, and loses nothing.
* `new_name_attempts`: under a name not used before the attempt comes at once. So a name may change
  on purpose, as for another provider, at the price of `quiet_lost_le_names`.

No part is spare.
* `each_is_needed`: `Cures` asks for the bounded loss before progress or a report, the logarithmic
  loss over time, and progress wherever some level passes. The repair meets it. Without the kept
  name, the report, the wait, the change of level or the further attempts it does not. What each
  lack brings back: the endless loop itself (`without_record`), losses past every bound and untold
  (`without_report`), a whole attempt in every cycle (`without_wait`), work that never finishes
  (`without_change`, `without_retry`).
* `prompt_return_costs`: a rule that always tries again within `R` cycles of a recovery loses at
  least `⌊T / (R + 1)⌋` attempts in `T` cycles of an outage. So a capped wait cannot keep the loss
  logarithmic.

What going on without it costs. A cycle sends a window of a log, and a cache reads back the longest
common prefix with the window before it (`reused`).
* `moved_cut_pays`: if the start of the window moves at every cycle, every cycle pays for its whole
  window, however much the windows share.
* `kept_cut_pays`: with a fixed start the cycles pay for the growth of the log alone.
* `kept_start_pays`: a start that is kept until the window passes `H` blocks, and then moved to
  keep the newest `K`, costs the growth of the log and at most `K` blocks per `H - K` blocks of it,
  in however many cycles.

Losses that no failed attempt explains.
* `meter_bounds`, `meter_fires`, `meter_healthy`: a meter that adds up the losses and fires at a
  budget `B` bounds every untold loss below `B`, whatever caused it, and stays quiet where nothing
  is lost. It must be given the loss itself; by `outcomes_blind` an outcome does not carry it.

Two other failures.
* `poll_endless`, `poll_repaired`: polling over a stuck connection (`PollRecovery`) is an endless
  loop as well. Its timeouts are counted, but the count neither changes the connection nor reaches
  anyone. Rebuilding and reporting at the `k`-th timeout bounds the quiet loss by `k - 1` polls and
  their waits.
* `layout_untold`: a prompt layout that makes every eighth cycle pay again is no endless loop. Each
  cycle advances its work and no attempt fails, so there is nothing to retry and no failure to
  record; but the losses pass every bound untold, and a meter fires at the fourth of them.

Instance: 46 cycles in 54110 s. 44 attempts were cut after 900 s, one ended after 614 s and
one after 766 s.
* `instance_forgotten`: with records that are not found again the 46 cycles lose 40980 s.
* `instance_kept`: with one record kept, the same time without progress holds at most 6 such
  attempts, 5400 s; at most 5 if all last to the limit, 4500 s; and at most 11 with a floor of 60 s,
  however soon they fail. At most 900 s are lost before progress or a report, and at most 900 s in
  all if attempts at half the size pass within the limit.
* `instance_told`: if the rest of a cycle takes at most 657 s, the reported attempt begins by
  2457 s.
* `instance_sent`: 46 batches of 700000 blocks are 32200000; with halving, the failed attempts send
  at most 1400000.
* `instance_prompt`: 46 windows of at least 415342 blocks whose start moves each time cost at least
  19105732 blocks. With a fixed start and a growth of at most 34000 blocks per cycle they cost at
  most 1564000. In the first case a meter with a budget of a million fires within 3 cycles.

## Sources

* N. Bronson, A. Aghayev, A. Charapko and T. Zhu, *Metastable failures in distributed systems*,
  HotOS 2021. The failure outlasts its trigger because a feedback loop sustains it; retries and
  caches are their first examples, and they ask for an upper bound on the work that a failure
  multiplies. Here the loop is sustained by the fallback, whose success hides the loss and restores
  the state in which the next attempt is made.
* L. Huang et al., *Metastable failures in the wild*, OSDI 2022. Retry policies sustained more than
  half of the incidents they studied.
* P. Huang et al., *Gray failure: the Achilles' heel of cloud-scale systems*, HotOS 2017. They
  define such failures by differential observability: one party suffers what the observer of the
  system does not see. `outcomes_blind` is that gap, and the report and the meter close it.
* A. R. Karlin, M. S. Manasse, L. A. McGeoch and S. Owicki, *Competitive randomized algorithms for
  non-uniform problems*, SODA 1990. For waiting actively or giving way, a deterministic rule can
  stay within a factor 2 of the best choice in hindsight, and no better. The wait here strikes the
  same balance: it costs as much time as the trouble has, and `paced_recovers` has the factor 2.
* M. Luby, A. Sinclair and D. Zuckerman, *Optimal speedup of Las Vegas algorithms*, Information
  Processing Letters 47, 1993. Runs of unknown length are cut and restarted under limits that are
  powers of two, which costs a logarithmic factor over the best limit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Protocols.MaskedRetry

open Finset

/-! ### What cycles cost and show -/

/-- What one cycle did to a piece of pending work. -/
structure Cycle where
  /-- What the cycle spent on an attempt that left nothing behind. -/
  lost : ℕ
  /-- The work advanced. -/
  advanced : Bool
  /-- The loss was reported. -/
  told : Bool
  /-- The outcome the cycle shows to whoever watches outcomes. -/
  shown : Bool
  deriving DecidableEq, Repr

/-- A run, cycle by cycle. -/
abbrev Trace := ℕ → Cycle

/-- What the `n` cycles from cycle `a` lose. -/
def lostIn (x : Trace) (a n : ℕ) : ℕ := ∑ i ∈ range n, (x (a + i)).lost

/-- None of the `n` cycles from cycle `a` advances the work or reports a loss. -/
def Quiet (x : Trace) (a n : ℕ) : Prop :=
  ∀ i < n, (x (a + i)).advanced = false ∧ (x (a + i)).told = false

/-- Whatever is lost before the next progress or report is at most `B`. -/
def QuietLossLe (x : Trace) (B : ℕ) : Prop :=
  ∀ a n, Quiet x a n → lostIn x a n ≤ B

/-- The failure: every cycle loses at least `c`, no cycle advances the work or reports a loss,
and every cycle shows a success. -/
def Endless (x : Trace) (c : ℕ) : Prop :=
  ∀ t, c ≤ (x t).lost ∧ (x t).advanced = false ∧ (x t).told = false ∧ (x t).shown = true

/-- Losses without bound, none of them reported. -/
def Untold (x : Trace) : Prop :=
  (∀ t, (x t).told = false) ∧ ∀ B, ∃ n, B < lostIn x 0 n

theorem lostIn_succ (x : Trace) (a n : ℕ) :
    lostIn x a (n + 1) = lostIn x a n + (x (a + n)).lost := sum_range_succ _ _

theorem Endless.lost_ge {x : Trace} {c : ℕ} (h : Endless x c) (a n : ℕ) :
    n * c ≤ lostIn x a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lostIn_succ, Nat.succ_mul]
    exact Nat.add_le_add ih (h (a + n)).1

theorem Endless.quiet {x : Trace} {c : ℕ} (h : Endless x c) (a n : ℕ) : Quiet x a n :=
  fun i _ => ⟨(h (a + i)).2.1, (h (a + i)).2.2.1⟩

theorem Endless.untold {x : Trace} {c : ℕ} (h : Endless x c) (hc : 0 < c) : Untold x := by
  refine ⟨fun t => (h t).2.2.1, fun B => ⟨B + 1, ?_⟩⟩
  have h1 := h.lost_ge 0 (B + 1)
  have h2 : B + 1 ≤ (B + 1) * c := Nat.le_mul_of_pos_right _ hc
  omega

/-- The failure exceeds every bound on what may be lost before progress or a report. -/
theorem Endless.not_quietLossLe {x : Trace} {c : ℕ} (h : Endless x c) (hc : 0 < c) (B : ℕ) :
    ¬ QuietLossLe x B := fun hB => by
  obtain ⟨n, hn⟩ := (h.untold hc).2 B
  exact absurd (hB 0 n (h.quiet 0 n)) (not_le.mpr hn)

/-! ### Attempts, records and their names -/

/-- The surroundings of a piece of pending work, cycle by cycle. -/
structure Env where
  /-- How long an attempt of cycle `t` at level `j` takes to succeed; if longer than the limit, it
  fails. A higher level asks for less: a smaller part of the work, or a longer wait. -/
  need : ℕ → ℕ → ℕ
  /-- When an attempt of cycle `t` that fails is refused, if before the limit. -/
  refused : ℕ → ℕ
  /-- What the rest of cycle `t` takes. -/
  work : ℕ → ℕ
  /-- Whether the rest of cycle `t` succeeds; where the attempt failed, a fallback stands in for
  its result. -/
  rest : ℕ → Bool

/-- A retry rule that reads and writes records of type `σ`. -/
structure Rule (σ : Type) where
  /-- The record of a piece of work without a failed attempt. -/
  fresh : σ
  /-- At time `now` with record `r`: the level of an attempt, or `none` to go on without one. -/
  attempt : (now : ℕ) → (r : σ) → Option ℕ
  /-- The record after an attempt that began at `began` and failed at `now`. -/
  failed : (began now : ℕ) → (r : σ) → σ
  /-- Whether a failed attempt that leaves this record is reported. -/
  tell : σ → Bool

/-- How a record gets from one cycle to a later one. -/
structure Filing where
  /-- The name under which cycle `t` looks its record up and files it again. -/
  name : ℕ → ℕ
  /-- A cycle that shows a success clears the records. -/
  cleared : Bool

variable {σ : Type}

/-- How long a failed attempt of cycle `t` takes: until it is refused, at most the limit `L`. -/
def Env.spent (e : Env) (L t : ℕ) : ℕ := min (e.refused t) L

theorem Env.spent_le (e : Env) (L t : ℕ) : e.spent L t ≤ L := min_le_right _ _

/-- One cycle from time `now` with record `r`: what it did, how long its attempt took, and the
record it leaves. An attempt gets the limit `L`. The outcome shown is that of the rest. -/
def act (R : Rule σ) (L : ℕ) (e : Env) (t now : ℕ) (r : σ) : Cycle × ℕ × σ :=
  match R.attempt now r with
  | none => (⟨0, false, false, e.rest t⟩, 0, r)
  | some j =>
    if e.need t j ≤ L then (⟨0, true, false, e.rest t⟩, e.need t j, R.fresh)
    else (⟨e.spent L t, false, R.tell (R.failed now (now + e.spent L t) r), e.rest t⟩,
      e.spent L t, R.failed now (now + e.spent L t) r)

/-- The clock and the filed records. -/
structure World (σ : Type) where
  now : ℕ
  files : ℕ → σ

section Run

variable (R : Rule σ) (F : Filing) (L : ℕ) (e : Env)

/-- The world after cycle `t`. -/
def step (t : ℕ) (w : World σ) : World σ where
  now := w.now + (act R L e t w.now (w.files (F.name t))).2.1 + e.work t
  files :=
    if F.cleared = true ∧ e.rest t = true then fun _ => R.fresh
    else Function.update w.files (F.name t) (act R L e t w.now (w.files (F.name t))).2.2

/-- The world before cycle `t`. -/
def world : ℕ → World σ
  | 0 => ⟨0, fun _ => R.fresh⟩
  | t + 1 => step R F L e t (world t)

/-- When cycle `t` begins. -/
def clock (t : ℕ) : ℕ := (world R F L e t).now

/-- The record cycle `t` acts on. -/
def record (t : ℕ) : σ := (world R F L e t).files (F.name t)

/-- The run. -/
def trace : Trace := fun t => (act R L e t (clock R F L e t) (record R F L e t)).1

/-- Cycle `t` makes an attempt, and it fails. -/
def FailsAt (t : ℕ) : Prop :=
  ∃ j, R.attempt (clock R F L e t) (record R F L e t) = some j ∧ L < e.need t j

end Run

section Basics

variable (R : Rule σ) (F : Filing) (L : ℕ) (e : Env)

@[simp] theorem clock_zero : clock R F L e 0 = 0 := rfl

@[simp] theorem record_zero : record R F L e 0 = R.fresh := rfl

theorem clock_succ (t : ℕ) : clock R F L e (t + 1) =
    clock R F L e t + (act R L e t (clock R F L e t) (record R F L e t)).2.1 + e.work t := rfl

theorem files_succ (t : ℕ) : (world R F L e (t + 1)).files =
    if F.cleared = true ∧ e.rest t = true then fun _ => R.fresh
    else Function.update (world R F L e t).files (F.name t)
      (act R L e t (clock R F L e t) (record R F L e t)).2.2 := rfl

theorem trace_shown (t : ℕ) : (trace R F L e t).shown = e.rest t := by
  unfold trace act
  split
  · rfl
  · split <;> rfl

/-- What cycle `t` did, by its three cases. -/
theorem trace_cases (t : ℕ) :
    (R.attempt (clock R F L e t) (record R F L e t) = none ∧ ¬ FailsAt R F L e t ∧
        trace R F L e t = ⟨0, false, false, e.rest t⟩ ∧
        (act R L e t (clock R F L e t) (record R F L e t)).2 = (0, record R F L e t)) ∨
    (∃ j, R.attempt (clock R F L e t) (record R F L e t) = some j ∧ e.need t j ≤ L ∧
        ¬ FailsAt R F L e t ∧ trace R F L e t = ⟨0, true, false, e.rest t⟩ ∧
        (act R L e t (clock R F L e t) (record R F L e t)).2 = (e.need t j, R.fresh)) ∨
    (FailsAt R F L e t ∧
        trace R F L e t = ⟨e.spent L t, false, R.tell (R.failed (clock R F L e t)
          (clock R F L e t + e.spent L t) (record R F L e t)), e.rest t⟩ ∧
        (act R L e t (clock R F L e t) (record R F L e t)).2 = (e.spent L t,
          R.failed (clock R F L e t) (clock R F L e t + e.spent L t) (record R F L e t))) := by
  unfold trace FailsAt
  rcases h : R.attempt (clock R F L e t) (record R F L e t) with _ | j
  · left
    simp [act, h]
  · right
    by_cases hj : e.need t j ≤ L
    · left
      exact ⟨j, rfl, hj, by simpa using hj, by simp [act, h, hj], by simp [act, h, hj]⟩
    · right
      exact ⟨⟨j, rfl, not_le.mp hj⟩, by simp [act, h, hj], by simp [act, h, hj]⟩

end Basics

/-! ### A record that is not found again is no record -/

/-- Nothing filed at one cycle is found at a later one: no name comes back, or every cycle shows
a success and a success clears the records. -/
def Forgets (F : Filing) (e : Env) : Prop :=
  Function.Injective F.name ∨ (F.cleared = true ∧ ∀ t, e.rest t = true)

theorem files_fresh (R : Rule σ) (F : Filing) (L : ℕ) (e : Env) (t m : ℕ)
    (h : ∀ s < t, F.name s ≠ m) : (world R F L e t).files m = R.fresh := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [files_succ]
    split_ifs with hc
    · rfl
    · rw [Function.update_of_ne (fun h' => h t (Nat.lt_succ_self t) h'.symm)]
      exact ih fun s hs => h s (Nat.lt_succ_of_lt hs)

/-- **Forgetting.** If nothing filed is found again, every rule, at every cycle, acts on the
record of a piece of work without a failed attempt, whatever went before. -/
theorem record_fresh (R : Rule σ) (F : Filing) (L : ℕ) (e : Env) (h : Forgets F e) (t : ℕ) :
    record R F L e t = R.fresh := by
  rcases h with h | ⟨h, hr⟩
  · exact files_fresh R F L e t _ fun s hs he => (Nat.ne_of_lt hs) (h he)
  · cases t with
    | zero => rfl
    | succ t =>
      show (world R F L e (t + 1)).files _ = _
      rw [files_succ, ite_eq_left ⟨h, hr t⟩]

/-- Pending work without a recorded failure is attempted at once, at level `0`. -/
def Eager (R : Rule σ) : Prop := ∀ now, R.attempt now R.fresh = some 0

/-- **The failure, under exactly these conditions.** Where nothing filed is found again, the
endless loop runs if and only if every first attempt fails, and only after `c` at the earliest,
the rest of every cycle succeeds, and one failure alone is not reported. -/
theorem endless_iff (R : Rule σ) (F : Filing) (L c : ℕ) (e : Env) (hR : Eager R)
    (hF : Forgets F e) (hc : 0 < c) :
    Endless (trace R F L e) c ↔
      (∀ t, L < e.need t 0) ∧ (∀ t, c ≤ e.spent L t) ∧ (∀ t, e.rest t = true) ∧
        ∀ t, R.tell (R.failed (clock R F L e t) (clock R F L e t + e.spent L t) R.fresh) =
          false := by
  have key : ∀ t, trace R F L e t =
      if e.need t 0 ≤ L then ⟨0, true, false, e.rest t⟩
      else ⟨e.spent L t, false, R.tell (R.failed (clock R F L e t)
        (clock R F L e t + e.spent L t) R.fresh), e.rest t⟩ := by
    intro t
    unfold trace act
    rw [record_fresh R F L e hF t]
    simp only [hR (clock R F L e t)]
    split_ifs <;> rfl
  constructor
  · intro h
    have hneed : ∀ t, L < e.need t 0 := fun t => by
      by_contra hle
      have := (h t).1
      rw [key t, ite_eq_left (not_lt.mp hle)] at this
      exact absurd this (not_le.mpr hc)
    refine ⟨hneed, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · have := (h t).1
      rwa [key t, ite_eq_right (not_le.mpr (hneed t))] at this
    · rw [← trace_shown R F L e t]
      exact (h t).2.2.2
    · have := (h t).2.2.1
      rwa [key t, ite_eq_right (not_le.mpr (hneed t))] at this
  · rintro ⟨h1, h2, h3, h4⟩ t
    rw [key t, ite_eq_right (not_le.mpr (h1 t))]
    exact ⟨h2 t, rfl, h4 t, h3 t⟩

/-- In that loop every cycle loses its whole attempt. -/
theorem forgetful_loses (R : Rule σ) (F : Filing) (L : ℕ) (e : Env) (hR : Eager R)
    (hF : Forgets F e) (hneed : ∀ t, L < e.need t 0) (a n : ℕ) :
    lostIn (trace R F L e) a n = ∑ i ∈ range n, e.spent L (a + i) := by
  refine sum_congr rfl fun i _ => ?_
  unfold trace act
  rw [record_fresh R F L e hF]
  simp [hR _, not_le.mpr (hneed (a + i))]

/-! ### Outcomes do not show the loss -/

/-- The outcomes shown by the first `n` cycles. -/
def outcomes (x : Trace) (n : ℕ) : List Bool := (List.range n).map fun t => (x t).shown

/-- **Blindness.** Whoever sees only the outcomes shown cannot tell the endless loop from good
health: a detector that stays quiet on one run stays quiet on every run whose rest succeeds
alike, whatever its attempts need, however its rule decides and however its records are kept. -/
theorem outcomes_blind {τ : Type} (R : Rule σ) (R' : Rule τ) (F F' : Filing) (L L' : ℕ)
    (e e' : Env) (hrest : e.rest = e'.rest) (detector : List Bool → Bool) (n : ℕ) :
    detector (outcomes (trace R F L e) n) = detector (outcomes (trace R' F' L' e') n) := by
  congr 1
  unfold outcomes
  refine List.map_congr_left fun t _ => ?_
  rw [trace_shown, trace_shown, hrest]

/-! ### Losses are bounded per name, so one name bounds them -/

/-- `fails` counts the failed attempts that a record holds. -/
structure Counts (R : Rule σ) (fails : σ → ℕ) : Prop where
  fresh : fails R.fresh = 0
  failed : ∀ b n r, fails (R.failed b n r) = fails r + 1

/-- The `k`-th failed attempt that a record holds is reported, and every later one. -/
def TellsFrom (R : Rule σ) (fails : σ → ℕ) (k : ℕ) : Prop := ∀ r, k ≤ fails r → R.tell r = true

section Names

variable (R : Rule σ) (F : Filing) (L : ℕ) (e : Env)

open Classical in
theorem lost_eq (t : ℕ) :
    (trace R F L e t).lost = if FailsAt R F L e t then e.spent L t else 0 := by
  rcases trace_cases R F L e t with ⟨-, h, h', -⟩ | ⟨j, -, -, h, h', -⟩ | ⟨h, h', -⟩ <;>
    simp [h, h']

open Classical in
/-- The `n` cycles from cycle `a` lose at most `L` for each of their failed attempts, and at least
`c` if none fails before `c`. -/
theorem lostIn_bounds (a n : ℕ) :
    lostIn (trace R F L e) a n ≤ #{i ∈ range n | FailsAt R F L e (a + i)} * L ∧
      ∀ c, (∀ t, c ≤ e.spent L t) →
        #{i ∈ range n | FailsAt R F L e (a + i)} * c ≤ lostIn (trace R F L e) a n := by
  have hsum : lostIn (trace R F L e) a n =
      ∑ i ∈ range n with FailsAt R F L e (a + i), e.spent L (a + i) := by
    unfold lostIn
    simp only [lost_eq]
    rw [← sum_filter]
  rw [hsum]
  exact ⟨sum_le_card_nsmul _ _ _ fun i _ => e.spent_le L _,
    fun c hc => card_nsmul_le_sum _ _ _ fun i _ => hc _⟩

open Classical in
/-- Along cycles without progress the record under a name gains one count for each failed
attempt filed under that name. -/
theorem files_count {fails : σ → ℕ} (hf : Counts R fails) (hF : F.cleared = false)
    (a n m : ℕ) (h : ∀ i < n, (trace R F L e (a + i)).advanced = false) :
    fails ((world R F L e (a + n)).files m) = fails ((world R F L e a).files m) +
      #{i ∈ range n | FailsAt R F L e (a + i) ∧ F.name (a + i) = m} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hn := h n (Nat.lt_succ_self n)
    have hfiles : (world R F L e (a + (n + 1))).files =
        Function.update (world R F L e (a + n)).files (F.name (a + n))
          (act R L e (a + n) (clock R F L e (a + n)) (record R F L e (a + n))).2.2 := by
      rw [← Nat.add_assoc, files_succ, ite_eq_right (by simp [hF])]
    rw [hfiles, range_add_one, filter_insert]
    rcases trace_cases R F L e (a + n) with ⟨-, hfa, -, hact⟩ | ⟨j, -, -, -, htr, -⟩ |
      ⟨hfa, -, hact⟩
    · rw [hact, ite_eq_right (fun h' => hfa h'.1), ← ih']
      congr 1
      exact congrFun (Function.update_eq_self _ _) m
    · rw [htr] at hn
      exact absurd hn (by simp)
    · rw [hact]
      by_cases hm : F.name (a + n) = m
      · subst hm
        rw [Function.update_self, hf.failed, ite_eq_left ⟨hfa, rfl⟩,
          card_insert_of_notMem (by simp)]
        have : fails (record R F L e (a + n)) = _ := ih'
        rw [this]
        omega
      · rw [Function.update_of_ne (Ne.symm hm), ite_eq_right (fun h' => hm h'.2), ih']

open Classical in
/-- Before progress or a report, fewer than `k` failed attempts are filed under any name. -/
theorem quiet_failures_lt {fails : σ → ℕ} (hf : Counts R fails) (hF : F.cleared = false)
    {k : ℕ} (hk : 1 ≤ k) (ht : TellsFrom R fails k) (a n m : ℕ)
    (hq : Quiet (trace R F L e) a n) :
    #{i ∈ range n | FailsAt R F L e (a + i) ∧ F.name (a + i) = m} < k := by
  induction n with
  | zero => simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  | succ n ih =>
    have ih' := ih fun i hi => hq i (Nat.lt_succ_of_lt hi)
    rw [range_add_one, filter_insert]
    split_ifs with hn
    · rw [card_insert_of_notMem (by simp)]
      obtain ⟨hfa, hm⟩ := hn
      have hcount := files_count R F L e hf hF a n m fun i hi =>
        (hq i (Nat.lt_succ_of_lt hi)).1
      have htold := (hq n (Nat.lt_succ_self n)).2
      rcases trace_cases R F L e (a + n) with ⟨-, h', -⟩ | ⟨j, -, -, h', -⟩ | ⟨-, htr, -⟩
      · exact absurd hfa h'
      · exact absurd hfa h'
      · have hrec : fails (record R F L e (a + n)) = fails ((world R F L e (a + n)).files m) := by
          rw [← hm]
          rfl
        have hlt : ¬ k ≤ fails (record R F L e (a + n)) + 1 := fun hle => by
          rw [htr] at htold
          simp [ht _ ((hf.failed _ _ _).symm ▸ hle)] at htold
        omega
    · exact ih'

/-- **Loss per name.** Before progress or a report, the loss is at most `k - 1` failed attempts
for each name under which they were filed. -/
theorem quiet_lost_le_names {fails : σ → ℕ} (hf : Counts R fails) (hF : F.cleared = false)
    {k : ℕ} (hk : 1 ≤ k) (ht : TellsFrom R fails k) (a n : ℕ)
    (hq : Quiet (trace R F L e) a n) :
    lostIn (trace R F L e) a n ≤
      #((range n).image fun i => F.name (a + i)) * ((k - 1) * L) := by
  classical
  refine (lostIn_bounds R F L e a n).1.trans ?_
  rw [← Nat.mul_assoc]
  refine Nat.mul_le_mul_right L ?_
  have h1 : #{i ∈ range n | FailsAt R F L e (a + i)} ≤
      (k - 1) * #(image (fun i => F.name (a + i)) {i ∈ range n | FailsAt R F L e (a + i)}) := by
    refine card_le_mul_card_image _ _ fun m _ => ?_
    rw [filter_filter]
    have := quiet_failures_lt R F L e hf hF hk ht a n m hq
    omega
  refine h1.trans ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (card_le_card (image_subset_image (filter_subset _ _)))

/-- One record is kept for the piece of work: every cycle finds it under the same name, and no
outcome clears it. -/
def Kept (F : Filing) : Prop := F.cleared = false ∧ ∀ s t, F.name s = F.name t

/-- **The repair: a bounded loss.** With one record per piece of work, whose `k`-th failed
attempt is reported, at most `k - 1` failed attempts are lost before progress or a report. -/
theorem kept_quietLossLe {fails : σ → ℕ} (hf : Counts R fails) (hF : Kept F)
    {k : ℕ} (hk : 1 ≤ k) (ht : TellsFrom R fails k) :
    QuietLossLe (trace R F L e) ((k - 1) * L) := by
  intro a n hq
  refine (quiet_lost_le_names R F L e hf hF.1 hk ht a n hq).trans ?_
  have hone : #((range n).image fun i => F.name (a + i)) ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    exact hF.2 _ _
  calc _ ≤ 1 * ((k - 1) * L) := Nat.mul_le_mul_right _ hone
    _ = _ := Nat.one_mul _

/-- **An endless loop needs a supply of new names.** Where the `k`-th failed attempt under a
name is reported and outcomes clear nothing, `n` cycles of an endless loop that loses `c` per
cycle use at least `n * c / ((k - 1) * L)` names. -/
theorem endless_needs_names {fails : σ → ℕ} (hf : Counts R fails) (hF : F.cleared = false)
    {k : ℕ} (hk : 1 ≤ k) (ht : TellsFrom R fails k) {c : ℕ}
    (h : Endless (trace R F L e) c) (n : ℕ) :
    n * c ≤ #((range n).image F.name) * ((k - 1) * L) := by
  have h1 := quiet_lost_le_names R F L e hf hF hk ht 0 n (h.quiet 0 n)
  simp only [Nat.zero_add] at h1
  exact (h.lost_ge 0 n).trans h1

end Names

/-! ### The repaired rule -/

/-- The record of the failed attempts at one piece of work. -/
structure Trouble where
  /-- How many attempts have failed. -/
  fails : ℕ
  /-- When the first of them began. -/
  first : ℕ
  /-- When the latest of them ended. -/
  last : ℕ
  deriving DecidableEq, Repr

/-- The time at which a record allows the next attempt: the wait after a failure is as long
again as the trouble has lasted, and at least `b`. -/
def Trouble.due (b : ℕ) (r : Trouble) : ℕ := r.last + max b (r.last - r.first)

/-- A rule that waits, after a failed attempt, as long again as the trouble has lasted, and at
least `b`. `level` is the level of the next attempt, `tell` what is reported. -/
def paced (b : ℕ) (level : Trouble → ℕ) (tell : Trouble → Bool) : Rule Trouble where
  fresh := ⟨0, 0, 0⟩
  attempt now r := if r.fails = 0 ∨ r.due b ≤ now then some (level r) else none
  failed began now r := ⟨r.fails + 1, if r.fails = 0 then began else r.first, now⟩
  tell := tell

/-- **The repair.** Each attempt is one level higher than the last failed one, comes when the
trouble has lasted twice as long, and the `k`-th failure and every later one is reported. -/
def repaired (b k : ℕ) : Rule Trouble := paced b Trouble.fails fun r => decide (k ≤ r.fails)

theorem paced_attempt (b : ℕ) (level : Trouble → ℕ) (tell : Trouble → Bool) (now : ℕ)
    (r : Trouble) : (paced b level tell).attempt now r =
      if r.fails = 0 ∨ r.due b ≤ now then some (level r) else none := rfl

theorem paced_eager {b : ℕ} {level : Trouble → ℕ} {tell : Trouble → Bool}
    (h : level ⟨0, 0, 0⟩ = 0) : Eager (paced b level tell) := fun now => by simp [paced, h]

theorem paced_counts (b : ℕ) (level : Trouble → ℕ) (tell : Trouble → Bool) :
    Counts (paced b level tell) Trouble.fails := ⟨rfl, fun _ _ _ => rfl⟩

theorem repaired_tells (b k : ℕ) : TellsFrom (repaired b k) Trouble.fails k :=
  fun _ h => decide_eq_true h

theorem record_succ_of_kept (R : Rule σ) {F : Filing} (L : ℕ) (e : Env) (hF : Kept F) (t : ℕ) :
    record R F L e (t + 1) = (act R L e t (clock R F L e t) (record R F L e t)).2.2 := by
  show (world R F L e (t + 1)).files (F.name (t + 1)) = _
  rw [files_succ, ite_eq_right (by simp [hF.1]), hF.2 (t + 1) t, Function.update_self]

theorem clock_mono (R : Rule σ) (F : Filing) (L : ℕ) (e : Env) : Monotone (clock R F L e) :=
  monotone_nat_of_le_succ fun t => by rw [clock_succ]; omega

/-- An attempt takes at most the limit. -/
theorem attempt_le (R : Rule σ) (F : Filing) (L : ℕ) (e : Env) (t : ℕ) :
    (act R L e t (clock R F L e t) (record R F L e t)).2.1 ≤ L := by
  rcases trace_cases R F L e t with ⟨-, -, -, h⟩ | ⟨j, -, hj, -, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
  · exact Nat.zero_le _
  · exact hj
  · exact e.spent_le L t

/-- With one record per piece of work, a stretch without progress adds `m` failed attempts to the
record. It loses at most `L` for each of them, and at least `c` if none fails before `c`. -/
theorem kept_lostIn (R : Rule σ) {F : Filing} (L : ℕ) (e : Env) {fails : σ → ℕ}
    (hf : Counts R fails) (hF : Kept F) (a n : ℕ)
    (h : ∀ i < n, (trace R F L e (a + i)).advanced = false) :
    ∃ m, fails (record R F L e (a + n)) = fails (record R F L e a) + m ∧
      lostIn (trace R F L e) a n ≤ m * L ∧
      ∀ c, (∀ t, c ≤ e.spent L t) → m * c ≤ lostIn (trace R F L e) a n := by
  classical
  have hc := files_count R F L e hf hF.1 a n (F.name a) h
  have hall : {i ∈ range n | FailsAt R F L e (a + i) ∧ F.name (a + i) = F.name a} =
      {i ∈ range n | FailsAt R F L e (a + i)} :=
    filter_congr fun i _ => ⟨fun h => h.1, fun h => ⟨h, hF.2 _ _⟩⟩
  rw [hall] at hc
  have hr : record R F L e (a + n) = (world R F L e (a + n)).files (F.name a) := by
    unfold record
    rw [hF.2 (a + n) a]
  exact ⟨_, by rw [hr, hc]; rfl, lostIn_bounds R F L e a n⟩

section Paced

variable (b : ℕ) (level : Trouble → ℕ) (tell : Trouble → Bool) {F : Filing} (L : ℕ) (e : Env)

/-- What a record says of the clock. It is fresh, or the trouble it tells of began and ended in
the past and has at least doubled with every failure: from `b` on, and from `c` on if no attempt
fails before `c`. -/
theorem paced_record (hF : Kept F) (t : ℕ) :
    record (paced b level tell) F L e t = ⟨0, 0, 0⟩ ∨
      (1 ≤ (record (paced b level tell) F L e t).fails ∧
        (record (paced b level tell) F L e t).first ≤ (record (paced b level tell) F L e t).last ∧
        (record (paced b level tell) F L e t).last ≤ clock (paced b level tell) F L e t ∧
        (2 ≤ (record (paced b level tell) F L e t).fails →
          2 ^ (record (paced b level tell) F L e t).fails * b ≤
            4 * ((record (paced b level tell) F L e t).last -
              (record (paced b level tell) F L e t).first)) ∧
        (∀ c, (∀ s, c ≤ e.spent L s) →
          2 ^ (record (paced b level tell) F L e t).fails * c ≤
            (record (paced b level tell) F L e t).last -
              (record (paced b level tell) F L e t).first + c) ∧
        ∃ s < t, (record (paced b level tell) F L e t).last =
          clock (paced b level tell) F L e s + e.spent L s) := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    have hmono := clock_mono (paced b level tell) F L e (Nat.le_succ t)
    rw [record_succ_of_kept _ L e hF]
    rcases trace_cases (paced b level tell) F L e t with ⟨-, -, -, hact⟩ | ⟨j, -, -, -, -, hact⟩ |
      ⟨hfa, -, hact⟩
    · rw [hact]
      rcases ih with h | ⟨h1, h2, h3, h4, h5, s, hs, h6⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3.trans hmono, h4, h5, s, by omega, h6⟩
    · rw [hact]
      exact Or.inl rfl
    · right
      have hclock := clock_succ (paced b level tell) F L e t
      rw [hact] at hclock ⊢
      simp only at hclock
      obtain ⟨j, hj, -⟩ := hfa
      set r := record (paced b level tell) F L e t with hr
      set c := clock (paced b level tell) F L e t with hc
      set d := e.spent L t with hd
      have hdue : r.fails = 0 ∨ r.due b ≤ c := by
        by_contra hno
        rw [paced_attempt, ite_eq_right hno] at hj
        exact absurd hj (by simp)
      show 1 ≤ r.fails + 1 ∧ (if r.fails = 0 then c else r.first) ≤ c + d ∧
        c + d ≤ clock (paced b level tell) F L e (t + 1) ∧
        (2 ≤ r.fails + 1 → 2 ^ (r.fails + 1) * b ≤
          4 * (c + d - (if r.fails = 0 then c else r.first))) ∧
        (∀ c', (∀ s, c' ≤ e.spent L s) → 2 ^ (r.fails + 1) * c' ≤
          c + d - (if r.fails = 0 then c else r.first) + c') ∧
        ∃ s < t + 1, c + d = clock (paced b level tell) F L e s + e.spent L s
      rcases ih with h | ⟨h1, h2, h3, h4, h5, -⟩
      · have h0 : r.fails = 0 := by rw [h]
        rw [ite_eq_left h0, h0]
        refine ⟨by omega, by omega, by omega, fun h' => absurd h' (by norm_num), fun c' hc' => ?_,
          t, Nat.lt_succ_self t, rfl⟩
        have := hc' t
        simp only [zero_add, pow_one]
        omega
      · have hne : r.fails ≠ 0 := by omega
        rw [ite_eq_right hne]
        have hgap : r.last + max b (r.last - r.first) ≤ c := by
          rcases hdue with h0 | h0
          · exact absurd h0 hne
          · exact h0
        have hb := le_max_left b (r.last - r.first)
        have hl := le_max_right b (r.last - r.first)
        have hpow : ∀ x, 2 ^ (r.fails + 1) * x = 2 * (2 ^ r.fails * x) := fun x => by
          rw [pow_succ]
          ring
        refine ⟨by omega, by omega, by omega, fun _ => ?_, fun c' hc' => ?_,
          t, Nat.lt_succ_self t, rfl⟩
        · rw [hpow]
          rcases Nat.lt_or_ge r.fails 2 with hlt | hge
          · have h' : r.fails = 1 := by omega
            rw [h', pow_one]
            omega
          · have := h4 hge
            omega
        · rw [hpow]
          have h6 := h5 c' hc'
          have h7 := hc' t
          omega

/-- **The loss grows with the logarithm of the time.** A stretch without progress loses at most
`m` limits, where `m` failed attempts in a row take the time that doubling takes: from `b` on, and
from `c` on if no attempt fails before `c`. The environment is arbitrary. -/
theorem paced_lost_log (hF : Kept F) (a n : ℕ)
    (h : ∀ i < n, (trace (paced b level tell) F L e (a + i)).advanced = false) :
    ∃ m, lostIn (trace (paced b level tell) F L e) a n ≤ m * L ∧
      2 ^ m * b ≤ 4 * (clock (paced b level tell) F L e (a + n) + b) ∧
      ∀ c, (∀ t, c ≤ e.spent L t) → 2 ^ m * c ≤ clock (paced b level tell) F L e (a + n) + c := by
  obtain ⟨m, hm, hle, -⟩ := kept_lostIn _ L e (paced_counts b level tell) hF a n h
  refine ⟨(record (paced b level tell) F L e (a + n)).fails,
    hle.trans (Nat.mul_le_mul_right L (by omega)), ?_, fun c hc => ?_⟩
  · rcases paced_record b level tell L e hF (a + n) with h' | ⟨h1, -, h3, h4, -⟩
    · rw [h']
      simp only [pow_zero]
      omega
    · rcases Nat.lt_or_ge (record (paced b level tell) F L e (a + n)).fails 2 with hlt | hge
      · have h' : (record (paced b level tell) F L e (a + n)).fails = 1 := by omega
        rw [h', pow_one]
        omega
      · have := h4 hge
        omega
  · rcases paced_record b level tell L e hF (a + n) with h' | ⟨-, -, h3, -, h5, -⟩
    · rw [h']
      simp
    · have := h5 c hc
      omega

/-- From any cycle the next attempt comes as soon as the record allows it: at the first cycle
to begin after the due time. -/
theorem next_attempt (hF : Kept F) {w : ℕ} (hw : ∀ t, 1 ≤ e.work t ∧ e.work t ≤ w) (s : ℕ) :
    ∃ t, s ≤ t ∧
      record (paced b level tell) F L e t = record (paced b level tell) F L e s ∧
      (paced b level tell).attempt (clock (paced b level tell) F L e t)
        (record (paced b level tell) F L e t) =
          some (level (record (paced b level tell) F L e s)) ∧
      clock (paced b level tell) F L e t ≤ max (clock (paced b level tell) F L e s)
        ((record (paced b level tell) F L e s).due b + w) := by
  obtain ⟨m, hm⟩ : ∃ m, (record (paced b level tell) F L e s).due b -
      clock (paced b level tell) F L e s ≤ m := ⟨_, le_rfl⟩
  induction m generalizing s with
  | zero =>
    refine ⟨s, le_rfl, rfl, ?_, le_max_left _ _⟩
    rw [paced_attempt, ite_eq_left (Or.inr (by omega))]
  | succ m ih =>
    by_cases hdue : (record (paced b level tell) F L e s).fails = 0 ∨
        (record (paced b level tell) F L e s).due b ≤ clock (paced b level tell) F L e s
    · exact ⟨s, le_rfl, rfl, by rw [paced_attempt, ite_eq_left hdue], le_max_left _ _⟩
    · have hnone : (paced b level tell).attempt (clock (paced b level tell) F L e s)
          (record (paced b level tell) F L e s) = none := by rw [paced_attempt, ite_eq_right hdue]
      have hrec : record (paced b level tell) F L e (s + 1) =
          record (paced b level tell) F L e s := by
        rw [record_succ_of_kept _ L e hF]
        simp [act, hnone]
      have hclock : clock (paced b level tell) F L e (s + 1) =
          clock (paced b level tell) F L e s + e.work s := by
        rw [clock_succ]
        simp [act, hnone]
      obtain ⟨h1, h2⟩ := hw s
      push Not at hdue
      obtain ⟨t, ht1, ht2, ht3, ht4⟩ := ih (s + 1) (by rw [hrec, hclock]; omega)
      rw [hrec] at ht2 ht3 ht4
      refine ⟨t, by omega, ht2, ht3, ht4.trans ?_⟩
      rw [hclock]
      exact max_le ((by omega : _ ≤ (record (paced b level tell) F L e s).due b + w).trans
        (le_max_right _ _)) (le_max_right _ _)

theorem le_clock (R : Rule σ) (hw : ∀ t, 1 ≤ e.work t) (t : ℕ) : t ≤ clock R F L e t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have := hw t
    rw [clock_succ]
    omega

/-- **The wait costs no more than the outage.** If every attempt that begins at time `τ` or
later succeeds, one does by time `2 * (τ + L) + b + w`, where the rest of a cycle takes between
`1` and `w`. -/
theorem paced_recovers (hF : Kept F) {w τ : ℕ} (hw : ∀ t, 1 ≤ e.work t ∧ e.work t ≤ w)
    (hτ : ∀ t j, τ ≤ clock (paced b level tell) F L e t → e.need t j ≤ L) :
    ∃ t, (trace (paced b level tell) F L e t).advanced = true ∧
      clock (paced b level tell) F L e t ≤ 2 * (τ + L) + b + w := by
  classical
  have hex : ∃ t, τ ≤ clock (paced b level tell) F L e t :=
    ⟨τ, le_clock L e _ (fun t => (hw t).1) τ⟩
  obtain ⟨t₀, ht₀, hmin⟩ : ∃ t₀, τ ≤ clock (paced b level tell) F L e t₀ ∧
      ∀ s < t₀, clock (paced b level tell) F L e s < τ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => not_le.mp (Nat.find_min hex hs)⟩
  have hclock : clock (paced b level tell) F L e t₀ ≤ τ + L + w := by
    cases t₀ with
    | zero => simp
    | succ s =>
      have h1 := hmin s (Nat.lt_succ_self s)
      have h2 := attempt_le (paced b level tell) F L e s
      have h3 := (hw s).2
      rw [clock_succ]
      omega
  have hdue : (record (paced b level tell) F L e t₀).due b ≤ 2 * (τ + L) + b := by
    rcases paced_record b level tell L e hF t₀ with h | ⟨-, -, -, -, -, s, hs, h⟩
    · rw [h]
      simp [Trouble.due]
    · have := hmin s hs
      have := e.spent_le L s
      unfold Trouble.due
      omega
  obtain ⟨t, ht1, -, ht3, ht4⟩ := next_attempt b level tell L e hF hw t₀
  refine ⟨t, ?_, ht4.trans (max_le (by omega) (by omega))⟩
  have hneed := hτ t (level (record (paced b level tell) F L e t₀))
    (ht₀.trans (clock_mono _ F L e ht1))
  rcases trace_cases (paced b level tell) F L e t with ⟨h, -⟩ | ⟨j, -, -, -, h, -⟩ |
    ⟨⟨j, h, hj⟩, -⟩
  · rw [h] at ht3
    exact absurd ht3 (by simp)
  · rw [h]
  · rw [h] at ht3
    obtain rfl : j = _ := Option.some.inj ht3
    exact absurd hneed (not_le.mpr hj)

/-- While the work does not advance, failed attempts keep coming: the record passes every
count. -/
theorem fails_grow (hF : Kept F) {w : ℕ} (hw : ∀ t, 1 ≤ e.work t ∧ e.work t ≤ w)
    (h : ∀ t, (trace (paced b level tell) F L e t).advanced = false) (m : ℕ) :
    ∃ t, m ≤ (record (paced b level tell) F L e t).fails := by
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, -, ht2, ht3, -⟩ := next_attempt b level tell L e hF hw s
    rcases trace_cases (paced b level tell) F L e t with ⟨h', -⟩ | ⟨j, -, -, -, h', -⟩ |
      ⟨-, -, hact⟩
    · rw [h'] at ht3
      exact absurd ht3 (by simp)
    · have := h t
      rw [h'] at this
      exact absurd this (by simp)
    · refine ⟨t + 1, ?_⟩
      rw [record_succ_of_kept _ L e hF, hact, ht2]
      exact Nat.succ_le_succ hs

end Paced

section Repair

variable (b k : ℕ) {F : Filing} (L : ℕ) (e : Env)

/-- **Bounded loss.** The repair loses at most `k - 1` limits before progress or a report. -/
theorem repaired_quietLossLe (hF : Kept F) (hk : 1 ≤ k) :
    QuietLossLe (trace (repaired b k) F L e) ((k - 1) * L) :=
  kept_quietLossLe _ F L e (paced_counts _ _ _) hF hk (repaired_tells b k)

/-- If attempts at level `J` or higher pass, the record never holds more than `J` failures. -/
theorem repaired_fails_le (hF : Kept F) {J : ℕ} (hJ : ∀ t j, J ≤ j → e.need t j ≤ L) (t : ℕ) :
    (record (repaired b k) F L e t).fails ≤ J := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [record_succ_of_kept _ L e hF]
    rcases trace_cases (repaired b k) F L e t with ⟨-, -, -, hact⟩ | ⟨j, -, -, -, -, hact⟩ |
      ⟨⟨j, hj, hneed⟩, -, hact⟩ <;> rw [hact]
    · exact ih
    · exact Nat.zero_le _
    · have hj' : j = (record (repaired b k) F L e t).fails := by
        unfold repaired at hj ⊢
        rw [paced_attempt] at hj
        split_ifs at hj
        exact (Option.some.inj hj).symm
      have : ¬ J ≤ (record (repaired b k) F L e t).fails := fun h =>
        absurd (hJ t j (hj' ▸ h)) (not_le.mpr hneed)
      show (record (repaired b k) F L e t).fails + 1 ≤ J
      omega

/-- If attempts at level `J` or higher pass within the limit, at most `J` limits are lost before
the work advances, whether or not anyone reads a report. -/
theorem repaired_advances_loss (hF : Kept F) {J : ℕ} (hJ : ∀ t j, J ≤ j → e.need t j ≤ L)
    (a n : ℕ) (h : ∀ i < n, (trace (repaired b k) F L e (a + i)).advanced = false) :
    lostIn (trace (repaired b k) F L e) a n ≤ J * L := by
  obtain ⟨m, hm, hle, -⟩ := kept_lostIn (repaired b k) L e (paced_counts _ _ _) hF a n h
  have := repaired_fails_le b k L e hF hJ (a + n)
  exact hle.trans (Nat.mul_le_mul_right L (by omega))

/-- **Progress without help.** If attempts at level `J` or higher pass within the limit, the
work advances. -/
theorem repaired_advances (hF : Kept F) {w : ℕ} (hw : ∀ t, 1 ≤ e.work t ∧ e.work t ≤ w) {J : ℕ}
    (hJ : ∀ t j, J ≤ j → e.need t j ≤ L) :
    ∃ t, (trace (repaired b k) F L e t).advanced = true := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht⟩ := fails_grow b Trouble.fails _ L e hF hw
    (fun t => Bool.eq_false_iff.mpr (hno t)) (J + 1)
  exact absurd (repaired_fails_le b k L e hF hJ t) (by unfold repaired; omega)

/-- **Progress ends the trouble.** After a cycle that advances the work the next one makes an
attempt at once, at level `0`. -/
theorem repaired_after_progress (hF : Kept F) (t : ℕ)
    (h : (trace (repaired b k) F L e t).advanced = true) :
    (repaired b k).attempt (clock (repaired b k) F L e (t + 1))
      (record (repaired b k) F L e (t + 1)) = some 0 := by
  have hrec : record (repaired b k) F L e (t + 1) = (repaired b k).fresh := by
    rw [record_succ_of_kept _ L e hF]
    rcases trace_cases (repaired b k) F L e t with ⟨-, -, h', -⟩ | ⟨j, -, -, -, -, hact⟩ |
      ⟨-, h', -⟩
    · rw [h'] at h
      exact absurd h (by simp)
    · rw [hact]
    · rw [h'] at h
      exact absurd h (by simp)
  rw [hrec]
  exact paced_eager rfl _

/-- **The report comes early.** If no attempt succeeds, the second failure is reported, and that
attempt began by time `L + max b L + w`: by `2 * L + w`, if the floor is below the limit. -/
theorem repaired_tells_by (hF : Kept F) {w : ℕ} (hw : ∀ t, 1 ≤ e.work t ∧ e.work t ≤ w)
    (hneed : ∀ t j, L < e.need t j) :
    ∃ t, (trace (repaired b 2) F L e t).told = true ∧
      clock (repaired b 2) F L e t ≤ L + max b L + w := by
  have hfirst : record (repaired b 2) F L e 1 = ⟨1, 0, e.spent L 0⟩ := by
    rw [record_succ_of_kept _ L e hF]
    simp [act, repaired, paced, not_le.mpr (hneed 0 0)]
  have hclock : clock (repaired b 2) F L e 1 = e.spent L 0 + e.work 0 := by
    rw [clock_succ]
    simp [act, repaired, paced, not_le.mpr (hneed 0 0)]
  obtain ⟨t, -, ht2, ht3, ht4⟩ := next_attempt b Trouble.fails _ L e hF hw 1
  change record (repaired b 2) F L e t = record (repaired b 2) F L e 1 at ht2
  change (repaired b 2).attempt _ (record (repaired b 2) F L e t) = _ at ht3
  change clock (repaired b 2) F L e t ≤
    max (clock (repaired b 2) F L e 1) ((record (repaired b 2) F L e 1).due b + w) at ht4
  refine ⟨t, ?_, ?_⟩
  · rcases trace_cases (repaired b 2) F L e t with ⟨h, -⟩ | ⟨j, -, hj, -⟩ | ⟨-, h, -⟩
    · change (repaired b 2).attempt (clock (repaired b 2) F L e t) _ = _ at ht3
      rw [h] at ht3
      exact absurd ht3 (by simp)
    · exact absurd hj (not_le.mpr (hneed t j))
    · rw [h, ht2, hfirst]
      rfl
  · rw [hfirst, hclock] at ht4
    have h1 := (hw 0).2
    have h2 := e.spent_le L 0
    refine ht4.trans (max_le (by omega) ?_)
    show e.spent L 0 + max b (e.spent L 0 - 0) + w ≤ L + max b L + w
    omega

open Classical in
/-- The failed attempts of a stretch without progress are made at the levels `0, 1, 2, …`, each
once: if an attempt at level `j` sends `size j`, the first `n` cycles send the sum of these. -/
theorem repaired_sent (hF : Kept F) (size : ℕ → ℕ) (n : ℕ)
    (h : ∀ t < n, (trace (repaired b k) F L e t).advanced = false) :
    ∑ t ∈ range n with FailsAt (repaired b k) F L e t,
        size (record (repaired b k) F L e t).fails =
      ∑ j ∈ range (record (repaired b k) F L e n).fails, size j := by
  induction n with
  | zero =>
    rw [range_zero, filter_empty, sum_empty]
    rfl
  | succ n ih =>
    have ih' := ih fun t ht => h t (Nat.lt_succ_of_lt ht)
    have hn := h n (Nat.lt_succ_self n)
    rw [record_succ_of_kept _ L e hF, range_add_one, filter_insert]
    rcases trace_cases (repaired b k) F L e n with ⟨-, hfa, -, hact⟩ | ⟨j, -, -, -, htr, -⟩ |
      ⟨hfa, -, hact⟩
    · rw [hact, ite_eq_right hfa, ih']
    · rw [htr] at hn
      exact absurd hn (by simp)
    · rw [hact, ite_eq_left hfa, sum_insert (by simp), ih']
      show _ = ∑ j ∈ range ((record (repaired b k) F L e n).fails + 1), size j
      rw [sum_range_succ, Nat.add_comm]

open Classical in
/-- **Halving bounds what is sent.** If each level halves the batch of the one before, the failed
attempts of a stretch without progress send at most twice the first batch `B`, however many they
are. -/
theorem repaired_sent_le (hF : Kept F) (B n : ℕ)
    (h : ∀ t < n, (trace (repaired b k) F L e t).advanced = false) :
    ∑ t ∈ range n with FailsAt (repaired b k) F L e t,
      B / 2 ^ (record (repaired b k) F L e t).fails ≤ 2 * B := by
  rw [repaired_sent b k L e hF (fun j => B / 2 ^ j) n h]
  calc _ ≤ B * 2 / (2 - 1) := Nat.geom_sum_le le_rfl B _
    _ = 2 * B := by omega

end Repair

/-! ### Nothing changes while healthy -/

/-- Until an attempt fails, every rule that attempts pending work at once runs alike, however
its records are kept: nothing is filed, and the clock shows only the work done. -/
theorem healthy_world (R : Rule σ) (F : Filing) (L : ℕ) (e : Env) (hR : Eager R) (N : ℕ)
    (h : ∀ t < N, e.need t 0 ≤ L) (t : ℕ) (ht : t ≤ N) :
    (world R F L e t).files = (fun _ => R.fresh) ∧
      clock R F L e t = ∑ s ∈ range t, (e.need s 0 + e.work s) := by
  induction t with
  | zero => exact ⟨rfl, by simp⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hrec : record R F L e t = R.fresh := congrFun ih1 _
    have hact : act R L e t (clock R F L e t) (record R F L e t) =
        (⟨0, true, false, e.rest t⟩, e.need t 0, R.fresh) := by
      rw [hrec]
      simp [act, hR (clock R F L e t), h t (by omega)]
    constructor
    · rw [files_succ, hact, ih1]
      split_ifs
      · rfl
      · exact Function.update_eq_self _ _
    · rw [clock_succ, hact, ih2, sum_range_succ]
      ring

/-- **No cost when healthy.** While no attempt fails, the repair and any other rule that attempts
pending work at once do the same at the same times, and lose nothing. -/
theorem healthy_same (b k : ℕ) (R : Rule σ) (F F' : Filing) (L : ℕ) (e : Env) (hR : Eager R)
    (N : ℕ) (h : ∀ t < N, e.need t 0 ≤ L) (t : ℕ) (ht : t < N) :
    trace (repaired b k) F L e t = trace R F' L e t ∧
      trace R F' L e t = ⟨0, true, false, e.rest t⟩ ∧
      clock (repaired b k) F L e t = clock R F' L e t := by
  have key : ∀ {τ : Type} (R : Rule τ) (F : Filing), Eager R →
      trace R F L e t = ⟨0, true, false, e.rest t⟩ := fun R F hR => by
    have hrec : record R F L e t = R.fresh :=
      congrFun (healthy_world R F L e hR N h t ht.le).1 _
    unfold trace
    rw [hrec]
    simp [act, hR (clock R F L e t), h t ht]
  have hk : Eager (repaired b k) := paced_eager rfl
  exact ⟨(key _ _ hk).trans (key _ _ hR).symm, key _ _ hR,
    (healthy_world _ F L e hk N h t ht.le).2.trans (healthy_world R F' L e hR N h t ht.le).2.symm⟩

/-- A name not used before finds no trouble, so the first cycle under it makes an attempt at
once: a deliberate change of the name, as for another provider, never waits for an old one. -/
theorem new_name_attempts (R : Rule σ) (F : Filing) (L : ℕ) (e : Env) (hR : Eager R) (t : ℕ)
    (h : ∀ s < t, F.name s ≠ F.name t) :
    R.attempt (clock R F L e t) (record R F L e t) = some 0 := by
  have : record R F L e t = R.fresh := files_fresh R F L e t _ h
  rw [this]
  exact hR _

/-! ### What each property prevents -/

/-- **Without the record.** The same repaired rule loops for ever, silently, when nothing filed
is found again and one failure alone is not news. -/
theorem without_record (b k : ℕ) (hk : 2 ≤ k) (F : Filing) (L c : ℕ) (hc : 0 < c) (e : Env)
    (hF : Forgets F e) (hneed : ∀ t, L < e.need t 0) (hspent : ∀ t, c ≤ e.spent L t)
    (hrest : ∀ t, e.rest t = true) : Endless (trace (repaired b k) F L e) c :=
  (endless_iff _ F L c e (paced_eager rfl) hF hc).mpr
    ⟨hneed, hspent, hrest, fun t => decide_eq_false (by
      show ¬ k ≤ 0 + 1
      omega)⟩

/-- **Without the report.** The losses pass every bound and nobody is told. -/
theorem without_report (b : ℕ) {F : Filing} (hF : Kept F) (L c : ℕ) (hc : 0 < c) (e : Env)
    {w : ℕ} (hw : ∀ t, 1 ≤ e.work t ∧ e.work t ≤ w) (hneed : ∀ t j, L < e.need t j)
    (hspent : ∀ t, c ≤ e.spent L t) :
    (∀ t, (trace (paced b Trouble.fails fun _ => false) F L e t).advanced = false) ∧
      Untold (trace (paced b Trouble.fails fun _ => false) F L e) := by
  have hadv : ∀ t, (trace (paced b Trouble.fails fun _ => false) F L e t).advanced = false := by
    intro t
    rcases trace_cases (paced b Trouble.fails fun _ => false) F L e t with
      ⟨-, -, h, -⟩ | ⟨j, -, hj, -⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact absurd hj (not_le.mpr (hneed t j))
    · rw [h]
  refine ⟨hadv, fun t => ?_, fun B => ?_⟩
  · rcases trace_cases (paced b Trouble.fails fun _ => false) F L e t with
      ⟨-, -, h, -⟩ | ⟨j, -, -, -, h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    rfl
  · obtain ⟨t, ht⟩ := fails_grow b Trouble.fails _ L e hF hw hadv (B + 1)
    refine ⟨t, ?_⟩
    obtain ⟨m, hm, -, hle⟩ := kept_lostIn _ L e (paced_counts b Trouble.fails fun _ => false) hF
      0 t fun i _ => hadv _
    have h3 : (paced b Trouble.fails fun _ => false).fresh.fails = 0 := rfl
    rw [Nat.zero_add, record_zero, h3] at hm
    have h4 := hle c hspent
    have h5 : (B + 1) * c ≤ m * c := Nat.mul_le_mul_right c (by omega)
    have h6 : B + 1 ≤ (B + 1) * c := Nat.le_mul_of_pos_right _ hc
    omega

/-- The repair without its wait: the next attempt comes at once. -/
def hasty (b k : ℕ) : Rule Trouble := { repaired b k with attempt := fun _ r => some r.fails }

/-- **Without the wait.** Even with the record and the report, every cycle loses a whole attempt
for as long as attempts fail, and not a logarithm of the time (`paced_lost_log`). -/
theorem without_wait (b k : ℕ) (F : Filing) (L : ℕ) (e : Env) (hneed : ∀ t j, L < e.need t j)
    (n : ℕ) : (∀ t, (trace (hasty b k) F L e t).advanced = false) ∧
      lostIn (trace (hasty b k) F L e) 0 n = ∑ t ∈ range n, e.spent L t ∧
      clock (hasty b k) F L e n = ∑ t ∈ range n, (e.spent L t + e.work t) := by
  have hact : ∀ t, ((trace (hasty b k) F L e t).lost = e.spent L t) ∧
      (trace (hasty b k) F L e t).advanced = false ∧
      (act (hasty b k) L e t (clock (hasty b k) F L e t) (record (hasty b k) F L e t)).2.1 =
        e.spent L t := by
    intro t
    rcases trace_cases (hasty b k) F L e t with ⟨h, -⟩ | ⟨j, -, hj, -⟩ | ⟨-, h, h'⟩
    · exact absurd h (by simp [hasty])
    · exact absurd hj (not_le.mpr (hneed t j))
    · rw [h, h']
      exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun t => (hact t).2.1, ?_, ?_⟩
  · exact sum_congr rfl fun t _ => by rw [Nat.zero_add, (hact t).1]
  · induction n with
    | zero => simp
    | succ n ih => rw [clock_succ, (hact n).2.2, ih, sum_range_succ, Nat.add_assoc]

/-- **Without a change.** If attempts pass at level `1` but not at level `0`, repeating level `0`
never advances the work, whatever is kept, reported or waited for; the repair advances it. -/
theorem without_change (b k : ℕ) (tell : Trouble → Bool) {F : Filing} (hF : Kept F) (L : ℕ)
    (e : Env) {w : ℕ} (hw : ∀ t, 1 ≤ e.work t ∧ e.work t ≤ w) (h0 : ∀ t, L < e.need t 0)
    (h1 : ∀ t j, 1 ≤ j → e.need t j ≤ L) :
    (∀ t, (trace (paced b (fun _ => 0) tell) F L e t).advanced = false) ∧
      ∃ t, (trace (repaired b k) F L e t).advanced = true := by
  refine ⟨fun t => ?_, repaired_advances b k L e hF hw h1⟩
  rcases trace_cases (paced b (fun _ => 0) tell) F L e t with
    ⟨-, -, h, -⟩ | ⟨j, h, hj, -⟩ | ⟨-, h, -⟩
  · rw [h]
  · rw [paced_attempt] at h
    split_ifs at h
    obtain rfl : 0 = j := Option.some.inj h
    exact absurd hj (not_le.mpr (h0 t))
  · rw [h]

/-- The repair that gives up after its first failure. -/
def once (b k : ℕ) : Rule Trouble :=
  { repaired b k with attempt := fun _ r => if r.fails = 0 then some 0 else none }

/-- **Without another attempt.** A record that rules out every further attempt loses one attempt
and never finishes, although every later one might pass. -/
theorem without_retry (b k : ℕ) {F : Filing} (hF : Kept F) (L : ℕ) (e : Env)
    (h0 : L < e.need 0 0) (t : ℕ) : (trace (once b k) F L e t).advanced = false := by
  have hrec : ∀ t, (record (once b k) F L e (t + 1)).fails ≠ 0 := by
    intro t
    induction t with
    | zero =>
      rw [record_succ_of_kept _ L e hF]
      simp [act, once, repaired, paced, not_le.mpr h0]
    | succ t ih =>
      rw [record_succ_of_kept _ L e hF]
      have : (once b k).attempt (clock (once b k) F L e (t + 1))
          (record (once b k) F L e (t + 1)) = none := by
        show (if _ then _ else _) = _
        rw [ite_eq_right ih]
      simpa [act, this] using ih
  rcases trace_cases (once b k) F L e t with ⟨-, -, h, -⟩ | ⟨j, h, hj, -⟩ | ⟨-, h, -⟩
  · rw [h]
  · cases t with
    | zero =>
      obtain rfl : 0 = j := Option.some.inj h
      exact absurd hj (not_le.mpr h0)
    | succ t =>
      have : (once b k).attempt (clock (once b k) F L e (t + 1))
          (record (once b k) F L e (t + 1)) = none := by
        show (if _ then _ else _) = _
        rw [ite_eq_right (hrec t)]
      rw [this] at h
      exact absurd h (by simp)
  · rw [h]

/-- A rule that attempts in every cycle at level `0` and reports from the `k`-th failure. -/
def insistent (k : ℕ) : Rule ℕ where
  fresh := 0
  attempt _ _ := some 0
  failed _ _ r := r + 1
  tell r := decide (k ≤ r)

/-- The bound `(k - 1) * L` of `kept_quietLossLe` is attained, where attempts last to the limit. -/
theorem kept_bound_attained (k : ℕ) {F : Filing} (hF : Kept F) (L : ℕ) (e : Env)
    (hneed : ∀ t, L < e.need t 0) (hspent : ∀ t, e.spent L t = L) :
    Quiet (trace (insistent k) F L e) 0 (k - 1) ∧
      lostIn (trace (insistent k) F L e) 0 (k - 1) = (k - 1) * L := by
  have hrec : ∀ t, record (insistent k) F L e t = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [record_succ_of_kept _ L e hF, ih]
      simp [act, insistent, not_le.mpr (hneed t)]
  have htr : ∀ t, trace (insistent k) F L e t =
      ⟨L, false, decide (k ≤ t + 1), e.rest t⟩ := by
    intro t
    unfold trace
    rw [hrec]
    simp [act, insistent, not_le.mpr (hneed t), hspent t]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [Nat.zero_add, htr]
    exact ⟨rfl, decide_eq_false (by omega)⟩
  · unfold lostIn
    simp [htr]

/-! ### What a cure owes, and that no property of the repair is spare -/

/-- What a retry rule with its records owes in every environment whose cycles take between `1`
and `w` beside their attempts. -/
structure Cures (R : Rule σ) (F : Filing) (L b k w : ℕ) : Prop where
  /-- Fewer than `k` limits are lost before progress or a report. -/
  quiet : ∀ e : Env, (∀ t, 1 ≤ e.work t ∧ e.work t ≤ w) →
    QuietLossLe (trace R F L e) ((k - 1) * L)
  /-- Without progress, `m` limits are lost only in the time that doubling `m` times takes: from
  `b` on, and from `c` on if no attempt fails before `c`. -/
  rate : ∀ e : Env, (∀ t, 1 ≤ e.work t ∧ e.work t ≤ w) → ∀ n,
    (∀ t < n, (trace R F L e t).advanced = false) →
      ∃ m, lostIn (trace R F L e) 0 n ≤ m * L ∧ 2 ^ m * b ≤ 4 * (clock R F L e n + b) ∧
        ∀ c, (∀ t, c ≤ e.spent L t) → 2 ^ m * c ≤ clock R F L e n + c
  /-- Work that passes at some level advances. -/
  finish : ∀ e : Env, (∀ t, 1 ≤ e.work t ∧ e.work t ≤ w) → ∀ J,
    (∀ t j, J ≤ j → e.need t j ≤ L) → ∃ t, (trace R F L e t).advanced = true

/-- **The repair is a cure.** -/
theorem repaired_cures {F : Filing} (hF : Kept F) (L b w : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Cures (repaired b k) F L b k w where
  quiet e _ := repaired_quietLossLe b k L e hF hk
  rate e _ n h := by
    have := paced_lost_log b Trouble.fails (fun r => decide (k ≤ r.fails)) L e hF 0 n
      fun i hi => by
        rw [Nat.zero_add]
        exact h i hi
    rwa [Nat.zero_add] at this
  finish e hw _ hJ := repaired_advances b k L e hF hw hJ

/-- The environment in which every attempt lasts to the limit and fails, everything else succeeds,
and a cycle takes `1` beside its attempt. -/
def hopeless (L : ℕ) : Env := ⟨fun _ _ => L + 1, fun _ => L, fun _ => 1, fun _ => true⟩

/-- The environment in which an attempt passes at level `1` or higher, and not at level `0`. -/
def halved (L : ℕ) : Env :=
  ⟨fun _ j => if j = 0 then L + 1 else L, fun _ => L, fun _ => 1, fun _ => true⟩

/-- **No property is spare.** With one kept record the repair is a cure. Take away the kept name,
the report, the wait, the change of level or the further attempts, and leave the rest, and it is
none. -/
theorem each_is_needed {F F' : Filing} (hF : Kept F) (hF' : Function.Injective F'.name)
    {L b k w : ℕ} (hL : 0 < L) (hk : 2 ≤ k) (hw : 1 ≤ w) :
    Cures (repaired b k) F L b k w ∧
      ¬ Cures (repaired b k) F' L b k w ∧
      ¬ Cures (paced b Trouble.fails fun _ => false) F L b k w ∧
      ¬ Cures (hasty b k) F L b k w ∧
      ¬ Cures (paced b (fun _ => 0) fun r => decide (k ≤ r.fails)) F L b k w ∧
      ¬ Cures (once b k) F L b k w := by
  have hwork : ∀ t, 1 ≤ (hopeless L).work t ∧ (hopeless L).work t ≤ w := fun _ => ⟨le_rfl, hw⟩
  have hneed : ∀ t j, L < (hopeless L).need t j := fun _ _ => Nat.lt_succ_self L
  have hspent : ∀ t, (hopeless L).spent L t = L := fun _ => min_self L
  have hpass : ∀ t j, 1 ≤ j → (halved L).need t j ≤ L := fun t j hj => by
    simp [halved, Nat.one_le_iff_ne_zero.mp hj]
  refine ⟨repaired_cures hF L b w (by omega), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · exact (without_record b k hk F' L L hL (hopeless L) (Or.inl hF') (fun t => hneed t 0)
      (fun t => (hspent t).ge) fun _ => rfl).not_quietLossLe hL _ (h.quiet _ hwork)
  · obtain ⟨hadv, hu⟩ := without_report b hF L L hL (hopeless L) hwork hneed
      fun t => (hspent t).ge
    obtain ⟨n, hn⟩ := hu.2 ((k - 1) * L)
    exact absurd (h.quiet _ hwork 0 n fun i _ => ⟨hadv _, hu.1 _⟩) (not_le.mpr hn)
  · obtain ⟨h0, h1, h2⟩ := without_wait b k F L (hopeless L) hneed 5
    obtain ⟨m, hm1, -, hm2⟩ := h.rate _ hwork 5 fun t _ => h0 t
    have hm3 := hm2 L fun t => (hspent t).ge
    simp only [hspent, sum_const, card_range, smul_eq_mul] at h1
    rw [h1] at hm1
    have h5 : 5 ≤ m := Nat.le_of_mul_le_mul_right hm1 hL
    have hpow := Nat.mul_le_mul_right L (Nat.pow_le_pow_right (n := 2) (by norm_num) h5)
    have hsum : ∑ t ∈ range 5, ((hopeless L).spent L t + (hopeless L).work t) = 5 * (L + 1) := by
      simp only [hspent]
      simp [hopeless]
    rw [h2, hsum] at hm3
    omega
  · obtain ⟨t, ht⟩ := h.finish (halved L) (fun _ => ⟨le_rfl, hw⟩) 1 hpass
    have := (without_change b k (fun r => decide (k ≤ r.fails)) hF L (halved L) (w := w)
      (fun _ => ⟨le_rfl, hw⟩) (fun t => by simp [halved]) hpass).1 t
    rw [this] at ht
    exact absurd ht (by simp)
  · obtain ⟨t, ht⟩ := h.finish (halved L) (fun _ => ⟨le_rfl, hw⟩) 1 hpass
    rw [without_retry b k hF L (halved L) (by simp [halved]) t] at ht
    exact absurd ht (by simp)

/-! ### A longer limit moves the failure, it does not remove it -/

/-- Where nothing filed is found again and attempts last to the limit, a limit `L` ends the endless
loop only if some first attempt needs at most `L`. If none does, each cycle loses the whole longer
limit. -/
theorem longer_limit (R : Rule σ) (F : Filing) (L : ℕ) (hL : 0 < L) (e : Env) (hR : Eager R)
    (hF : Forgets F e) (hrest : ∀ t, e.rest t = true) (hlast : ∀ t, L ≤ e.refused t)
    (hone : ∀ b n, R.tell (R.failed b n R.fresh) = false) :
    Endless (trace R F L e) L ↔ ∀ t, L < e.need t 0 := by
  rw [endless_iff R F L L e hR hF hL]
  exact ⟨fun h => h.1, fun h => ⟨h, fun t => le_min (hlast t) le_rfl, hrest, fun t => hone _ _⟩⟩

/-! ### The price of going on without it: a prefix is reused only if its start is kept -/

section Prefix

variable {α : Type} [DecidableEq α]

/-- How many leading blocks of a prompt are read back from a cache of prefixes after the prompt
before it. -/
def reused : List α → List α → ℕ
  | a :: x, b :: y => if a = b then reused x y + 1 else 0
  | _, _ => 0

/-- The records `s, …, e - 1` of a log, as one prompt shows them. -/
def window (log : ℕ → α) (s e : ℕ) : List α := (List.range' s (e - s)).map log

theorem reused_append (x y : List α) : reused x (x ++ y) = x.length := by
  induction x with
  | nil => simp [reused]
  | cons a x ih => simp [reused, ih]

omit [DecidableEq α] in
theorem window_append (log : ℕ → α) {s e e' : ℕ} (h : s ≤ e) (h' : e ≤ e') :
    window log s e ++ window log e e' = window log s e' := by
  unfold window
  rw [← List.map_append]
  congr 1
  have : List.range' s (e - s) ++ List.range' (s + (e - s)) (e' - e) =
      List.range' s (e - s + (e' - e)) := List.range'_append_1
  rw [show s + (e - s) = e by omega, show e - s + (e' - e) = e' - s by omega] at this
  exact this

/-- A window that keeps its start while the log grows is reused whole. -/
theorem reused_kept (log : ℕ → α) {s e e' : ℕ} (h : s ≤ e) (h' : e ≤ e') :
    reused (window log s e) (window log s e') = e - s := by
  rw [← window_append log h h', reused_append]
  simp [window]

/-- A window whose start has moved reuses nothing, however much the two windows share. -/
theorem reused_moved (log : ℕ → α) (hlog : Function.Injective log) {s s' : ℕ} (h : s ≠ s')
    (e e' : ℕ) : reused (window log s e) (window log s' e') = 0 := by
  unfold window
  rcases h1 : e - s with _ | m
  · simp [reused]
  · rcases h2 : e' - s' with _ | m'
    · simp [reused]
    · simp [List.range'_succ, reused, hlog.ne h]

/-- The blocks that cycle `t + 1` pays for afresh, with windows from `s t` to `e t`. -/
def paid (log : ℕ → α) (s e : ℕ → ℕ) (t : ℕ) : ℕ :=
  e (t + 1) - s (t + 1) - reused (window log (s t) (e t)) (window log (s (t + 1)) (e (t + 1)))

/-- **A kept cut pays once.** With a fixed start, `n` further cycles pay only for what the log
has grown. -/
theorem kept_cut_pays (log : ℕ → α) (s : ℕ) (e : ℕ → ℕ) (he : Monotone e) (hs : s ≤ e 0)
    (n : ℕ) : ∑ t ∈ range n, paid log (fun _ => s) e t = e n - e 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := he (Nat.zero_le n)
    have h1 := he (Nat.le_succ n)
    simp only [Nat.succ_eq_add_one] at h1
    rw [sum_range_succ, ih, paid, reused_kept log (hs.trans h0) h1]
    omega

/-- **A cut made afresh pays in full.** If the start moves at every cycle, every cycle pays for
its whole window. -/
theorem moved_cut_pays (log : ℕ → α) (hlog : Function.Injective log) (s e : ℕ → ℕ)
    (hs : ∀ t, s t ≠ s (t + 1)) (n : ℕ) :
    ∑ t ∈ range n, paid log s e t = ∑ t ∈ range n, (e (t + 1) - s (t + 1)) :=
  sum_congr rfl fun t _ => by rw [paid, reused_moved log hlog (hs t), Nat.sub_zero]

/-- A start that is kept until the window passes `H` blocks, and then moved so that the newest
`K` remain. -/
def keptStart (H K : ℕ) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if e (t + 1) - keptStart H K e t ≤ H then keptStart H K e t else e (t + 1) - K

theorem keptStart_le (H K : ℕ) {e : ℕ → ℕ} (he : Monotone e) (t : ℕ) : keptStart H K e t ≤ e t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [keptStart]
    split_ifs
    · exact ih.trans (he (Nat.le_succ t))
    · exact Nat.sub_le _ _

/-- **A start kept with room pays in proportion to the log**, not to the cycles: however many
cycles there are, they pay for the growth of the log and for at most `K` blocks per `H - K`
blocks of it. -/
theorem kept_start_pays (log : ℕ → α) {H K : ℕ} (hK : K < H) (e : ℕ → ℕ) (he : Monotone e)
    (n : ℕ) : (H - K) * ∑ t ∈ range n, paid log (keptStart H K e) e t ≤
      (H - K) * (e n - e 0) + K * e n := by
  have key : (H - K) * ∑ t ∈ range n, paid log (keptStart H K e) e t ≤
      (H - K) * (e n - e 0) + K * keptStart H K e n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 := he (Nat.zero_le n)
      have h1 := he (Nat.le_succ n)
      simp only [Nat.succ_eq_add_one] at h1
      have hs := keptStart_le H K he n
      rw [sum_range_succ, Nat.mul_add]
      by_cases hc : e (n + 1) - keptStart H K e n ≤ H
      · have hstep : keptStart H K e (n + 1) = keptStart H K e n := by
          rw [keptStart, ite_eq_left hc]
        have hp : paid log (keptStart H K e) e n = e (n + 1) - e n := by
          rw [paid, hstep, reused_kept log hs h1]
          omega
        have hg : (H - K) * (e (n + 1) - e 0) =
            (H - K) * (e n - e 0) + (H - K) * (e (n + 1) - e n) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        rw [hp, hstep, hg]
        omega
      · have hstep : keptStart H K e (n + 1) = e (n + 1) - K := by
          rw [keptStart, ite_eq_right hc]
        have hp : paid log (keptStart H K e) e n ≤ K := by
          rw [paid, hstep]
          omega
        have h2 := Nat.mul_le_mul_left (H - K) hp
        have h3 : keptStart H K e n + (H - K) ≤ e (n + 1) - K := by omega
        have h4 := Nat.mul_le_mul_left K h3
        rw [Nat.mul_add, Nat.mul_comm K (H - K)] at h4
        have h5 : (H - K) * (e n - e 0) ≤ (H - K) * (e (n + 1) - e 0) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [hstep]
        omega
  exact key.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left K (keptStart_le H K he n)) _)

end Prefix

/-! ### A meter for losses that no attempt explains -/

/-- What a meter with budget `B` holds before cycle `t`: the losses since it last fired. -/
def meter (loss : ℕ → ℕ) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if B ≤ meter loss B t + loss t then 0 else meter loss B t + loss t

/-- The meter fires at cycle `t`. -/
def fires (loss : ℕ → ℕ) (B t : ℕ) : Bool := decide (B ≤ meter loss B t + loss t)

theorem meter_lt (loss : ℕ → ℕ) {B : ℕ} (hB : 0 < B) (t : ℕ) : meter loss B t < B := by
  cases t with
  | zero => exact hB
  | succ t =>
    rw [meter]
    split_ifs with h
    · exact hB
    · exact not_le.mp h

theorem meter_add (loss : ℕ → ℕ) (B a n : ℕ) (h : ∀ i < n, fires loss B (a + i) = false) :
    meter loss B (a + n) = meter loss B a + ∑ i ∈ range n, loss (a + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ¬ B ≤ meter loss B (a + n) + loss (a + n) :=
      of_decide_eq_false (h n (Nat.lt_succ_self n))
    rw [← Nat.add_assoc, meter, ite_eq_right hn,
      ih fun i hi => h i (Nat.lt_succ_of_lt hi), sum_range_succ, Nat.add_assoc]

/-- **A meter bounds every untold loss**, whatever caused it: while it does not fire, less than
its budget is lost. It needs the loss itself, not an outcome. -/
theorem meter_bounds (loss : ℕ → ℕ) {B : ℕ} (hB : 0 < B) (a n : ℕ)
    (h : ∀ i < n, fires loss B (a + i) = false) : ∑ i ∈ range n, loss (a + i) < B := by
  have h1 := meter_add loss B a n h
  have h2 := meter_lt loss hB (a + n)
  omega

/-- Where every cycle loses at least `c`, the meter fires within any `n` cycles with
`B ≤ n * c`. -/
theorem meter_fires (loss : ℕ → ℕ) {B c n : ℕ} (hB : 0 < B) (hc : ∀ t, c ≤ loss t)
    (hn : B ≤ n * c) (a : ℕ) : ∃ i < n, fires loss B (a + i) = true := by
  by_contra hno
  push Not at hno
  have h1 := meter_bounds loss hB a n fun i hi => Bool.eq_false_iff.mpr (hno i hi)
  have h2 : n * c ≤ ∑ i ∈ range n, loss (a + i) := by
    calc n * c = ∑ _i ∈ range n, c := by simp
      _ ≤ _ := sum_le_sum fun i _ => hc _
  omega

/-- A meter stays quiet while nothing is lost. -/
theorem meter_healthy (loss : ℕ → ℕ) {B : ℕ} (hB : 0 < B) (h : ∀ t, loss t = 0) (t : ℕ) :
    fires loss B t = false := by
  have hm : ∀ t, meter loss B t = 0 := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => simp [meter, ih, h t]
  simp [fires, hm t, h t, hB.ne']

/-! ### Two earlier failures -/

/-- A long-poll intake as a run. A poll that times out loses its deadline and the wait after it;
an answered poll is progress; a rebuild is reported. The service itself stays ready, which is
what it shows. -/
def pollTrace (I : PollRecovery.Intake) (e : PollRecovery.Env) (c : PollRecovery.Config) :
    Trace := fun n =>
  ⟨if I.ok e c n = true then 0 else I.deadline + I.pause e c n, I.ok e c n, I.rebuildsAt e c n,
    true⟩

/-- **Polling over a stuck connection** is an endless loop although every timeout is counted:
the count changes the wait, not the connection, and nobody is told. -/
theorem poll_endless (D : ℕ) (b : ℕ → ℕ) (e : PollRecovery.Env) (c : PollRecovery.Config)
    (hc : c.health = .stuck) : Endless (pollTrace (.plain D b) e c) D := by
  intro n
  have h := PollRecovery.plain_never_succeeds D b e c hc n
  refine ⟨?_, h, PollRecovery.plain_rebuildsAt D b e c n, rfl⟩
  simp only [pollTrace, h]
  exact Nat.le_add_right _ _

/-- The intake that rebuilds the connection and reports at the `k`-th timeout loses at most
`k - 1` polls and their waits before a success or a report. -/
theorem poll_repaired (D Bmax k : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) (hb : ∀ f, b f ≤ Bmax)
    (e : PollRecovery.Env) (c : PollRecovery.Config) :
    QuietLossLe (pollTrace (.repair D b k) e c) ((k - 1) * (D + Bmax)) := by
  intro a n hq
  have hn : n ≤ k - 1 := by
    by_contra hlt
    have hrep := PollRecovery.repair_reports D k b hk e c a fun i h1 h2 => by
      have := (hq (i - a) (by omega)).1
      rwa [show a + (i - a) = i by omega] at this
    have := (hq (k - 1) (by omega)).2
    simp only [pollTrace, hrep] at this
    exact Bool.noConfusion this
  have hone : ∀ i ∈ range n, (pollTrace (.repair D b k) e c (a + i)).lost ≤ D + Bmax := by
    intro i _
    have hp := PollRecovery.Intake.pause_le (.repair D b k) e c Bmax hb (a + i)
    simp only [pollTrace]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.add_le_add_left hp D
  calc lostIn (pollTrace (.repair D b k) e c) a n
      ≤ ∑ _i ∈ range n, (D + Bmax) := sum_le_sum hone
    _ = n * (D + Bmax) := by simp
    _ ≤ (k - 1) * (D + Bmax) := Nat.mul_le_mul_right _ hn

/-- A prompt layout that makes every eighth cycle pay `260000` tokens again. Every cycle does
its work and succeeds; nothing is retried. -/
def layoutTrace : Trace := fun t => ⟨if t % 8 = 7 then 260000 else 0, true, false, true⟩

/-- **A layout that pays again** is not an endless loop, since every cycle advances the work,
but its losses pass every bound untold. A meter with a budget of a million tokens fires at the
fourth of them. -/
theorem layout_untold :
    Untold layoutTrace ∧ (∀ c, ¬ Endless layoutTrace c) ∧
      fires (fun t => (layoutTrace t).lost) 1000000 31 = true := by
  refine ⟨⟨fun _ => rfl, fun B => ⟨8 * (B + 1), ?_⟩⟩, fun c h => ?_, by decide⟩
  · have key : ∀ m, lostIn layoutTrace 0 (8 * m) = m * 260000 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [show 8 * (m + 1) = 8 * m + 8 by ring]
        simp only [lostIn] at ih ⊢
        rw [sum_range_add, ih]
        simp [sum_range_succ, layoutTrace, Nat.add_mod, Nat.mul_mod_right]
        ring
    rw [key]
    omega
  · exact Bool.noConfusion (h 0).2.1

/-! ### Returning promptly has its price -/

/-- **A bounded return costs at a constant rate.** Take the operation as provider `0` and going
on without it as provider `1`. Any rule that tries the operation within `R` cycles of its
recovery loses at least `T / (R + 1)` attempts in the first `T` cycles of an outage; so no cap on
the wait can keep the loss logarithmic, and a wait in proportion to the outage (`paced_lost_log`,
`paced_recovers`) has no cap. -/
theorem prompt_return_costs {τ : Type} (P : ProviderFallback.Policy 2 τ) (R L T : ℕ)
    (hP : ∀ (e : ProviderFallback.Env 2) (r : ℕ), (∀ t, r ≤ t → e.up t 0 = true) →
      ∃ t, r ≤ t ∧ t ≤ r + R ∧ P.call e t = some 0) :
    T / (R + 1) * L ≤ ProviderFallback.stalls ProviderFallback.primaryOut
      (P.call ProviderFallback.primaryOut) T * L :=
  Nat.mul_le_mul_right L
    ((ProviderFallback.probes_needed P R hP ProviderFallback.primaryOut T).2 fun t _ => by
      simp [ProviderFallback.primaryOut])

/-! ### An instance: 46 cycles in 54110 seconds, with attempts cut after 900 -/

/-- When the 46 failed attempts ended: 44 of them at the limit of `900` s, the others before it,
after `614` s and after `766` s. -/
def ended (t : ℕ) : ℕ := if t = 16 then 614 else if t = 42 then 766 else 900

/-- With records that are not found again, these 46 cycles lose `40980` s, and the loop goes on for
ever at `614` s or more per cycle, although the rule reports at the second failure. -/
theorem instance_forgotten (b : ℕ) (F : Filing) (e : Env) (hF : Forgets F e)
    (hneed : ∀ t, 900 < e.need t 0) (hrest : ∀ t, e.rest t = true) (hend : e.refused = ended) :
    Endless (trace (repaired b 2) F 900 e) 614 ∧
      lostIn (trace (repaired b 2) F 900 e) 0 46 = 40980 := by
  have hspent : ∀ t, 614 ≤ e.spent 900 t := fun t => by
    show 614 ≤ min (e.refused t) 900
    rw [hend, ended]
    split_ifs <;> norm_num
  refine ⟨without_record b 2 le_rfl F 900 614 (by norm_num) e hF hneed hspent hrest, ?_⟩
  rw [forgetful_loses (repaired b 2) F 900 e (paced_eager rfl) hF hneed]
  unfold Env.spent
  rw [hend]
  decide

/-- With one record kept, the same rule in the `54110` s that the 46 cycles took, without progress,
makes at most 6 attempts if none fails before `614` s, and so loses at most `5400` s; at most 5 if
every one lasts to the limit, `4500` s; and at most 11 with a floor of `60` s, however soon attempts
fail. It never loses more than `900` s before progress or a report. If attempts at half the size
pass within the limit, it loses at most `900` s in all. -/
theorem instance_kept {F : Filing} (hF : Kept F) (e : Env) :
    (∀ n, (∀ t < n, (trace (repaired 60 2) F 900 e t).advanced = false) →
        clock (repaired 60 2) F 900 e n ≤ 54110 →
          ((∀ t, 614 ≤ e.spent 900 t) → lostIn (trace (repaired 60 2) F 900 e) 0 n ≤ 5400) ∧
          ((∀ t, 900 ≤ e.spent 900 t) → lostIn (trace (repaired 60 2) F 900 e) 0 n ≤ 4500) ∧
          ∃ m ≤ 11, lostIn (trace (repaired 60 2) F 900 e) 0 n ≤ m * 900) ∧
      QuietLossLe (trace (repaired 60 2) F 900 e) 900 ∧
      ((∀ t j, 1 ≤ j → e.need t j ≤ 900) →
        ∀ n, (∀ t < n, (trace (repaired 60 2) F 900 e t).advanced = false) →
          lostIn (trace (repaired 60 2) F 900 e) 0 n ≤ 900) := by
  refine ⟨fun n h hclock => ?_, ?_, fun h1 n h => ?_⟩
  · obtain ⟨m, hm1, hm2, hm3⟩ := paced_lost_log 60 Trouble.fails (fun r => decide (2 ≤ r.fails))
      900 e hF 0 n fun i hi => by rw [Nat.zero_add]; exact h i hi
    change lostIn (trace (repaired 60 2) F 900 e) 0 n ≤ m * 900 at hm1
    change 2 ^ m * 60 ≤ 4 * (clock (repaired 60 2) F 900 e (0 + n) + 60) at hm2
    change ∀ c, (∀ t, c ≤ e.spent 900 t) →
      2 ^ m * c ≤ clock (repaired 60 2) F 900 e (0 + n) + c at hm3
    rw [Nat.zero_add] at hm2
    simp only [Nat.zero_add] at hm3
    have hpow : ∀ {j}, j ≤ m → 2 ^ j ≤ 2 ^ m := fun h => Nat.pow_le_pow_right (by norm_num) h
    refine ⟨fun hc => ?_, fun hc => ?_, m, ?_, hm1⟩
    · have := hm3 614 hc
      have : m < 7 := by
        by_contra hge
        have := hpow (not_lt.mp hge)
        omega
      omega
    · have := hm3 900 hc
      have : m < 6 := by
        by_contra hge
        have := hpow (not_lt.mp hge)
        omega
      omega
    · by_contra hge
      have := hpow (Nat.succ_le_of_lt (not_le.mp hge))
      norm_num at this
      omega
  · exact repaired_quietLossLe 60 2 900 e hF (by norm_num)
  · have := repaired_advances_loss 60 2 900 e hF (J := 1) h1 0 n fun i hi => by
      rw [Nat.zero_add]; exact h i hi
    simpa using this

/-- If no attempt passes and the rest of a cycle takes at most `657` s, the attempt whose failure
is reported begins by `2457` s. -/
theorem instance_told {F : Filing} (hF : Kept F) (e : Env)
    (hw : ∀ t, 1 ≤ e.work t ∧ e.work t ≤ 657) (hneed : ∀ t j, 900 < e.need t j) :
    ∃ t, (trace (repaired 60 2) F 900 e t).told = true ∧
      clock (repaired 60 2) F 900 e t ≤ 2457 :=
  repaired_tells_by 60 900 e hF hw hneed

open Classical in
/-- 46 attempts that each send a batch of `700000` blocks send `32200000`. With one record kept and
the batch halved at each failure, the failed attempts send at most `1400000`, however many they
are. -/
theorem instance_sent {F : Filing} (hF : Kept F) (e : Env) (n : ℕ)
    (h : ∀ t < n, (trace (repaired 60 2) F 900 e t).advanced = false) :
    46 * 700000 = 32200000 ∧
      ∑ t ∈ range n with FailsAt (repaired 60 2) F 900 e t,
        700000 / 2 ^ (record (repaired 60 2) F 900 e t).fails ≤ 1400000 :=
  ⟨by norm_num, repaired_sent_le 60 2 900 e hF 700000 n h⟩

/-- 46 windows of at least `415342` blocks whose start moves each time cost at least `19105732`
blocks, and a meter with a budget of a million fires within 3 cycles. With a fixed start and a
growth of at most `34000` blocks per cycle, 46 cycles cost at most `1564000`. -/
theorem instance_prompt {α : Type} [DecidableEq α] (log : ℕ → α) (hlog : Function.Injective log)
    (e : ℕ → ℕ) :
    (∀ s : ℕ → ℕ, (∀ t, s t ≠ s (t + 1)) → (∀ t, 415342 ≤ e (t + 1) - s (t + 1)) →
        19105732 ≤ ∑ t ∈ range 46, paid log s e t ∧
          ∀ a, ∃ i < 3, fires (paid log s e) 1000000 (a + i) = true) ∧
      ∀ s, s ≤ e 0 → Monotone e → (∀ t, e (t + 1) - e t ≤ 34000) →
        ∑ t ∈ range 46, paid log (fun _ => s) e t ≤ 1564000 := by
  refine ⟨fun s hs hwin => ⟨?_, fun a => ?_⟩, fun s hs he hgrow => ?_⟩
  · rw [moved_cut_pays log hlog s e hs]
    calc 19105732 = ∑ _t ∈ range 46, 415342 := by simp
      _ ≤ _ := sum_le_sum fun t _ => hwin t
  · refine meter_fires (c := 415342) (n := 3) _ (by norm_num) (fun t => ?_) (by norm_num) a
    rw [paid, reused_moved log hlog (hs t), Nat.sub_zero]
    exact hwin t
  · rw [kept_cut_pays log s e he hs]
    have : ∀ n, e n ≤ e 0 + n * 34000 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have := hgrow n
        omega
    have := this 46
    omega

/-! ### Small runs, evaluated -/

/-- A new name at every cycle. -/
def newNames : Filing := ⟨fun t => t, false⟩

/-- One name, which outcomes do not clear. -/
def oneName : Filing := ⟨fun _ => 0, false⟩

/-- One name, cleared by every success. -/
def clearedName : Filing := ⟨fun _ => 0, true⟩

/-- Attempts that need `948` s at level `0` and half of it above, in cycles that take `285` s more
and succeed. -/
def slow : Env :=
  ⟨fun _ j => if j = 0 then 948 else 474, fun _ => 900, fun _ => 285, fun _ => true⟩

/-- Attempts that are refused after `1` s at every level, in the same cycles. -/
def refusing : Env := ⟨fun _ _ => 901, fun _ => 1, fun _ => 285, fun _ => true⟩

/-- What the first `n` cycles lost, and whether they advanced the work and reported. -/
def shows {σ : Type} (R : Rule σ) (F : Filing) (e : Env) (n : ℕ) : List (ℕ × Bool × Bool) :=
  (List.range n).map fun t =>
    ((trace R F 900 e t).lost, (trace R F 900 e t).advanced, (trace R F 900 e t).told)

example : Kept oneName ∧ Forgets newNames slow ∧ Forgets clearedName slow ∧ ¬ Kept clearedName :=
  ⟨⟨rfl, fun _ _ => rfl⟩, Or.inl fun _ _ h => h, Or.inr ⟨rfl, fun _ => rfl⟩, fun h => by
    exact Bool.noConfusion h.1⟩

/-- The repaired rule under new names, or under a name that every success clears: the whole limit
every time, no progress, no report. -/
example : shows (repaired 60 2) newNames slow 3 = [(900, false, false), (900, false, false),
    (900, false, false)] ∧ shows (repaired 60 2) clearedName slow 3 =
    [(900, false, false), (900, false, false), (900, false, false)] := by decide

/-- The same rule with one kept record: one failed attempt, three cycles without one, and the
work advances. -/
example : shows (repaired 60 2) oneName slow 5 = [(900, false, false), (0, false, false),
    (0, false, false), (0, false, false), (0, true, false)] := by decide

/-- If no attempt passes, the second failure is the fifth cycle's, and it is reported. -/
example : (shows (repaired 60 2) oneName { slow with need := fun _ _ => 948 } 5).map
    (fun x => (x.1, x.2.2)) =
      [(900, false), (0, false), (0, false), (0, false), (900, true)] := by decide

/-- Attempts refused after one second come in ever longer steps: in the cycles 0, 1, 3 and 7 of
the first 8. -/
example : ((List.range 8).filter fun t => (trace (repaired 60 2) oneName 900 refusing t).lost ≠ 0) =
    [0, 1, 3, 7] := by decide

/-- A limit of `1000` s, where `948` are needed, loses nothing even under new names; a limit of
`940` s loses `900` every time, when the attempt is refused. -/
example : lostIn (trace (repaired 60 2) newNames 1000 slow) 0 3 = 0 ∧
    lostIn (trace (repaired 60 2) newNames 940 slow) 0 3 = 2700 := by decide

/-- A meter with a budget of a million is silent over the first three losses of `layoutTrace`. -/
example : ∀ t < 31, fires (fun t => (layoutTrace t).lost) 1000000 t = false := by decide

/-- Twenty cycles that each add a record. A start kept until the window passes five records, and
then moved to keep the newest two, costs 24 records. A window of the newest two, whose start moves
every time, costs 39. -/
example : ∑ t ∈ range 20, paid id (keptStart 5 2 id) id t = 24 ∧
    ∑ t ∈ range 20, paid id (fun t => t - 1) (fun t => t + 1) t = 39 := by decide

/-- Windows of five records each: with a moved start nothing is reused, with a kept one all of the
older window is. -/
example : reused (window id 3 8) (window id 4 9) = 0 ∧
    reused (window id 3 8) (window id 3 9) = 5 := by decide

end Mettapedia.Protocols.MaskedRetry
