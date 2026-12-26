module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Count
public import Mathlib.Tactic

/-!
# Falling back between model providers

An agent sends each call to one of `n` model providers, ranked by priority; provider `0` is the
primary. A call can fail at the provider (quota, authentication, outage, overload). Switching
providers starts with a cold prompt cache: the first successful call on a provider other than
the one that answered last processes the whole prompt afresh. So a policy should fall back when
a provider fails, come back to the preferred provider once it recovers, and switch rarely.

## Model

Time is the sequence of calls. An environment (`Env`) says, for every call and provider, whether
that provider is up. A call to a provider that is down fails at the provider and processes no
prompt. A policy (`Policy`) is a deterministic state machine. Before each call it picks a
provider or waits. After the call it updates its state from the outcome alone, so the content of
an answer cannot make it switch. Environments are fixed in advance. For a deterministic policy
this loses nothing: an adversary that reacts to the agent's calls can be replaced by the
environment it would produce.

The policies:
* `primaryOnly` (P0): always the primary.
* `cooldown K` (P1), strict order with a cooldown: call the highest-priority provider that is
  not cooling down. After a provider fails, skip it for the next `K` calls, then probe it
  again; when every provider is cooling down, wait. More generally, `strictOrder cd` skips a
  provider for `cd k` calls after its `k`-th consecutive failure; `backoff K Kmax` doubles the
  cooldown from `K` up to `Kmax`.
* `sticky` (P2): call the provider that last worked; after a failure move to the next provider
  in priority order, wrapping around.
* `roundRobin` (P3): call provider `t mod n` at call `t`.

What a run costs over its first `T` calls:
* `stalls`: the calls that fail; a wait counts as one.
* `switches`: the successful calls on a provider other than the one that answered last. These
  are the calls that start with a cold cache.
* `demoted`: the calls made to a provider while one of higher priority is up.
* `changes`: the changes of the called provider, failed calls included.

`episodes` counts the outage episodes that meet the first `T` calls; an episode is a maximal run
of calls at which one provider is down. `recoveries` counts the calls at which a provider comes
back up.

## Results

Availability.
* `strict_available`: if every cooldown lasts between `cmin` and `cmax` calls, and a provider
  `j ≤ cmin` is up at `cmax + j + 1` consecutive calls, one of those calls succeeds.
  `cooldown_available`: so P1 with `K ≥ n - 1` succeeds within any `K + n` consecutive calls
  at which one provider is up. With two providers the bound is `K + 1`, and it is attained
  (`cooldown_two_available`, `instance_availability`).
* `cooldown_cycles`: the cooldown must cover the providers above. If `K + 2 ≤ n` and providers
  `0, …, K` are down for good, P1 cycles through them and every call fails, although every other
  provider is up throughout. `cooldown_zero_eq_primaryOnly`: without a cooldown P1 is P0.
* `sticky_available`: the sticky policy succeeds within any `n` consecutive calls at which one
  provider is up.
* `primaryOnly_stalls`, `availability_separation`: when the primary is down for good, P0 fails
  every call while every other provider is up. P1 and the sticky policy succeed within `K + n`
  and `n` calls.

Bounded switching.
* `strict_switches_le`: under strict order the switches are at most twice the outage episodes,
  for every cooldown schedule and however long the run. A switch either follows a failure of
  the provider that answered last, seen right after a success of it, or goes to a provider
  whose last call had failed (`switches_add_le`, `strict_switch_seenUp`). Each such sighting
  needs its own change of that provider's status (`seenDown_count`, `seenUp_count`), and the
  status changes are at most twice the episodes (`flips_le`).
* `sticky_switches_le`: the sticky policy leaves the provider that answered last only after
  that provider fails, so its switches are at most the outage episodes.
* `roundRobin_switches`: with every provider up, round-robin switches at every call after the
  first, with no outage at all.
* `cooldown_primaryOut_counts`: a failed probe is not a switch. When the primary is down for
  good, P1's changes of provider grow with the run, at least one per probe, but it makes no
  switch.

Preference.
* `strict_prefers`, `cooldown_returns`: if provider `i` is up from call `r` on, every call from
  `r + cmax` on goes to `i` or above. P1 is back on the primary from call `r + K` on.
* `strict_demoted_le`: under strict order, at most `cmax` calls per recovery are made below an
  up provider.
* `sticky_stays`, `sticky_demoted`, `preference_separation`: after a single failed call of the
  primary, the sticky policy stays below it for good, which is `T` of the first `T + 1` calls.
  P1 spends at most `K` calls there.

What returning costs.
* `probes_every_window`, `probes_needed`: a policy that calls the primary within `R` calls of
  every recovery calls it in every `R + 1` consecutive calls, in every environment, since it
  cannot tell a recovery it has not probed. While the primary is down these calls fail: at
  least `⌊L / (R + 1)⌋` of the first `L` calls.
* `cooldown_primaryOut_call`, `cooldown_probe_optimal`: when the primary is down for good, P1
  probes it exactly every `K + 1` calls. It fails `⌈L / (K + 1)⌉` of the first `L` calls, at
  most one more than any policy with its return time `K`.
* `backoff_guarantees`, `backoff_probes`: the doubling cooldown keeps every guarantee, with
  `Kmax` in place of `K`. It does not improve the worst case: its return time is still `Kmax`,
  so it fails at least `⌊L / (Kmax + 1)⌋` of `L` calls of an outage, which the fixed cooldown
  `Kmax` meets within one. It returns sooner after a short failure (`instance_backoff`).

Instance: two providers, `K = 4` (`instance_availability`, `instance_switching`,
`instance_preference`, `instance_probes`, `instance_runs`).
* Availability: P1 succeeds within 5 consecutive calls at which a provider is up (the general
  bound gives 6), and 5 is attained. The sticky policy needs 2, also attained; P0 never
  succeeds in an outage of the primary.
* Switching: P1 makes at most 2 switches per outage episode, attained when the primary fails
  one call. The sticky policy makes at most 1. Round-robin makes 11 in 12 calls without any
  outage.
* Preference: P1 is back on the primary within 4 calls of its recovery, attained. The sticky
  policy never comes back.
* Probes: in an outage of the primary P1 fails 20 of 100 calls. That is the minimum for any
  policy that returns within 4 calls. The sticky policy fails 1 call and P0 all 100.

So strict order with a cooldown of at least `n - 1` calls is the one policy here with all three
guarantees. It succeeds within `K + n` calls, makes at most two switches per outage episode,
and spends at most `K` calls per recovery below a provider that is up. Its price is a failed
probe of the primary every `K + 1` calls while the primary is down, and no policy that returns
as fast fails fewer calls.

## Sources

* M. T. Nygard, *Release It!*, Pragmatic Bookshelf, 2007, Pattern 5.2 (Circuit Breaker), and
  M. Fowler, *CircuitBreaker*, 2014. After failures the breaker opens and fails fast; after a
  reset timeout it lets one trial call through, which closes it on success and reopens it on
  failure. Per provider, P1 is this breaker with a failure threshold of one call and a reset
  timeout of `K` calls. Waiting when every provider is cooling down is its fail-fast.
* RFC 5798 (Virtual Router Redundancy Protocol, version 3), `Preempt_Mode`. A
  higher-priority backup takes over from a lower-priority master when preemption is on. P1
  preempts in this sense and the sticky policy does not.
* N. Budhiraja, K. Marzullo, F. B. Schneider and S. Toueg, *The primary-backup approach*, in
  S. Mullender (ed.), *Distributed Systems*, 2nd ed., 1993. Their failover time is the longest
  period without a primary. Here the analogue is the longest run of failed calls while some
  provider is up, which the availability theorems bound.
* R. M. Metcalfe and D. R. Boggs, *Ethernet: distributed packet switching for local computer
  networks*, Comm. ACM 19(7), 1976, §4.4 (binary exponential backoff), and RFC 6298, §5.5 and
  §2.5: the retransmission timer doubles after each timeout, optionally up to a maximum.
  `backoff` doubles the cooldown in the same way.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Protocols.ProviderFallback

open Finset

/-! ### Environments, policies and runs -/

/-- An environment for `n` providers indexed by priority, `0` the primary: `up t i` says
whether provider `i` answers call `t`. A provider that is down fails the call at its own side. -/
structure Env (n : ℕ) where
  up : ℕ → Fin n → Bool

variable {n : ℕ}

/-- The outcome of call `t`: a call to a provider succeeds exactly when that provider is up;
when the agent calls no provider (it waits), the call fails. -/
def outcome (e : Env n) (t : ℕ) : Option (Fin n) → Bool
  | some i => e.up t i
  | none => false

/-- A deterministic fallback policy with state `σ`. Before call `t` it calls a provider or waits
(`act`); after the call it updates its state from the outcome alone (`next`). -/
structure Policy (n : ℕ) (σ : Type) where
  init : σ
  act : ℕ → σ → Option (Fin n)
  next : ℕ → σ → Bool → σ

namespace Policy

variable {σ : Type}

/-- One call: act, observe the outcome, update. -/
def step (P : Policy n σ) (e : Env n) (t : ℕ) (s : σ) : σ :=
  P.next t s (outcome e t (P.act t s))

/-- The policy's state before call `t`. -/
def state (P : Policy n σ) (e : Env n) : ℕ → σ
  | 0 => P.init
  | t + 1 => P.step e t (state P e t)

/-- The provider called at call `t` (`none`: the agent waits). -/
def call (P : Policy n σ) (e : Env n) (t : ℕ) : Option (Fin n) :=
  P.act t (P.state e t)

theorem state_succ (P : Policy n σ) (e : Env n) (t : ℕ) :
    P.state e (t + 1) = P.next t (P.state e t) (outcome e t (P.call e t)) := rfl

end Policy

/-! ### What a run costs -/

section Trace

variable (e : Env n) (c : ℕ → Option (Fin n))

/-- Call `t` of the calls `c` succeeds. -/
def okAt (t : ℕ) : Bool := outcome e t (c t)

/-- The provider that answered the last successful call before call `t`: the one whose prompt
cache is warm. -/
def server : ℕ → Option (Fin n)
  | 0 => none
  | t + 1 => if okAt e c t then c t else server t

/-- The outcome of the last call to provider `i` before call `t`. -/
def lastSeen (i : Fin n) : ℕ → Option Bool
  | 0 => none
  | t + 1 => if c t = some i then some (e.up t i) else lastSeen i t

/-- Call `t` is a *switch*: it succeeds on a provider other than the one that answered the last
successful call, so it starts with a cold prompt cache. -/
def SwitchAt (t : ℕ) : Prop :=
  okAt e c t = true ∧ server e c t ≠ none ∧ server e c t ≠ c t

instance (t : ℕ) : Decidable (SwitchAt e c t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- At call `t` the agent calls a provider while one of higher priority is up. -/
def DemotedAt (t : ℕ) : Prop :=
  ∃ p, c t = some p ∧ ∃ i, i < p ∧ e.up t i = true

instance (t : ℕ) : Decidable (DemotedAt e c t) :=
  inferInstanceAs (Decidable (∃ _, _ ∧ ∃ _, _ ∧ _))

/-- Failed calls (stalls) among the first `T` calls; a wait counts as one. -/
def stalls (T : ℕ) : ℕ := Nat.count (fun t => okAt e c t = false) T

/-- Switches (cold-cache calls) among the first `T` calls. -/
def switches (T : ℕ) : ℕ := Nat.count (SwitchAt e c) T

/-- Calls among the first `T` made to a provider while one of higher priority is up. -/
def demoted (T : ℕ) : ℕ := Nat.count (DemotedAt e c) T

/-- Changes of the called provider between consecutive calls among the first `T + 1` calls,
failed calls included. -/
def changes (T : ℕ) : ℕ := Nat.count (fun t => c (t + 1) ≠ c t) T

end Trace

section Episodes

variable (e : Env n)

/-- Provider `i` is up at call `t` and down at call `t + 1`. -/
def GoesDown (i : Fin n) (t : ℕ) : Prop := e.up t i = true ∧ e.up (t + 1) i = false

/-- Provider `i` is down at call `t` and up at call `t + 1`. -/
def ComesUp (i : Fin n) (t : ℕ) : Prop := e.up t i = false ∧ e.up (t + 1) i = true

/-- Call `t` is the first call of an outage episode of provider `i`: a maximal run of
consecutive calls at which it is down. -/
def StartsOutage (i : Fin n) (t : ℕ) : Prop :=
  e.up t i = false ∧ (t = 0 ∨ e.up (t - 1) i = true)

instance (i : Fin n) (t : ℕ) : Decidable (GoesDown e i t) := inferInstanceAs (Decidable (_ ∧ _))
instance (i : Fin n) (t : ℕ) : Decidable (ComesUp e i t) := inferInstanceAs (Decidable (_ ∧ _))
instance (i : Fin n) (t : ℕ) : Decidable (StartsOutage e i t) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- The outage episodes, over all providers, that meet the first `T` calls. -/
def episodes (T : ℕ) : ℕ := ∑ i, Nat.count (StartsOutage e i) T

/-- Recoveries, over all providers, at calls `1, …, T`. -/
def recoveries (T : ℕ) : ℕ := ∑ i, Nat.count (ComesUp e i) T

end Episodes

/-! ### The policies -/

/-- The highest-priority provider that is not cooling down at call `t`, if any. -/
def firstReady (ready : Fin n → ℕ) (t : ℕ) : Option (Fin n) :=
  Fin.find? fun i => decide (ready i ≤ t)

/-- Per-provider cooldown state: the first call at which a provider may be called again, and
its consecutive failures. -/
structure Cooling (n : ℕ) where
  readyAt : Fin n → ℕ
  streak : Fin n → ℕ

/-- The cooldown update after call `t` went to `a` with outcome `b`: a success ends the
provider's streak; the `k`-th consecutive failure makes it ready again only `cd k` calls
later. -/
def coolUpdate (cd : ℕ → ℕ) (t : ℕ) (s : Cooling n) : Option (Fin n) → Bool → Cooling n
  | none, _ => s
  | some i, true => ⟨s.readyAt, Function.update s.streak i 0⟩
  | some i, false => ⟨Function.update s.readyAt i (t + cd (s.streak i + 1) + 1),
      Function.update s.streak i (s.streak i + 1)⟩

/-- Strict order with cooldown schedule `cd`: call the highest-priority provider not cooling
down; when every provider is cooling down, wait. After the `k`-th consecutive failure of a
provider at call `t`, skip it for the next `cd k` calls, then probe it again; a success ends
its streak. -/
def strictOrder (cd : ℕ → ℕ) : Policy n (Cooling n) where
  init := ⟨fun _ => 0, fun _ => 0⟩
  act t s := firstReady s.readyAt t
  next t s b := coolUpdate cd t s (firstReady s.readyAt t) b

/-- **P1**, strict order with a fixed cooldown of `K` calls. -/
def cooldown (K : ℕ) : Policy n (Cooling n) := strictOrder fun _ => K

/-- Strict order with a doubling cooldown `K, 2K, 4K, …` capped at `Kmax`. -/
def backoff (K Kmax : ℕ) : Policy n (Cooling n) := strictOrder fun k => min (K * 2 ^ (k - 1)) Kmax

/-- **P0**, no fallback: always call the primary. -/
def primaryOnly [NeZero n] : Policy n Unit := ⟨(), fun _ _ => some 0, fun _ s _ => s⟩

/-- **P2**, sticky: call the provider that last worked; after a failure move to the next
provider in priority order, wrapping around. -/
def sticky [NeZero n] : Policy n (Fin n) :=
  ⟨0, fun _ c => some c, fun _ c b => if b then c else c + 1⟩

/-- **P3**, round-robin: call provider `t mod n` at call `t`. -/
def roundRobin [NeZero n] : Policy n Unit := ⟨(), fun t _ => some (Fin.ofNat n t), fun _ s _ => s⟩

/-! ### Strict order: mechanics -/

section Strict

variable (cd : ℕ → ℕ) (e : Env n)

/-- Under strict order with schedule `cd`, the first call at which provider `i` may be called,
as recorded before call `t`. -/
def ready (t : ℕ) (i : Fin n) : ℕ := ((strictOrder cd).state e t).readyAt i

theorem strict_call (t : ℕ) : (strictOrder cd).call e t = firstReady (ready cd e t) t := rfl

theorem firstReady_eq_some {r : Fin n → ℕ} {t : ℕ} {p : Fin n} :
    firstReady r t = some p ↔ r p ≤ t ∧ ∀ j < p, t < r j := by
  unfold firstReady
  rw [Fin.find?_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le]

theorem firstReady_eq_none {r : Fin n → ℕ} {t : ℕ} :
    firstReady r t = none ↔ ∀ i, t < r i := by
  unfold firstReady
  rw [Fin.find?_eq_none_iff]
  simp only [decide_eq_false_iff_not, not_le]

@[simp] theorem ready_zero (i : Fin n) : ready cd e 0 i = 0 := rfl

theorem coolUpdate_readyAt (t : ℕ) (s : Cooling n) (a : Option (Fin n)) (i : Fin n) :
    (coolUpdate cd t s a (outcome e t a)).readyAt i =
      if a = some i ∧ e.up t i = false then t + cd (s.streak i + 1) + 1 else s.readyAt i := by
  cases a with
  | none => simp [coolUpdate]
  | some j =>
    by_cases hji : j = i
    · subst hji
      cases hu : e.up t j <;> simp [coolUpdate, outcome, hu]
    · cases hu : e.up t j <;>
        simp [coolUpdate, outcome, hu, hji, Ne.symm hji]

/-- How the ready call evolves: only a failed call to `i` moves it, to just after the
cooldown. -/
theorem ready_succ (t : ℕ) (i : Fin n) :
    ready cd e (t + 1) i =
      if (strictOrder cd).call e t = some i ∧ e.up t i = false then
        t + cd (((strictOrder cd).state e t).streak i + 1) + 1
      else ready cd e t i :=
  coolUpdate_readyAt cd e t _ _ i

theorem ready_succ_of_fail {t : ℕ} {i : Fin n} (hc : (strictOrder cd).call e t = some i)
    (hf : e.up t i = false) :
    ready cd e (t + 1) i = t + cd (((strictOrder cd).state e t).streak i + 1) + 1 := by
  rw [ready_succ, ite_eq_left ⟨hc, hf⟩]

theorem ready_succ_of_not {t : ℕ} {i : Fin n}
    (h : ¬ ((strictOrder cd).call e t = some i ∧ e.up t i = false)) :
    ready cd e (t + 1) i = ready cd e t i := by
  rw [ready_succ, ite_eq_right h]

/-- A called provider is ready. -/
theorem ready_of_call {t : ℕ} {i : Fin n} (h : (strictOrder cd).call e t = some i) :
    ready cd e t i ≤ t :=
  (firstReady_eq_some.mp h).1

/-- Every provider above the called one is cooling down. -/
theorem blocked_of_call {t : ℕ} {p j : Fin n} (h : (strictOrder cd).call e t = some p)
    (hj : j < p) : t < ready cd e t j :=
  (firstReady_eq_some.mp h).2 j hj

/-- When a provider is ready, the call goes to it or to a provider above it. -/
theorem call_le_of_ready {t : ℕ} {j : Fin n} (h : ready cd e t j ≤ t) :
    ∃ p, (strictOrder cd).call e t = some p ∧ p ≤ j := by
  rw [strict_call]
  cases hc : firstReady (ready cd e t) t with
  | none => exact absurd h (not_le.mpr (firstReady_eq_none.mp hc j))
  | some p =>
    refine ⟨p, rfl, ?_⟩
    by_contra hlt
    exact absurd h (not_le.mpr ((firstReady_eq_some.mp hc).2 j (not_le.mp hlt)))

theorem not_call_of_blocked {t : ℕ} {i : Fin n} (h : t < ready cd e t i) :
    (strictOrder cd).call e t ≠ some i :=
  fun hc => absurd (ready_of_call cd e hc) (not_le.mpr h)

/-- A provider is ready again at most `cmax` calls after any call. -/
theorem ready_le (cmax : ℕ) (hmax : ∀ k, cd k ≤ cmax) (t : ℕ) (i : Fin n) :
    ready cd e t i ≤ t + cmax := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ready_succ]
    split_ifs
    · have := hmax (((strictOrder cd).state e t).streak i + 1)
      omega
    · omega

/-- After a failure the provider is skipped for at least `cmin` calls. -/
theorem ready_succ_ge (cmin : ℕ) (hmin : ∀ k, cmin ≤ cd k) {t : ℕ} {i : Fin n}
    (hc : (strictOrder cd).call e t = some i) (hf : e.up t i = false) :
    t + cmin + 1 ≤ ready cd e (t + 1) i := by
  rw [ready_succ_of_fail cd e hc hf]
  have := hmin (((strictOrder cd).state e t).streak i + 1)
  omega

/-- A provider that does not fail keeps its ready call. -/
theorem ready_const (a d : ℕ) (i : Fin n)
    (h : ∀ x, a ≤ x → x < a + d → ¬ ((strictOrder cd).call e x = some i ∧ e.up x i = false)) :
    ready cd e (a + d) i = ready cd e a i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, ready_succ_of_not cd e (h _ (by omega) (by omega)),
      ih fun x hx1 hx2 => h x hx1 (by omega)]

/-- A provider that is cooling down is not called before its ready call. -/
theorem ready_stays (a d : ℕ) (i : Fin n) (h : a + d ≤ ready cd e a i) :
    ready cd e (a + d) i = ready cd e a i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ih' := ih (by omega)
    rw [← Nat.add_assoc, ready_succ_of_not cd e, ih']
    rintro ⟨hc, -⟩
    have := ready_of_call cd e hc
    omega

/-- The last failure behind a cooldown: if provider `i` is cooling down at call `t`, it failed at
an earlier call `f`, and the ready call it got then still stands. -/
theorem last_failure {t : ℕ} {i : Fin n} (h : t < ready cd e t i) :
    ∃ f, f < t ∧ (strictOrder cd).call e f = some i ∧ e.up f i = false ∧
      ready cd e t i = ready cd e (f + 1) i := by
  induction t with
  | zero => simp at h
  | succ t ih =>
    by_cases hc : (strictOrder cd).call e t = some i ∧ e.up t i = false
    · exact ⟨t, by omega, hc.1, hc.2, rfl⟩
    · rw [ready_succ_of_not cd e hc] at h ⊢
      obtain ⟨f, hf, h1, h2, h3⟩ := ih (by omega)
      exact ⟨f, by omega, h1, h2, h3⟩

end Strict

/-! ### Availability -/

/-- **Availability under strict order.** Suppose every cooldown lasts between `cmin` and `cmax`
calls and some provider `j` with `j ≤ cmin` is up for `cmax + j + 1` consecutive calls. Then
one of those calls succeeds. -/
theorem strict_available (cd : ℕ → ℕ) (cmin cmax : ℕ) (hmin : ∀ k, cmin ≤ cd k)
    (hmax : ∀ k, cd k ≤ cmax) (e : Env n) (j : Fin n) (hj : (j : ℕ) ≤ cmin) (t₀ : ℕ)
    (hup : ∀ t, t₀ ≤ t → t < t₀ + cmax + j + 1 → e.up t j = true) :
    ∃ t, t₀ ≤ t ∧ t < t₀ + cmax + j + 1 ∧ okAt e ((strictOrder cd).call e) t = true := by
  by_contra hno
  push Not at hno
  have hfail : ∀ t, t₀ ≤ t → t < t₀ + cmax + j + 1 →
      okAt e ((strictOrder cd).call e) t = false := fun t h1 h2 => by
    simpa using hno t h1 h2
  -- `j` is never called in the window, so its ready call stays put
  have hnotj : ∀ t, t₀ ≤ t → t < t₀ + cmax + j + 1 → (strictOrder cd).call e t ≠ some j := by
    intro t h1 h2 hc
    have := hfail t h1 h2
    simp [okAt, hc, outcome, hup t h1 h2] at this
  have hrj : ∀ d, d ≤ cmax + j + 1 → ready cd e (t₀ + d) j ≤ t₀ + cmax := by
    intro d hd
    rw [ready_const cd e t₀ d j fun x hx1 hx2 hc => hnotj x hx1 (by omega) hc.1]
    exact ready_le cd e cmax hmax t₀ j
  -- from `t₀ + cmax` on, each call goes to a provider above `j`, and fails
  have hcall : ∀ k, k ≤ (j : ℕ) → ∃ p, (strictOrder cd).call e (t₀ + cmax + k) = some p ∧
      p < j ∧ e.up (t₀ + cmax + k) p = false := by
    intro k hk
    have hr := hrj (cmax + k) (by omega)
    rw [← Nat.add_assoc] at hr
    obtain ⟨p, hp, hpj⟩ := call_le_of_ready cd e (t := t₀ + cmax + k) (j := j) (by omega)
    have hne : p ≠ j := fun h => hnotj _ (by omega) (by omega) (h ▸ hp)
    refine ⟨p, hp, lt_of_le_of_ne hpj hne, ?_⟩
    have := hfail (t₀ + cmax + k) (by omega) (by omega)
    simpa [okAt, hp, outcome] using this
  -- those providers are distinct: each one cools down for at least `j` calls after failing
  have hdist : ∀ k₁ k₂, k₁ < k₂ → k₂ ≤ (j : ℕ) →
      (strictOrder cd).call e (t₀ + cmax + k₁) ≠ (strictOrder cd).call e (t₀ + cmax + k₂) := by
    intro k₁ k₂ hlt hk₂ heq
    obtain ⟨p, hp, -, hf⟩ := hcall k₁ (by omega)
    have hge := ready_succ_ge cd e cmin hmin hp hf
    have hstay := ready_stays cd e (t₀ + cmax + k₁ + 1) (k₂ - k₁ - 1) p (by omega)
    have h12 : t₀ + cmax + k₁ + 1 + (k₂ - k₁ - 1) = t₀ + cmax + k₂ := by omega
    rw [h12] at hstay
    exact not_call_of_blocked cd e (t := t₀ + cmax + k₂) (i := p) (by omega) (heq ▸ hp)
  let f : ℕ → ℕ := fun k => (((strictOrder cd).call e (t₀ + cmax + k)).getD j : ℕ)
  have hmaps : Set.MapsTo f (range ((j : ℕ) + 1) : Set ℕ) (range (j : ℕ) : Set ℕ) := by
    intro k hk
    simp only [coe_range, Set.mem_Iio] at hk ⊢
    obtain ⟨p, hp, hpj, -⟩ := hcall k (by omega)
    simp only [f, hp, Option.getD_some]
    exact hpj
  have hinj : Set.InjOn f (range ((j : ℕ) + 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [coe_range, Set.mem_Iio] at hk₁ hk₂
    obtain ⟨p₁, hp₁, -, -⟩ := hcall k₁ (by omega)
    obtain ⟨p₂, hp₂, -, -⟩ := hcall k₂ (by omega)
    simp only [f, hp₁, hp₂, Option.getD_some] at heq
    have hp : p₁ = p₂ := Fin.ext heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hdist k₁ k₂ hlt (by omega) (by rw [hp₁, hp₂, hp])
    · exact hdist k₂ k₁ hlt (by omega) (by rw [hp₁, hp₂, hp])
  have := card_le_card_of_injOn f hmaps hinj
  simp at this

/-- **P1's availability.** With a fixed cooldown of `K ≥ n - 1` calls, if some provider is up for
`K + n` consecutive calls, one of them succeeds. -/
theorem cooldown_available (K : ℕ) (hK : n ≤ K + 1) (e : Env n) (j : Fin n) (t₀ : ℕ)
    (hup : ∀ t, t₀ ≤ t → t < t₀ + K + n → e.up t j = true) :
    ∃ t, t₀ ≤ t ∧ t < t₀ + K + n ∧ okAt e ((cooldown K).call e) t = true := by
  have hj := j.isLt
  obtain ⟨t, h1, h2, h3⟩ := strict_available (fun _ => K) K K (fun _ => le_rfl) (fun _ => le_rfl)
    e j (by omega) t₀ fun t h1 h2 => hup t h1 (by omega)
  exact ⟨t, h1, by omega, h3⟩

/-- Providers `0, …, K` are down for good; all others are up for good. -/
def deadPrefix (K : ℕ) : Env n := ⟨fun _ i => decide (K < (i : ℕ))⟩

/-- The state of the cycle in `deadPrefix K` at call `B + i`: the providers `i' < i` among
`0, …, K` cool down until call `B + K + 1 + i'`; the others are ready by call `B + i'`. -/
def CycleInv (K B i : ℕ) : Prop :=
  ∀ i' : Fin n, (i' : ℕ) ≤ K →
    ((i' : ℕ) < i → ready (fun _ => K) (deadPrefix K) (B + i) i' = B + K + 1 + i') ∧
    (i ≤ (i' : ℕ) → ready (fun _ => K) (deadPrefix K) (B + i) i' ≤ B + i')

/-- **A cooldown shorter than the list of dead providers cycles.** With a fixed cooldown of `K`
calls and at least `K + 2` providers, strict order cycles through the dead providers
`0, …, K` and never calls a provider that is up: every call fails, although every provider
from `K + 1` on is up throughout. So `cooldown_available` needs its hypothesis `n ≤ K + 1`. -/
theorem cooldown_cycles (K : ℕ) (hK : K + 2 ≤ n) (t : ℕ) :
    okAt (deadPrefix K) ((cooldown (n := n) K).call (deadPrefix K)) t = false := by
  have hcall : ∀ B i, i ≤ K → CycleInv (n := n) K B i →
      ∃ p : Fin n, (strictOrder fun _ => K).call (deadPrefix K) (B + i) = some p ∧
        (p : ℕ) = i := by
    intro B i hi hinv
    refine ⟨⟨i, by omega⟩, ?_, rfl⟩
    rw [strict_call, firstReady_eq_some]
    refine ⟨(hinv ⟨i, by omega⟩ hi).2 le_rfl, fun j hj => ?_⟩
    have hj' : (j : ℕ) < i := hj
    rw [(hinv j (by omega)).1 hj']
    omega
  have hstep : ∀ B i, i < K → CycleInv (n := n) K B i → CycleInv (n := n) K B (i + 1) := by
    intro B i hi hinv
    obtain ⟨p, hc, hpv⟩ := hcall B i hi.le hinv
    have hdown : (deadPrefix K).up (B + i) p = false := by
      simp only [deadPrefix, decide_eq_false_iff_not, not_lt]
      omega
    intro i' hi'
    by_cases heq : i' = p
    · subst heq
      have h1 := ready_succ_of_fail (fun _ => K) (deadPrefix K) hc hdown
      rw [← Nat.add_assoc, h1]
      exact ⟨fun _ => by omega, fun h => by omega⟩
    · have hne : ¬ ((strictOrder fun _ => K).call (deadPrefix K) (B + i) = some i' ∧
          (deadPrefix K).up (B + i) i' = false) :=
        fun h => heq (Option.some.inj (h.1.symm.trans hc))
      have hne' : (i' : ℕ) ≠ i := fun h => heq (Fin.ext (h.trans hpv.symm))
      rw [← Nat.add_assoc, ready_succ_of_not _ _ hne]
      exact ⟨fun h => (hinv i' hi').1 (by omega), fun h => (hinv i' hi').2 (by omega)⟩
  have hwrap : ∀ B, CycleInv (n := n) K B K → CycleInv (n := n) K (B + K + 1) 0 := by
    intro B hinv
    obtain ⟨p, hc, hpv⟩ := hcall B K le_rfl hinv
    have hdown : (deadPrefix K).up (B + K) p = false := by
      simp only [deadPrefix, decide_eq_false_iff_not, not_lt]
      omega
    intro i' hi'
    refine ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => ?_⟩
    rw [Nat.add_zero]
    by_cases heq : i' = p
    · subst heq
      have h1 := ready_succ_of_fail (fun _ => K) (deadPrefix K) hc hdown
      rw [h1]
      omega
    · have hne : ¬ ((strictOrder fun _ => K).call (deadPrefix K) (B + K) = some i' ∧
          (deadPrefix K).up (B + K) i' = false) :=
        fun h => heq (Option.some.inj (h.1.symm.trans hc))
      have hne' : (i' : ℕ) ≠ K := fun h => heq (Fin.ext (h.trans hpv.symm))
      rw [ready_succ_of_not _ _ hne, (hinv i' hi').1 (by omega)]
  have hall : ∀ m i, i ≤ K → CycleInv (n := n) K (m * (K + 1)) i := by
    intro m
    induction m with
    | zero =>
      intro i hi
      induction i with
      | zero =>
        intro i' _
        refine ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => ?_⟩
        simp
      | succ i ih => exact hstep _ i (by omega) (ih (by omega))
    | succ m ihm =>
      intro i hi
      induction i with
      | zero =>
        have := hwrap _ (ihm K le_rfl)
        rwa [show m * (K + 1) + K + 1 = (m + 1) * (K + 1) by ring] at this
      | succ i ih => exact hstep _ i (by omega) (ih (by omega))
  have hmod : t % (K + 1) ≤ K := Nat.lt_succ_iff.mp (Nat.mod_lt t (Nat.succ_pos K))
  obtain ⟨p, hc, hpv⟩ := hcall _ _ hmod (hall (t / (K + 1)) (t % (K + 1)) hmod)
  rw [Nat.div_add_mod' t (K + 1)] at hc
  have hp : (p : ℕ) ≤ K := hpv ▸ hmod
  show outcome (deadPrefix K) t ((strictOrder fun _ => K).call (deadPrefix K) t) = false
  rw [hc]
  simp only [outcome, deadPrefix, decide_eq_false_iff_not, not_lt]
  exact hp

/-- Dropping the cooldown turns strict order into the no-fallback rule: with `K = 0` every
provider is always ready, so every call goes to the primary. -/
theorem cooldown_zero_eq_primaryOnly [NeZero n] (e : Env n) (t : ℕ) :
    (cooldown 0).call e t = primaryOnly.call e t := by
  obtain ⟨p, hp, hp0⟩ := call_le_of_ready (fun _ => 0) e (t := t) (j := 0)
    (by have := ready_le (fun _ => 0) e 0 (fun _ => le_rfl) t 0; omega)
  have : p = 0 := le_antisymm hp0 (Fin.zero_le p)
  subst this
  exact hp

/-! ### Preference -/

/-- **Preference under strict order.** If provider `i` is up at the `cmax + m` calls from call
`r` on, then each call from `r + cmax` on among them goes to `i` or to a provider above it. -/
theorem strict_prefers (cd : ℕ → ℕ) (cmax : ℕ) (hmax : ∀ k, cd k ≤ cmax) (e : Env n)
    (i : Fin n) (r m : ℕ) (hup : ∀ t, r ≤ t → t < r + cmax + m → e.up t i = true) (t : ℕ)
    (h1 : r + cmax ≤ t) (h2 : t < r + cmax + m) :
    ∃ p, (strictOrder cd).call e t = some p ∧ p ≤ i := by
  apply call_le_of_ready
  have hconst := ready_const cd e r (t - r) i fun x hx1 hx2 hc => by
    have := hup x hx1 (by omega)
    rw [hc.2] at this
    exact Bool.false_ne_true this
  rw [Nat.add_sub_cancel' (by omega)] at hconst
  have := ready_le cd e cmax hmax r i
  omega

/-- **P1 returns to the primary.** If the primary is up at the `K + m` calls from call `r` on,
then each call from `r + K` on among them goes to the primary and succeeds. -/
theorem cooldown_returns [NeZero n] (K : ℕ) (e : Env n) (r m : ℕ)
    (hup : ∀ t, r ≤ t → t < r + K + m → e.up t 0 = true) (t : ℕ) (h1 : r + K ≤ t)
    (h2 : t < r + K + m) :
    (cooldown K).call e t = some 0 ∧ okAt e ((cooldown K).call e) t = true := by
  obtain ⟨p, hp, hp0⟩ := strict_prefers (fun _ => K) K (fun _ => le_rfl) e 0 r m hup t h1 h2
  have : p = 0 := le_antisymm hp0 (Fin.zero_le p)
  subst this
  have hp' : (cooldown K).call e t = some 0 := hp
  exact ⟨hp', by simp [okAt, hp', outcome, hup t (by omega) h2]⟩

/-- A provider down at call `f` and up at call `t ≥ f` comes up at some call in between. -/
theorem exists_comesUp (e : Env n) (i : Fin n) {f t : ℕ} (hf : e.up f i = false)
    (ht : e.up t i = true) (hft : f ≤ t) : ∃ s, f ≤ s ∧ s < t ∧ ComesUp e i s := by
  induction t with
  | zero =>
    have : f = 0 := by omega
    subst this
    simp_all
  | succ t ih =>
    by_cases hu : e.up t i = true
    · have hft' : f ≤ t := by
        by_contra hlt
        have : f = t + 1 := by omega
        subst this
        simp_all
      obtain ⟨s, h1, h2, h3⟩ := ih hu hft'
      exact ⟨s, h1, by omega, h3⟩
    · refine ⟨t, ?_, by omega, by simpa using hu, ht⟩
      by_contra hlt
      have : f = t + 1 := by omega
      subst this
      simp_all

/-- **Time on a lower-priority provider under strict order.** Each call made while a provider
of higher priority is up lies within `cmax` calls after a recovery of that provider; so there
are at most `cmax` such calls per recovery. -/
theorem strict_demoted_le (cd : ℕ → ℕ) (cmax : ℕ) (hmax : ∀ k, cd k ≤ cmax) (e : Env n)
    (T : ℕ) : demoted e ((strictOrder cd).call e) T ≤ cmax * recoveries e T := by
  have key : ∀ t, DemotedAt e ((strictOrder cd).call e) t →
      ∃ i s, ComesUp e i s ∧ s < t ∧ t ≤ s + cmax := by
    rintro t ⟨p, hp, i, hip, hup⟩
    obtain ⟨f, hft, -, hdown, hr⟩ := last_failure cd e (blocked_of_call cd e hp hip)
    have hblk := blocked_of_call cd e hp hip
    have hle := ready_le cd e cmax hmax f i
    have hsucc : ready cd e (f + 1) i ≤ f + 1 + cmax := ready_le cd e cmax hmax (f + 1) i
    obtain ⟨s, h1, h2, h3⟩ := exists_comesUp e i hdown hup hft.le
    exact ⟨i, s, h3, h2, by omega⟩
  unfold demoted recoveries
  rw [Nat.count_eq_card_filter_range]
  calc #{t ∈ range T | DemotedAt e ((strictOrder cd).call e) t}
      ≤ #(univ.biUnion fun i => ({s ∈ range T | ComesUp e i s}).biUnion
          fun s => Ioc s (s + cmax)) := by
        apply card_le_card
        intro t ht
        simp only [mem_filter, mem_range] at ht
        obtain ⟨i, s, h1, h2, h3⟩ := key t ht.2
        simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_range, mem_Ioc]
        exact ⟨i, s, ⟨by omega, h1⟩, h2, h3⟩
    _ ≤ ∑ i, #(({s ∈ range T | ComesUp e i s}).biUnion fun s => Ioc s (s + cmax)) :=
        card_biUnion_le
    _ ≤ ∑ i, cmax * Nat.count (ComesUp e i) T := by
        apply sum_le_sum
        intro i _
        rw [Nat.count_eq_card_filter_range, mul_comm]
        apply card_biUnion_le_card_mul
        intro s _
        simp
    _ = cmax * ∑ i, Nat.count (ComesUp e i) T := by rw [mul_sum]

/-! ### Switching: the generic accounting -/

section Switching

variable (e : Env n) (c : ℕ → Option (Fin n))

theorem lastSeen_succ (i : Fin n) (t : ℕ) :
    lastSeen e c i (t + 1) = if c t = some i then some (e.up t i) else lastSeen e c i t := rfl

theorem server_succ (t : ℕ) :
    server e c (t + 1) = if okAt e c t then c t else server e c t := rfl

theorem okAt_eq_true {t : ℕ} : okAt e c t = true ↔ ∃ p, c t = some p ∧ e.up t p = true := by
  unfold okAt
  rcases c t with _ | p <;> simp [outcome]

/-- A call to `i` fails right after `i` was last seen up. -/
def SeenDown (i : Fin n) (t : ℕ) : Prop :=
  c t = some i ∧ lastSeen e c i t = some true ∧ e.up t i = false

/-- A call to `i` succeeds right after `i` was last seen down. -/
def SeenUp (i : Fin n) (t : ℕ) : Prop :=
  c t = some i ∧ lastSeen e c i t = some false ∧ e.up t i = true

/-- The provider that answered last has failed since. -/
def ServerFailed (t : ℕ) : Prop := ∃ q, server e c t = some q ∧ lastSeen e c q t = some false

instance (i : Fin n) (t : ℕ) : Decidable (SeenDown e c i t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (i : Fin n) (t : ℕ) : Decidable (SeenUp e c i t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (t : ℕ) : Decidable (ServerFailed e c t) :=
  inferInstanceAs (Decidable (∃ _, _ ∧ _))

/-- The provider that answered last has been seen. -/
theorem server_lastSeen {t : ℕ} {q : Fin n} (h : server e c t = some q) :
    lastSeen e c q t ≠ none := by
  induction t with
  | zero => simp [server] at h
  | succ t ih =>
    rw [server_succ] at h
    rw [lastSeen_succ]
    by_cases hok : okAt e c t = true
    · rw [ite_eq_left hok] at h
      simp [h]
    · rw [ite_eq_right hok] at h
      split_ifs
      · simp
      · exact ih h

/-- The provider that answered last answered at some call `s`, and every later call failed. -/
theorem server_spec {t : ℕ} {q : Fin n} (h : server e c t = some q) :
    ∃ s, s < t ∧ c s = some q ∧ okAt e c s = true ∧
      ∀ x, s < x → x < t → okAt e c x = false := by
  induction t with
  | zero => simp [server] at h
  | succ t ih =>
    rw [server_succ] at h
    by_cases hok : okAt e c t = true
    · rw [ite_eq_left hok] at h
      exact ⟨t, by omega, h, hok, fun x hx1 hx2 => by omega⟩
    · rw [ite_eq_right hok] at h
      obtain ⟨s, h1, h2, h3, h4⟩ := ih h
      refine ⟨s, by omega, h2, h3, fun x hx1 hx2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx2 with hx | hx
      · exact h4 x hx1 hx
      · subst hx
        simpa using hok

/-- A provider last seen down stays so until a call to it succeeds. -/
theorem lastSeen_false_of {i : Fin n} {a b : ℕ} (hab : a ≤ b)
    (ha : lastSeen e c i a = some false)
    (h : ∀ x, a ≤ x → x < b → c x = some i → e.up x i = false) :
    lastSeen e c i b = some false := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact ha
  | succ b ih =>
    rcases Nat.lt_or_ge b a with hba | hba
    · have : a = b + 1 := by omega
      subst this
      exact ha
    · rw [lastSeen_succ]
      split_ifs with hc
      · rw [h b hba (by omega) hc]
      · exact ih hba fun x hx1 hx2 => h x hx1 (by omega)

theorem seenDown_count (i : Fin n) (T : ℕ) :
    Nat.count (SeenDown e c i) T +
        (if lastSeen e c i T = some true ∧ e.up T i = false then 1 else 0) ≤
      Nat.count (GoesDown e i) T := by
  induction T with
  | zero => simp [lastSeen]
  | succ T ih =>
    rw [Nat.count_succ, Nat.count_succ]
    have key : (if SeenDown e c i T then 1 else 0) +
        (if lastSeen e c i (T + 1) = some true ∧ e.up (T + 1) i = false then 1 else 0) ≤
        (if lastSeen e c i T = some true ∧ e.up T i = false then 1 else 0) +
          (if GoesDown e i T then 1 else 0) := by
      unfold SeenDown GoesDown
      by_cases hc : c T = some i
      · rw [lastSeen_succ, ite_eq_left hc]
        by_cases h0 : e.up T i = true <;> by_cases h1 : e.up (T + 1) i = true <;>
          simp [hc, h0, h1]
      · rw [lastSeen_succ, ite_eq_right hc]
        by_cases h0 : e.up T i = true <;> by_cases h1 : e.up (T + 1) i = true <;>
          by_cases hl : lastSeen e c i T = some true <;> simp [hc, h0, h1, hl]
    omega

theorem seenUp_count (i : Fin n) (T : ℕ) :
    Nat.count (SeenUp e c i) T +
        (if lastSeen e c i T = some false ∧ e.up T i = true then 1 else 0) ≤
      Nat.count (ComesUp e i) T := by
  induction T with
  | zero => simp [lastSeen]
  | succ T ih =>
    rw [Nat.count_succ, Nat.count_succ]
    have key : (if SeenUp e c i T then 1 else 0) +
        (if lastSeen e c i (T + 1) = some false ∧ e.up (T + 1) i = true then 1 else 0) ≤
        (if lastSeen e c i T = some false ∧ e.up T i = true then 1 else 0) +
          (if ComesUp e i T then 1 else 0) := by
      unfold SeenUp ComesUp
      by_cases hc : c T = some i
      · rw [lastSeen_succ, ite_eq_left hc]
        by_cases h0 : e.up T i = true <;> by_cases h1 : e.up (T + 1) i = true <;>
          simp [hc, h0, h1]
      · rw [lastSeen_succ, ite_eq_right hc]
        by_cases h0 : e.up T i = true <;> by_cases h1 : e.up (T + 1) i = true <;>
          by_cases hl : lastSeen e c i T = some false <;> simp [hc, h0, h1, hl]
    omega

theorem ind_le_ind {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then 1 else 0 : ℕ) ≤ (if Q then 1 else 0) := by
  by_cases hp : P
  · simp [hp, h hp]
  · simp [hp]

/-- A union bound for counts. -/
theorem count_exists_le {ι : Type} [Fintype ι] (P : ι → ℕ → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred fun t => ∃ i, P i t] (T : ℕ) : Nat.count (fun t => ∃ i, P i t) T ≤ ∑ i, Nat.count (P i) T := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [Nat.count_succ, sum_add_distrib]
    have : (if ∃ i, P i T then 1 else 0) ≤ ∑ i, (if P i T then 1 else 0) := by
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        calc 1 = (if P i T then 1 else 0) := by simp [hi]
          _ ≤ ∑ i, (if P i T then 1 else 0) :=
            single_le_sum (f := fun i => if P i T then 1 else 0) (fun _ _ => Nat.zero_le _)
              (mem_univ i)
      · exact Nat.zero_le _
    omega

theorem count_seenDown_le (T : ℕ) :
    Nat.count (fun t => ∃ i, SeenDown e c i t) (T + 1) ≤ ∑ i, Nat.count (GoesDown e i) T := by
  refine (count_exists_le (SeenDown e c) (T + 1)).trans
    (sum_le_sum fun i _ => ?_)
  have h := seenDown_count e c i T
  rw [Nat.count_succ]
  have : (if SeenDown e c i T then 1 else 0) ≤
      (if lastSeen e c i T = some true ∧ e.up T i = false then 1 else 0) :=
    ind_le_ind fun h => ⟨h.2.1, h.2.2⟩
  omega

theorem count_seenUp_le (T : ℕ) :
    Nat.count (fun t => ∃ i, SeenUp e c i t) (T + 1) ≤ ∑ i, Nat.count (ComesUp e i) T := by
  refine (count_exists_le (SeenUp e c) (T + 1)).trans
    (sum_le_sum fun i _ => ?_)
  have h := seenUp_count e c i T
  rw [Nat.count_succ]
  have : (if SeenUp e c i T then 1 else 0) ≤
      (if lastSeen e c i T = some false ∧ e.up T i = true then 1 else 0) :=
    ind_le_ind fun h => ⟨h.2.1, h.2.2⟩
  omega

/-- **The switching account.** Each switch made after the provider that answered last has
failed is paid by that failure, seen right after one of its successes (`SeenDown`); the other
switches are counted on their own. For strict order these go to a provider seen down before
(`strict_switch_seenUp`), for the sticky policy there are none (`sticky_serverFailed`). -/
theorem switches_add_le (T : ℕ) :
    switches e c T + (if ServerFailed e c T then 1 else 0) ≤
      Nat.count (fun t => ∃ i, SeenDown e c i t) T +
        Nat.count (fun t => SwitchAt e c t ∧ ¬ ServerFailed e c t) T := by
  induction T with
  | zero => simp [switches, ServerFailed, server]
  | succ T ih =>
    unfold switches at ih ⊢
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ]
    have hA : okAt e c T = true → ¬ ServerFailed e c (T + 1) := by
      intro hok ⟨q, hq, hl⟩
      obtain ⟨p, hp, hup⟩ := (okAt_eq_true e c).mp hok
      rw [server_succ, ite_eq_left hok, hp] at hq
      cases hq
      rw [lastSeen_succ, ite_eq_left hp, hup] at hl
      simp at hl
    have hB : okAt e c T = false → ServerFailed e c (T + 1) → ¬ ServerFailed e c T →
        ∃ i, SeenDown e c i T := by
      intro hok ⟨q, hq, hl⟩ hf
      have hq' : server e c T = some q := by
        rw [server_succ, ite_eq_right (by simp [hok])] at hq
        exact hq
      have hcq : c T = some q := by
        by_contra hcq
        rw [lastSeen_succ, ite_eq_right hcq] at hl
        exact hf ⟨q, hq', hl⟩
      have hl0 : lastSeen e c q T = some true := by
        have hne := server_lastSeen e c hq'
        rcases hlq : lastSeen e c q T with _ | _ | _
        · exact absurd hlq hne
        · exact absurd ⟨q, hq', hlq⟩ hf
        · rfl
      have hdown : e.up T q = false := by simpa [okAt, hcq, outcome] using hok
      exact ⟨q, hcq, hl0, hdown⟩
    have key : (if SwitchAt e c T then 1 else 0) + (if ServerFailed e c (T + 1) then 1 else 0) ≤
        (if ServerFailed e c T then 1 else 0) + (if ∃ i, SeenDown e c i T then 1 else 0) +
          (if SwitchAt e c T ∧ ¬ ServerFailed e c T then 1 else 0) := by
      by_cases hs : SwitchAt e c T
      · have hnf := hA hs.1
        split_ifs <;> first | omega | tauto
      · by_cases hok : okAt e c T = true
        · have hnf := hA hok
          split_ifs <;> omega
        · have hB' := hB (by simpa using hok)
          split_ifs <;> first | omega | tauto
    omega

end Switching

section EpisodeCounts

variable (e : Env n)

theorem flips_le (i : Fin n) (T : ℕ) :
    Nat.count (GoesDown e i) T + Nat.count (ComesUp e i) T +
        (if e.up T i = false then 1 else 0) ≤ 2 * Nat.count (StartsOutage e i) (T + 1) := by
  induction T with
  | zero =>
    simp only [Nat.count_zero, Nat.count_succ, StartsOutage]
    by_cases h0 : e.up 0 i = true <;> simp [h0]
  | succ T ih =>
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ (StartsOutage e i) (T + 1)]
    have key : (if GoesDown e i T then 1 else 0) + (if ComesUp e i T then 1 else 0) +
        (if e.up (T + 1) i = false then 1 else 0) ≤
        (if e.up T i = false then 1 else 0) +
          2 * (if StartsOutage e i (T + 1) then 1 else 0) := by
      unfold GoesDown ComesUp StartsOutage
      simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, false_or]
      by_cases h0 : e.up T i = true <;> by_cases h1 : e.up (T + 1) i = true <;> simp [h0, h1]
    omega

theorem goesDown_le (i : Fin n) (T : ℕ) :
    Nat.count (GoesDown e i) T ≤ Nat.count (StartsOutage e i) (T + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.count_succ, Nat.count_succ (StartsOutage e i) (T + 1)]
    have : (if GoesDown e i T then 1 else 0) ≤ (if StartsOutage e i (T + 1) then 1 else 0) := by
      unfold GoesDown StartsOutage
      simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, false_or]
      by_cases h0 : e.up T i = true <;> by_cases h1 : e.up (T + 1) i = true <;> simp [h0, h1]
    omega

end EpisodeCounts

/-! ### Switching under each policy -/

/-- Under strict order, a provider cooling down was last seen down. -/
theorem strict_lastSeen_of_blocked (cd : ℕ → ℕ) (e : Env n) {t : ℕ} {i : Fin n}
    (h : t < ready cd e t i) : lastSeen e ((strictOrder cd).call e) i t = some false := by
  induction t with
  | zero => simp at h
  | succ t ih =>
    rw [lastSeen_succ]
    split_ifs with hc
    · cases hu : e.up t i
      · rfl
      · exfalso
        have hr := ready_succ_of_not cd e (t := t) (i := i) (by
          rintro ⟨-, hf⟩
          rw [hu] at hf
          exact Bool.noConfusion hf)
        have := ready_of_call cd e hc
        omega
    · rw [ready_succ_of_not cd e (fun h => hc h.1)] at h
      exact ih (by omega)

/-- Under strict order, a switch that does not follow a failure of the provider that answered
last goes to a provider that had failed before: it is a recovery seen by the agent. -/
theorem strict_switch_seenUp (cd : ℕ → ℕ) (e : Env n) (t : ℕ)
    (h : SwitchAt e ((strictOrder cd).call e) t ∧ ¬ ServerFailed e ((strictOrder cd).call e) t) :
    ∃ i, SeenUp e ((strictOrder cd).call e) i t := by
  obtain ⟨⟨hok, hsrv, hne⟩, hnf⟩ := h
  obtain ⟨p, hp, hup⟩ := (okAt_eq_true e _).mp hok
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hsrv
  have hpq : p ≠ q := fun h => hne (by rw [hq, hp, h])
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · -- `p` is above `q`: it was cooling down when `q` last answered and has failed since
    obtain ⟨s, hs, hcs, -, hafter⟩ := server_spec e _ hq
    have hls := strict_lastSeen_of_blocked cd e (blocked_of_call cd e hcs hlt)
    refine ⟨p, hp, ?_, hup⟩
    apply lastSeen_false_of e _ hs.le hls
    intro x hx1 hx2 hcx
    rcases Nat.eq_or_lt_of_le hx1 with hx | hx
    · subst hx
      rw [hcs] at hcx
      exact absurd (Option.some.inj hcx) (ne_of_gt hlt)
    · have := hafter x hx hx2
      simpa [okAt, hcx, outcome] using this
  · -- `q` is above `p`: it is cooling down now, so it has failed since it answered
    exact absurd ⟨q, hq, strict_lastSeen_of_blocked cd e (blocked_of_call cd e hp hlt)⟩ hnf

/-- **Bounded switching under strict order.** Over the first `T` calls, the switches number at
most twice the outage episodes that meet those calls, whatever the cooldown schedule and
however long the run. -/
theorem strict_switches_le (cd : ℕ → ℕ) (e : Env n) (T : ℕ) :
    switches e ((strictOrder cd).call e) T ≤ 2 * episodes e T := by
  cases T with
  | zero => simp [switches]
  | succ T =>
    have hpot := switches_add_le e ((strictOrder cd).call e) (T + 1)
    have h2 : Nat.count (fun t => SwitchAt e ((strictOrder cd).call e) t ∧
        ¬ ServerFailed e ((strictOrder cd).call e) t) (T + 1) ≤
        Nat.count (fun t => ∃ i, SeenUp e ((strictOrder cd).call e) i t) (T + 1) :=
      Nat.count_mono_left fun t _ h => strict_switch_seenUp cd e t h
    have h3 := count_seenDown_le e ((strictOrder cd).call e) T
    have h4 := count_seenUp_le e ((strictOrder cd).call e) T
    have h5 : ∑ i, (Nat.count (GoesDown e i) T + Nat.count (ComesUp e i) T) ≤
        ∑ i, 2 * Nat.count (StartsOutage e i) (T + 1) :=
      sum_le_sum fun i _ => by have := flips_le e i T; omega
    rw [sum_add_distrib, ← mul_sum] at h5
    unfold episodes
    omega

theorem sticky_state_succ [NeZero n] (e : Env n) (t : ℕ) :
    sticky.state e (t + 1) =
      if e.up t (sticky.state e t) then sticky.state e t else sticky.state e t + 1 := rfl

theorem sticky_call [NeZero n] (e : Env n) (t : ℕ) : sticky.call e t = some (sticky.state e t) :=
  rfl

/-- The sticky policy leaves the provider that answered last only after that provider fails. -/
theorem sticky_serverFailed [NeZero n] (e : Env n) (t : ℕ) (h : SwitchAt e (sticky.call e) t) :
    ServerFailed e (sticky.call e) t := by
  obtain ⟨-, hsrv, hne⟩ := h
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hsrv
  obtain ⟨s, hs, hcs, hoks, hafter⟩ := server_spec e _ hq
  refine ⟨q, hq, ?_⟩
  have hstate : sticky.state e s = q := Option.some.inj hcs
  have hclaim : ∀ y, s + 1 ≤ y → y ≤ t →
      sticky.state e y = q ∨ lastSeen e (sticky.call e) q y = some false := by
    intro y hy1 hy2
    induction y with
    | zero => omega
    | succ y ih =>
      rcases Nat.eq_or_lt_of_le hy1 with hy | hy
      · left
        have : y = s := by omega
        subst this
        have hup : e.up y q = true := by simpa [okAt, hcs, outcome] using hoks
        rw [sticky_state_succ, hstate]
        simp [hup]
      · have hfail : okAt e (sticky.call e) y = false := hafter y (by omega) (by omega)
        right
        rw [lastSeen_succ]
        rcases ih (by omega) (by omega) with h | h
        · have hcy : sticky.call e y = some q := by rw [sticky_call, h]
          rw [ite_eq_left hcy]
          simpa [okAt, hcy, outcome] using hfail
        · split_ifs with hcy
          · simpa [okAt, hcy, outcome] using hfail
          · exact h
  rcases hclaim t (by omega) le_rfl with h | h
  · exact absurd (by rw [hq, sticky_call, h]) hne
  · exact h

/-- **Switching under the sticky policy**: at most one switch per outage episode. -/
theorem sticky_switches_le [NeZero n] (e : Env n) (T : ℕ) :
    switches e (sticky.call e) T ≤ episodes e T := by
  cases T with
  | zero => simp [switches]
  | succ T =>
    have hpot := switches_add_le e (sticky.call e) (T + 1)
    have h0 : Nat.count (fun t => SwitchAt e (sticky.call e) t ∧
        ¬ ServerFailed e (sticky.call e) t) (T + 1) = 0 :=
      Nat.count_iff_forall_not.mpr fun t _ h => h.2 (sticky_serverFailed e t h.1)
    have h3 := count_seenDown_le e (sticky.call e) T
    have h5 : ∑ i, Nat.count (GoesDown e i) T ≤ ∑ i, Nat.count (StartsOutage e i) (T + 1) :=
      sum_le_sum fun i _ => goesDown_le e i T
    unfold episodes
    omega

/-- Every provider is up at every call. -/
def allUp : Env n := ⟨fun _ _ => true⟩

theorem mod_succ_ne (m t : ℕ) (hm : 2 ≤ m) : (t + 1) % m ≠ t % m := by
  intro h
  have ha : t % m < m := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)] at h
  rcases Nat.lt_or_ge (t % m + 1) m with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h
    omega
  · have h2 : t % m + 1 = m := by omega
    rw [h2, Nat.mod_self] at h
    omega

/-- **Round-robin switches on every call**: with every provider up, every call after the first
is a switch, although there is no outage at all. -/
theorem roundRobin_switches [NeZero n] (hn : 2 ≤ n) (T : ℕ) :
    switches allUp (roundRobin.call (allUp (n := n))) (T + 1) = T ∧ episodes (allUp (n := n)) T = 0 := by
  have hsw : ∀ t, SwitchAt allUp (roundRobin.call (allUp (n := n))) t ↔ 0 < t := by
    intro t
    constructor
    · rintro ⟨-, hsrv, -⟩
      cases t with
      | zero => simp [server] at hsrv
      | succ t => omega
    · intro ht
      obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      refine ⟨rfl, ?_, ?_⟩
      · simp [server_succ, okAt, outcome, allUp, roundRobin, Policy.call]
      · simp only [server_succ, okAt, outcome, allUp, roundRobin, Policy.call, ite_true,
          ne_eq, Option.some.injEq]
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_ofNat] at this
        exact mod_succ_ne n t hn this.symm
  refine ⟨?_, ?_⟩
  · unfold switches
    induction T with
    | zero => simp [Nat.count_succ, hsw]
    | succ T ih => rw [Nat.count_succ, ih]; simp [hsw]
  · refine sum_eq_zero fun i _ => Nat.count_iff_forall_not.mpr fun t _ h => ?_
    simp [StartsOutage, allUp] at h

/-! ### Availability of the sticky policy, and the no-fallback rule -/

/-- **Availability under the sticky policy.** If some provider is up for `n` consecutive
calls, one of them succeeds: each failure moves the agent one provider on. -/
theorem sticky_available [NeZero n] (e : Env n) (j : Fin n) (t₀ : ℕ)
    (hup : ∀ t, t₀ ≤ t → t < t₀ + n → e.up t j = true) :
    ∃ t, t₀ ≤ t ∧ t < t₀ + n ∧ okAt e (sticky.call e) t = true := by
  by_contra hno
  push Not at hno
  have hfail : ∀ k, k < n → e.up (t₀ + k) (sticky.state e (t₀ + k)) = false := by
    intro k hk
    have := hno (t₀ + k) (by omega) (by omega)
    simpa [okAt, sticky_call, outcome] using this
  -- each failure moves the agent one provider on
  have hpos : ∀ k, k ≤ n →
      (sticky.state e (t₀ + k) : ℕ) = ((sticky.state e t₀ : ℕ) + k) % n := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_eq_of_lt (sticky.state e t₀).isLt]
    | succ k ih =>
      rw [← Nat.add_assoc, sticky_state_succ, hfail k (by omega)]
      simp only [Bool.false_eq_true, ite_false]
      rw [Fin.val_add, ih (by omega), Fin.val_one', ← Nat.add_mod, Nat.add_assoc]
  -- so it reaches `j` within `n` calls
  have hs := (sticky.state e t₀).isLt
  have hj := j.isLt
  set k := ((j : ℕ) + n - (sticky.state e t₀ : ℕ)) % n with hk
  have hkn : k < n := Nat.mod_lt _ (by omega)
  have hd : sticky.state e (t₀ + k) = j := by
    apply Fin.ext
    rw [hpos k hkn.le, hk, Nat.add_mod_mod,
      show (sticky.state e t₀ : ℕ) + ((j : ℕ) + n - (sticky.state e t₀ : ℕ)) = (j : ℕ) + n by
        omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have := hfail k hkn
  rw [hd, hup _ (by omega) (by omega)] at this
  exact Bool.noConfusion this

theorem primaryOnly_call [NeZero n] (e : Env n) (t : ℕ) : primaryOnly.call e t = some 0 := rfl

/-- The primary is down for good; every other provider is up. -/
def primaryOut [NeZero n] : Env n := ⟨fun _ i => decide (i ≠ 0)⟩


/-- **No fallback stalls for good.** When the primary is down for good, every call of the
no-fallback rule fails, although every other provider is up at every call. -/
theorem primaryOnly_stalls [NeZero n] (T : ℕ) :
    (∀ t, okAt primaryOut (primaryOnly.call (primaryOut (n := n))) t = false) ∧
      stalls primaryOut (primaryOnly.call (primaryOut (n := n))) T = T := by
  have h : ∀ t, okAt primaryOut (primaryOnly.call (primaryOut (n := n))) t = false := fun t => by
    simp [okAt, primaryOnly_call, outcome, primaryOut]
  refine ⟨h, ?_⟩
  unfold stalls
  simp [h]

/-- **Availability separates the policies.** With at least two providers and the primary down
for good: the no-fallback rule fails every call; P1 (cooldown `K ≥ n - 1`) succeeds within
every `K + n` consecutive calls; the sticky policy within every `n`. -/
theorem availability_separation [NeZero n] (hn : 2 ≤ n) (K : ℕ) (hK : n ≤ K + 1) (t₀ : ℕ) :
    (∀ t, okAt primaryOut (primaryOnly.call (primaryOut (n := n))) t = false) ∧
    (∃ t, t₀ ≤ t ∧ t < t₀ + K + n ∧
      okAt primaryOut ((cooldown K).call (primaryOut (n := n))) t = true) ∧
    (∃ t, t₀ ≤ t ∧ t < t₀ + n ∧ okAt primaryOut (sticky.call (primaryOut (n := n))) t = true) := by
  have hup : ∀ t, (primaryOut (n := n)).up t ⟨1, by omega⟩ = true := fun t => by
    simp [primaryOut]
  exact ⟨(primaryOnly_stalls 0).1,
    cooldown_available K hK primaryOut ⟨1, by omega⟩ t₀ fun t _ _ => hup t,
    sticky_available primaryOut ⟨1, by omega⟩ t₀ fun t _ _ => hup t⟩

/-! ### Preference separates P1 from the sticky policy -/

/-- The primary fails only call `0`; every provider is up at every other call. -/
def primaryBlip [NeZero n] : Env n := ⟨fun t i => decide (t ≠ 0 ∨ i ≠ 0)⟩

/-- After a failed first call to the primary, the sticky policy stays on provider `1` as long
as provider `1` is up. -/
theorem sticky_stays_of [NeZero n] (hn : 2 ≤ n) (e : Env n) (h0 : e.up 0 0 = false)
    (h1 : ∀ t, e.up (t + 1) ⟨1, by omega⟩ = true) (t : ℕ) :
    sticky.call e (t + 1) = some ⟨1, by omega⟩ := by
  rw [sticky_call]
  congr 1
  induction t with
  | zero =>
    rw [sticky_state_succ]
    have hs0 : sticky.state e 0 = 0 := rfl
    rw [hs0, h0]
    simp only [Bool.false_eq_true, ite_false, zero_add]
    ext
    rw [Fin.val_one', Nat.mod_eq_of_lt hn]
  | succ t ih =>
    rw [sticky_state_succ, ih, h1 t]
    simp

/-- **The sticky policy never returns.** After the primary fails call `0` and is up again
from call `1` on, the sticky policy stays on provider `1` for good. -/
theorem sticky_stays [NeZero n] (hn : 2 ≤ n) (t : ℕ) :
    sticky.call (primaryBlip (n := n)) (t + 1) = some ⟨1, by omega⟩ :=
  sticky_stays_of hn _ (by simp [primaryBlip]) (fun t => by simp [primaryBlip]) t

/-- In that environment the agent spends every call from call `1` on below the primary, which is
up: `T` calls out of the first `T + 1`, with a single recovery. -/
theorem sticky_demoted [NeZero n] (hn : 2 ≤ n) (T : ℕ) :
    demoted primaryBlip (sticky.call (primaryBlip (n := n))) (T + 1) = T ∧
      recoveries (primaryBlip (n := n)) (T + 1) = 1 := by
  refine ⟨?_, ?_⟩
  · have hdem : ∀ t, DemotedAt primaryBlip (sticky.call (primaryBlip (n := n))) t ↔ 0 < t := by
      intro t
      constructor
      · rintro ⟨p, hp, i, hip, -⟩
        rcases t with _ | t
        · have h0 : sticky.call (primaryBlip (n := n)) 0 = some 0 := rfl
          rw [h0] at hp
          cases hp
          simp at hip
        · omega
      · intro ht
        obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        refine ⟨⟨1, by omega⟩, sticky_stays hn t, 0, ?_, by simp [primaryBlip]⟩
        simp [Fin.lt_def]
    unfold demoted
    induction T with
    | zero => simp [Nat.count_succ, hdem]
    | succ T ih => rw [Nat.count_succ, ih]; simp [hdem]
  · unfold recoveries
    rw [sum_eq_single (0 : Fin n)]
    · have hcu : ∀ s, ComesUp (primaryBlip (n := n)) 0 s ↔ s = 0 := by
        intro s
        simp [ComesUp, primaryBlip]
      induction T with
      | zero => simp [Nat.count_succ, hcu]
      | succ T ih => rw [Nat.count_succ, ih]; simp [hcu]
    · intro i _ hi
      refine Nat.count_iff_forall_not.mpr fun s _ h => ?_
      simp [ComesUp, primaryBlip, hi] at h
    · simp

/-- **Preference separates P1 from the sticky policy.** In that environment P1 (cooldown `K`)
spends at most `K` calls below the primary, however long the run, and is back on the primary
from call `K + 1` on; the sticky policy spends every call from call `1` on below it. -/
theorem preference_separation [NeZero n] (hn : 2 ≤ n) (K T : ℕ) :
    demoted primaryBlip ((cooldown K).call (primaryBlip (n := n))) (T + 1) ≤ K ∧
    (∀ t, K + 1 ≤ t → (cooldown K).call (primaryBlip (n := n)) t = some 0) ∧
    demoted primaryBlip (sticky.call (primaryBlip (n := n))) (T + 1) = T := by
  refine ⟨?_, ?_, (sticky_demoted hn T).1⟩
  · have h := strict_demoted_le (fun _ => K) K (fun _ => le_rfl) (primaryBlip (n := n)) (T + 1)
    rw [(sticky_demoted hn T).2, mul_one] at h
    exact h
  · intro t ht
    exact (cooldown_returns K primaryBlip 1 (t + 1) (fun s hs _ => by
      simp [primaryBlip]; omega) t (by omega) (by omega)).1

/-! ### What returning costs: probes -/

/-- Two environments that agree on every provider a policy calls give the same run. -/
theorem Policy.state_congr {σ : Type} (P : Policy n σ) (e e' : Env n) (T : ℕ)
    (h : ∀ t, t < T → ∀ i, P.call e t = some i → e.up t i = e'.up t i) :
    ∀ t, t ≤ T → P.state e t = P.state e' t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (by omega)
    have hc : P.call e' t = P.call e t := by
      unfold Policy.call
      rw [ih']
    rw [Policy.state_succ, Policy.state_succ, ih', hc]
    congr 1
    rcases hct : P.call e t with _ | i
    · rfl
    · exact h t (by omega) i hct

/-- The environment `e` with the primary up from call `a` on. -/
def recoverAt [NeZero n] (e : Env n) (a : ℕ) : Env n :=
  ⟨fun t i => if i = 0 ∧ a ≤ t then true else e.up t i⟩

/-- **A policy cannot tell a recovery it has not probed.** Take any policy that, whenever the
primary is up from some call `r` on, calls it at least once among the calls `r, …, r + R`. Then
in every environment it calls the primary at least once in every `R + 1` consecutive calls. -/
theorem probes_every_window [NeZero n] {σ : Type} (P : Policy n σ) (R : ℕ)
    (hP : ∀ (e : Env n) (r : ℕ), (∀ t, r ≤ t → e.up t 0 = true) →
      ∃ t, r ≤ t ∧ t ≤ r + R ∧ P.call e t = some 0)
    (e : Env n) (a : ℕ) : ∃ t, a ≤ t ∧ t ≤ a + R ∧ P.call e t = some 0 := by
  by_contra hno
  push Not at hno
  have hagree : ∀ t, t < a + R + 1 → ∀ i, P.call e t = some i →
      e.up t i = (recoverAt e a).up t i := by
    intro t ht i hi
    simp only [recoverAt]
    split_ifs with h
    · exfalso
      obtain ⟨rfl, hat⟩ := h
      exact hno t hat (by omega) hi
    · rfl
  have hst := P.state_congr e (recoverAt e a) (a + R + 1) hagree
  obtain ⟨t, h1, h2, h3⟩ := hP (recoverAt e a) a (fun t ht => by simp [recoverAt, ht])
  have : P.call e t = P.call (recoverAt e a) t := by
    unfold Policy.call
    rw [hst t (by omega)]
  exact hno t h1 h2 (this.trans h3)

/-- **Returning costs probes.** A policy as in `probes_every_window` calls the primary at least
`⌊L / (R + 1)⌋` times among the first `L` calls, in every environment; if the primary is down
at those calls, each of them fails. -/
theorem probes_needed [NeZero n] {σ : Type} (P : Policy n σ) (R : ℕ)
    (hP : ∀ (e : Env n) (r : ℕ), (∀ t, r ≤ t → e.up t 0 = true) →
      ∃ t, r ≤ t ∧ t ≤ r + R ∧ P.call e t = some 0)
    (e : Env n) (L : ℕ) :
    L / (R + 1) ≤ Nat.count (fun t => P.call e t = some 0) L ∧
      ((∀ t, t < L → e.up t 0 = false) → L / (R + 1) ≤ stalls e (P.call e) L) := by
  have hwin := probes_every_window P R hP e
  choose f hf1 hf2 hf3 using hwin
  have hcount : L / (R + 1) ≤ Nat.count (fun t => P.call e t = some 0) L := by
    rw [Nat.count_eq_card_filter_range]
    have hmaps : Set.MapsTo (fun k => f (k * (R + 1))) (range (L / (R + 1)) : Set ℕ)
        (({t ∈ range L | P.call e t = some 0} : Finset ℕ) : Set ℕ) := by
      intro k hk
      rw [Finset.mem_coe, mem_range] at hk
      rw [Finset.mem_coe, mem_filter, mem_range]
      refine ⟨?_, hf3 _⟩
      show f (k * (R + 1)) < L
      have h1 := hf2 (k * (R + 1))
      have h2 : (k + 1) * (R + 1) ≤ L / (R + 1) * (R + 1) := Nat.mul_le_mul_right _ hk
      have h3 : L / (R + 1) * (R + 1) ≤ L := Nat.div_mul_le_self L (R + 1)
      have h4 : (k + 1) * (R + 1) = k * (R + 1) + R + 1 := by ring
      omega
    have hinj : Set.InjOn (fun k => f (k * (R + 1))) (range (L / (R + 1)) : Set ℕ) := by
      intro k₁ _ k₂ _ heq
      simp only at heq
      have a1 := hf1 (k₁ * (R + 1))
      have b1 := hf2 (k₁ * (R + 1))
      have a2 := hf1 (k₂ * (R + 1))
      have b2 := hf2 (k₂ * (R + 1))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (k₁ + 1) * (R + 1) ≤ k₂ * (R + 1) := Nat.mul_le_mul_right _ hlt
        have h4 : (k₁ + 1) * (R + 1) = k₁ * (R + 1) + R + 1 := by ring
        omega
      · have : (k₂ + 1) * (R + 1) ≤ k₁ * (R + 1) := Nat.mul_le_mul_right _ hlt
        have h4 : (k₂ + 1) * (R + 1) = k₂ * (R + 1) + R + 1 := by ring
        omega
    simpa using card_le_card_of_injOn _ hmaps hinj
  refine ⟨hcount, fun hdown => hcount.trans (Nat.count_mono_left fun t ht hc => ?_)⟩
  simp [okAt, hc, outcome, hdown t ht]

/-- P1 returns within `K` calls in the sense of `probes_needed`. -/
theorem cooldown_returns_within [NeZero n] (K : ℕ) (e : Env n) (r : ℕ)
    (hup : ∀ t, r ≤ t → e.up t 0 = true) :
    ∃ t, r ≤ t ∧ t ≤ r + K ∧ (cooldown K).call e t = some 0 :=
  ⟨r + K, by omega, le_rfl,
    (cooldown_returns K e r 1 (fun t h _ => hup t h) (r + K) le_rfl (by omega)).1⟩

theorem count_dvd (k L : ℕ) : Nat.count (fun t => (k + 1) ∣ t) L = (L + k) / (k + 1) := by
  induction L with
  | zero => simp [Nat.div_eq_of_lt (Nat.lt_succ_self k)]
  | succ L ih =>
    have hiff : (k + 1 ∣ L + k + 1) ↔ (k + 1 ∣ L) := by
      rw [show L + k + 1 = L + (k + 1) by ring]
      exact Nat.dvd_add_self_right
    rw [Nat.count_succ, ih, show L + 1 + k = L + k + 1 by ring, Nat.succ_div]
    simp only [hiff]

/-- In `primaryOut`, under strict order, providers other than the primary never cool down. -/
theorem primaryOut_ready [NeZero n] (cd : ℕ → ℕ) (t : ℕ) (j : Fin n) (hj : j ≠ 0) :
    ready cd primaryOut t j = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ready_succ_of_not cd primaryOut (by rintro ⟨-, h⟩; simp [primaryOut, hj] at h), ih]

/-- **P1's probes in a long outage.** With the primary down for good (and the others up), P1
with cooldown `K` calls the primary exactly at the calls `0, K + 1, 2 (K + 1), …`, and provider
`1` at every other call. -/
theorem cooldown_primaryOut_call [NeZero n] (hn : 2 ≤ n) (K t : ℕ) :
    (cooldown K).call (primaryOut (n := n)) t =
      if (K + 1) ∣ t then some 0 else some ⟨1, by omega⟩ := by
  set e : Env n := primaryOut
  -- the primary's ready call along the run
  have hstep : ∀ B i, i < K + 1 →
      ready (fun _ => K) e (B + i) 0 = (if i = 0 then B else B + K + 1) →
      ready (fun _ => K) e (B + i + 1) 0 = B + K + 1 := by
    intro B i hi h
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl] at h
      have hc : (strictOrder fun _ => K).call e (B + 0) = some 0 := by
        obtain ⟨p, hp, hp0⟩ := call_le_of_ready (fun _ => K) e (t := B + 0) (j := 0) (by omega)
        rw [hp, le_antisymm hp0 (Fin.zero_le p)]
      rw [ready_succ_of_fail _ e hc (by simp [e, primaryOut])]
      omega
    · rw [ite_eq_right hi0] at h
      rw [ready_succ_of_not _ e (fun h' => not_call_of_blocked _ e (by omega) h'.1), h]
  have hinv : ∀ m i, i ≤ K → ready (fun _ => K) e (m * (K + 1) + i) 0 =
      if i = 0 then m * (K + 1) else m * (K + 1) + K + 1 := by
    intro m
    induction m with
    | zero =>
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc, hstep _ i (by omega) (ih (by omega)),
          ite_eq_right (Nat.add_one_ne_zero i)]
    | succ m ihm =>
      intro i hi
      induction i with
      | zero =>
        have := hstep (m * (K + 1)) K (by omega) (ihm K le_rfl)
        rw [show (m + 1) * (K + 1) = m * (K + 1) + K + 1 by ring, ite_eq_left rfl, Nat.add_zero]
        exact this
      | succ i ih =>
        rw [← Nat.add_assoc, hstep _ i (by omega) (ih (by omega)),
          ite_eq_right (Nat.add_one_ne_zero i)]
  have hdecomp := Nat.div_add_mod' t (K + 1)
  have hmod : t % (K + 1) ≤ K := Nat.lt_succ_iff.mp (Nat.mod_lt t (Nat.succ_pos K))
  have hr := hinv (t / (K + 1)) (t % (K + 1)) hmod
  rw [hdecomp] at hr
  show (strictOrder fun _ => K).call e t = _
  by_cases hdvd : (K + 1) ∣ t
  · have hm : t % (K + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [ite_eq_left hm] at hr
    obtain ⟨p, hp, hp0⟩ := call_le_of_ready (fun _ => K) e (t := t) (j := 0) (by omega)
    rw [ite_eq_left hdvd, hp, le_antisymm hp0 (Fin.zero_le p)]
  · have hm : t % (K + 1) ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
    rw [ite_eq_right hm] at hr
    have hblk : t < ready (fun _ => K) e t 0 := by omega
    have h1 : ready (fun _ => K) e t ⟨1, by omega⟩ ≤ t := by
      rw [primaryOut_ready _ t _ (by simp)]
      omega
    obtain ⟨p, hp, hp1⟩ := call_le_of_ready (fun _ => K) e (t := t) h1
    have hp0 : p ≠ 0 := fun h => not_call_of_blocked _ e hblk (h ▸ hp)
    rw [ite_eq_right hdvd, hp]
    congr 1
    apply Fin.ext
    have h1' : (p : ℕ) ≤ 1 := hp1
    have h0' : (p : ℕ) ≠ 0 := fun h => hp0 (Fin.ext h)
    show (p : ℕ) = 1
    omega

/-- **P1 meets the probe bound.** In `primaryOut`, over the first `T` calls, P1 with cooldown
`K ≥ 1` fails exactly `⌈T / (K + 1)⌉ = (T + K) / (K + 1)` calls (its probes of the primary),
makes no switch, and changes provider at least as often as it probes; the outage is one
episode. -/
theorem cooldown_primaryOut_counts [NeZero n] (hn : 2 ≤ n) (K T : ℕ) (hK : 1 ≤ K) :
    stalls primaryOut ((cooldown K).call (primaryOut (n := n))) T = (T + K) / (K + 1) ∧
    switches primaryOut ((cooldown K).call (primaryOut (n := n))) T = 0 ∧
    (T + K) / (K + 1) ≤ changes ((cooldown K).call (primaryOut (n := n))) T ∧
    episodes (primaryOut (n := n)) (T + 1) = 1 := by
  set c := (cooldown K).call (primaryOut (n := n)) with hc
  have hcall := cooldown_primaryOut_call hn K
  have hup1 : ∀ t, (primaryOut (n := n)).up t ⟨1, by omega⟩ = true := fun t => by
    simp [primaryOut]
  have hok : ∀ t, okAt primaryOut c t = false ↔ (K + 1) ∣ t := by
    intro t
    show outcome primaryOut t (c t) = false ↔ _
    rw [hc, hcall t]
    by_cases hdvd : (K + 1) ∣ t
    · rw [ite_eq_left hdvd]
      simp [outcome, primaryOut, hdvd]
    · rw [ite_eq_right hdvd]
      simp [outcome, hup1 t, hdvd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← count_dvd K T]
    exact le_antisymm (Nat.count_mono_left fun t _ h => (hok t).mp h)
      (Nat.count_mono_left fun t _ h => (hok t).mpr h)
  · -- every success is on provider `1`, so the provider that answered last is provider `1`
    have hsrv : ∀ t, server primaryOut c t = none ∨ server primaryOut c t = some ⟨1, by omega⟩ := by
      intro t
      induction t with
      | zero => left; rfl
      | succ t ih =>
        rw [server_succ]
        by_cases h : okAt primaryOut c t = true
        · right
          rw [ite_eq_left h]
          have hnd : ¬ (K + 1) ∣ t := fun hd => by simp [(hok t).mpr hd] at h
          rw [hc, hcall t, ite_eq_right hnd]
        · rw [ite_eq_right h]
          exact ih
    refine Nat.count_iff_forall_not.mpr fun t _ ⟨h1, h2, h3⟩ => ?_
    have hnd : ¬ (K + 1) ∣ t := fun hd => by simp [(hok t).mpr hd] at h1
    rcases hsrv t with h | h
    · exact h2 h
    · exact h3 (by rw [h, hc, hcall t, ite_eq_right hnd])
  · rw [← count_dvd K T]
    refine Nat.count_mono_left fun t _ hd => ?_
    have hnd : ¬ (K + 1) ∣ (t + 1) := by
      intro h
      have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right hd).mp h)
      omega
    rw [hc, hcall t, hcall (t + 1), ite_eq_left hd, ite_eq_right hnd]
    simp
  · unfold episodes
    rw [sum_eq_single (0 : Fin n)]
    · have hso : ∀ t, StartsOutage (primaryOut (n := n)) 0 t ↔ t = 0 := by
        intro t
        simp [StartsOutage, primaryOut]
      induction T with
      | zero => simp [Nat.count_succ, hso]
      | succ T ih => rw [Nat.count_succ, ih]; simp [hso]
    · intro i _ hi
      refine Nat.count_iff_forall_not.mpr fun t _ h => ?_
      simp [StartsOutage, primaryOut, hi] at h
    · simp

/-- **P1's cooldown is the optimal probe rate for its return bound.** Every policy that returns
to the primary within `K` calls of its recovery fails at least `⌊T / (K + 1)⌋` of the first `T`
calls while the primary is down; P1 with cooldown `K` fails `⌈T / (K + 1)⌉` of them, at most one
more, and returns within `K` calls. -/
theorem cooldown_probe_optimal [NeZero n] (hn : 2 ≤ n) (K T : ℕ) (hK : 1 ≤ K) {σ : Type}
    (P : Policy n σ)
    (hP : ∀ (e : Env n) (r : ℕ), (∀ t, r ≤ t → e.up t 0 = true) →
      ∃ t, r ≤ t ∧ t ≤ r + K ∧ P.call e t = some 0) :
    T / (K + 1) ≤ stalls primaryOut (P.call (primaryOut (n := n))) T ∧
      stalls primaryOut ((cooldown K).call (primaryOut (n := n))) T = (T + K) / (K + 1) ∧
      (T + K) / (K + 1) ≤ T / (K + 1) + 1 := by
  refine ⟨(probes_needed P K hP primaryOut T).2 fun t _ => by simp [primaryOut],
    (cooldown_primaryOut_counts hn K T hK).1, ?_⟩
  have h1 : (T + K) / (K + 1) ≤ (T + (K + 1)) / (K + 1) := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right T (by omega)] at h1
  exact h1

/-! ### Two providers: the exact availability bound -/

theorem fin_two_cases (p : Fin 2) : p = 0 ∨ p = 1 := by
  fin_cases p <;> simp

/-- **Two providers.** With a cooldown `K ≥ 1`, if either provider is up at `K + 1` consecutive
calls, one of them succeeds (the general bound gives `K + 2`). -/
theorem cooldown_two_available (K : ℕ) (hK : 1 ≤ K) (e : Env 2) (j : Fin 2) (t₀ : ℕ)
    (hup : ∀ t, t₀ ≤ t → t < t₀ + K + 1 → e.up t j = true) :
    ∃ t, t₀ ≤ t ∧ t < t₀ + K + 1 ∧ okAt e ((cooldown K).call e) t = true := by
  rcases fin_two_cases j with rfl | rfl
  · obtain ⟨t, h1, h2, h3⟩ := strict_available (fun _ => K) K K (fun _ => le_rfl)
      (fun _ => le_rfl) e 0 (by simp) t₀ fun t h1 h2 => hup t h1 (by simpa using h2)
    exact ⟨t, h1, by simpa using h2, h3⟩
  by_contra hno
  push Not at hno
  have hfail : ∀ t, t₀ ≤ t → t < t₀ + K + 1 →
      okAt e ((strictOrder fun _ => K).call e) t = false := fun t h1 h2 => by
    have := hno t h1 h2
    simp only [ne_eq, Bool.not_eq_true] at this
    exact this
  -- provider `1` is never called in the window, so its ready call stays put
  have hnot1 : ∀ t, t₀ ≤ t → t < t₀ + K + 1 → (strictOrder fun _ => K).call e t ≠ some 1 := by
    intro t h1 h2 hc
    have := hfail t h1 h2
    simp [okAt, hc, outcome, hup t h1 h2] at this
  have hr1 : ∀ d, d ≤ K + 1 → ready (fun _ => K) e (t₀ + d) 1 = ready (fun _ => K) e t₀ 1 :=
    fun d hd => ready_const _ e t₀ d 1 fun x hx1 hx2 hc => hnot1 x hx1 (by omega) hc.1
  -- at call `t₀ + K` provider `1` is ready, so that call goes to the primary
  have hrK : ready (fun _ => K) e (t₀ + K) 1 ≤ t₀ + K := by
    rw [hr1 K (by omega)]
    exact ready_le _ e K (fun _ => le_rfl) t₀ 1
  obtain ⟨p, hp, -⟩ := call_le_of_ready (fun _ => K) e hrK
  have hp0 : p = 0 := by
    rcases fin_two_cases p with h | h
    · exact h
    · exact absurd (h ▸ hp) (hnot1 _ (by omega) (by omega))
  subst hp0
  -- the primary was cooling down at call `t₀ + K - 1`: had it been ready, it would have been
  -- called, have failed, and still be cooling down at call `t₀ + K`
  have hblk0 : t₀ + K - 1 < ready (fun _ => K) e (t₀ + K - 1) 0 := by
    by_contra hle
    push Not at hle
    obtain ⟨q, hq, hq0⟩ := call_le_of_ready (fun _ => K) e hle
    have hq0' : q = 0 := le_antisymm hq0 (Fin.zero_le q)
    subst hq0'
    have hf : e.up (t₀ + K - 1) 0 = false := by
      have := hfail (t₀ + K - 1) (by omega) (by omega)
      simpa [okAt, hq, outcome] using this
    have hge := ready_succ_ge _ e K (fun _ => le_rfl) hq hf
    rw [show t₀ + K - 1 + 1 = t₀ + K by omega] at hge
    have := ready_of_call _ e hp
    omega
  have hstay : ready (fun _ => K) e (t₀ + K) 0 = ready (fun _ => K) e (t₀ + K - 1) 0 := by
    have := ready_succ_of_not _ e (t := t₀ + K - 1) (i := 0)
      (fun h => not_call_of_blocked _ e hblk0 h.1)
    rwa [show t₀ + K - 1 + 1 = t₀ + K by omega] at this
  -- so the primary's last failure was at call `t₀ - 1`
  obtain ⟨f, hf, hcf, hdf, hrf⟩ := last_failure _ e hblk0
  have hrf' := ready_succ_of_fail _ e hcf hdf
  have hready := ready_of_call _ e hp
  have hft : f + 1 = t₀ := by omega
  -- then provider `1` was not called at `t₀ - 1` and is ready by call `t₀ + K - 1`
  have hr1' : ready (fun _ => K) e t₀ 1 ≤ t₀ + K - 1 := by
    have h1 := ready_succ_of_not _ e (t := f) (i := 1) (fun h => by
      rw [hcf] at h
      exact absurd (Option.some.inj h.1) (by decide))
    rw [hft] at h1
    have h2 := ready_le _ e K (fun _ => le_rfl) f 1
    omega
  have hrK1 : ready (fun _ => K) e (t₀ + K - 1) 1 ≤ t₀ + K - 1 := by
    rw [show t₀ + K - 1 = t₀ + (K - 1) by omega, hr1 (K - 1) (by omega)]
    omega
  obtain ⟨q, hq, -⟩ := call_le_of_ready (fun _ => K) e hrK1
  rcases fin_two_cases q with h | h
  · subst h
    exact not_call_of_blocked _ e hblk0 hq
  · subst h
    exact hnot1 _ (by omega) (by omega) hq

/-! ### Doubling cooldown -/

theorem backoff_bounds (K Kmax : ℕ) (h : K ≤ Kmax) (k : ℕ) :
    K ≤ min (K * 2 ^ (k - 1)) Kmax ∧ min (K * 2 ^ (k - 1)) Kmax ≤ Kmax := by
  refine ⟨le_min (Nat.le_mul_of_pos_right K (Nat.two_pow_pos _)) h, min_le_right _ _⟩

/-- **The doubling cooldown keeps the guarantees, with `Kmax` in place of `K`.** For
`K ≤ Kmax`: if a provider `j ≤ K` is up at `Kmax + j + 1` consecutive calls, one succeeds;
switches are at most twice the outage episodes; calls below an up provider are at most `Kmax`
per recovery; and the primary is called again within `Kmax` calls of its recovery. -/
theorem backoff_guarantees [NeZero n] (K Kmax : ℕ) (h : K ≤ Kmax) (e : Env n) (T : ℕ) :
    (∀ (j : Fin n), (j : ℕ) ≤ K → ∀ t₀, (∀ t, t₀ ≤ t → t < t₀ + Kmax + j + 1 → e.up t j = true) →
      ∃ t, t₀ ≤ t ∧ t < t₀ + Kmax + j + 1 ∧ okAt e ((backoff K Kmax).call e) t = true) ∧
    switches e ((backoff K Kmax).call e) T ≤ 2 * episodes e T ∧
    demoted e ((backoff K Kmax).call e) T ≤ Kmax * recoveries e T ∧
    (∀ r, (∀ t, r ≤ t → e.up t 0 = true) →
      ∃ t, r ≤ t ∧ t ≤ r + Kmax ∧ (backoff K Kmax).call e t = some 0) := by
  have hmin := fun k => (backoff_bounds K Kmax h k).1
  have hmax := fun k => (backoff_bounds K Kmax h k).2
  refine ⟨fun j hj t₀ hup => strict_available _ K Kmax hmin hmax e j hj t₀ hup,
    strict_switches_le _ e T, strict_demoted_le _ Kmax hmax e T, fun r hup => ?_⟩
  obtain ⟨p, hp, hp0⟩ := strict_prefers _ Kmax hmax e 0 r 1 (fun t h _ => hup t h) (r + Kmax)
    le_rfl (by omega)
  exact ⟨r + Kmax, by omega, le_rfl, by rw [le_antisymm hp0 (Fin.zero_le p)] at hp; exact hp⟩

/-- **Doubling does not beat a fixed cooldown of `Kmax` in the worst case.** Its return time is
`Kmax` (`backoff_guarantees`), so with the primary down for good it fails at least
`⌊L / (Kmax + 1)⌋` of the first `L` calls, while the fixed cooldown `Kmax ≥ 1` fails
`⌈L / (Kmax + 1)⌉` of them, at most one more. -/
theorem backoff_probes [NeZero n] (hn : 2 ≤ n) (K Kmax L : ℕ) (h : K ≤ Kmax) (hK : 1 ≤ Kmax) :
    L / (Kmax + 1) ≤ stalls primaryOut ((backoff K Kmax).call (primaryOut (n := n))) L ∧
      stalls primaryOut ((cooldown Kmax).call (primaryOut (n := n))) L ≤ L / (Kmax + 1) + 1 := by
  refine ⟨(probes_needed (backoff K Kmax) Kmax
    (fun e r hr => (backoff_guarantees K Kmax h e 0).2.2.2 r hr) primaryOut L).2
    fun t _ => by simp [primaryOut], ?_⟩
  have h1 := (cooldown_probe_optimal hn Kmax L hK (cooldown Kmax)
    (fun e r hr => cooldown_returns_within Kmax e r hr)).2
  rw [h1.1]
  exact h1.2

/-! ### An instance: two providers, a cooldown of 4 calls -/

/-- Two providers; the primary fails call `1` only. -/
def flap2 : Env 2 := ⟨fun t i => decide (i = 1 ∨ t ≠ 1)⟩

/-- Two providers; the primary is down for good and the other fails call `1` only. -/
def tight2 : Env 2 := ⟨fun t i => decide (i = 1 ∧ t ≠ 1)⟩

/-- Two providers; the primary is down for the first `a` calls. -/
def outageUntil (a : ℕ) : Env 2 := ⟨fun t i => decide (i = 1 ∨ a ≤ t)⟩

/-- **Availability, `n = 2`, `K = 4`.** P1 succeeds within 5 consecutive calls at which some
provider is up (the general bound `K + n` gives 6), and 5 is attained; the sticky policy within
2, attained; the no-fallback rule never, in an outage of the primary. -/
theorem instance_availability :
    (∀ (e : Env 2) (j : Fin 2) (t₀ : ℕ), (∀ t, t₀ ≤ t → t < t₀ + 5 → e.up t j = true) →
      ∃ t, t₀ ≤ t ∧ t < t₀ + 5 ∧ okAt e ((cooldown 4).call e) t = true) ∧
    (∀ (e : Env 2) (j : Fin 2) (t₀ : ℕ), (∀ t, t₀ ≤ t → t < t₀ + 6 → e.up t j = true) →
      ∃ t, t₀ ≤ t ∧ t < t₀ + 6 ∧ okAt e ((cooldown 4).call e) t = true) ∧
    ((∀ t, 2 ≤ t → tight2.up t 1 = true) ∧
      (∀ k < 4, okAt tight2 ((cooldown 4).call tight2) (2 + k) = false) ∧
      okAt tight2 ((cooldown 4).call tight2) 6 = true) ∧
    (∀ (e : Env 2) (j : Fin 2) (t₀ : ℕ), (∀ t, t₀ ≤ t → t < t₀ + 2 → e.up t j = true) →
      ∃ t, t₀ ≤ t ∧ t < t₀ + 2 ∧ okAt e (sticky.call e) t = true) ∧
    (okAt primaryOut (sticky.call (primaryOut (n := 2))) 0 = false ∧
      okAt primaryOut (sticky.call (primaryOut (n := 2))) 1 = true) ∧
    (∀ t, okAt primaryOut (primaryOnly.call (primaryOut (n := 2))) t = false) := by
  refine ⟨fun e j t₀ h => cooldown_two_available 4 (by norm_num) e j t₀ h,
    fun e j t₀ h => cooldown_available 4 (by norm_num) e j t₀ h, ⟨?_, by decide, by decide⟩,
    fun e j t₀ h => sticky_available e j t₀ h, by decide, (primaryOnly_stalls 0).1⟩
  intro t ht
  simp only [tight2, decide_eq_true_eq, true_and]
  omega

/-- **Switching, `n = 2`, `K = 4`.** In every environment P1 makes at most 2 switches per
outage episode and the sticky policy at most 1. When the primary fails one call, P1 switches
twice (away and back) and the sticky policy once; round-robin switches on all but the first
of 12 calls with no outage at all. -/
theorem instance_switching (e : Env 2) (T : ℕ) :
    switches e ((cooldown 4).call e) T ≤ 2 * episodes e T ∧
    switches e (sticky.call e) T ≤ episodes e T ∧
    (episodes flap2 12 = 1 ∧ switches flap2 ((cooldown 4).call flap2) 12 = 2 ∧
      switches flap2 (sticky.call flap2) 12 = 1) ∧
    (episodes (allUp (n := 2)) 12 = 0 ∧ switches allUp (roundRobin.call (allUp (n := 2))) 12 = 11) :=
  ⟨strict_switches_le _ e T, sticky_switches_le e T, by decide, by decide⟩

/-- **Preference, `n = 2`, `K = 4`.** After the primary fails call `0` only, P1 is back on it
from call `5` on, after 4 calls on the other provider, which is the bound `K` per recovery; the
sticky policy spends 11 of the first 12 calls there, and round-robin half of them even with
both providers up. -/
theorem instance_preference :
    (∀ t, 5 ≤ t → (cooldown 4).call (primaryBlip (n := 2)) t = some 0) ∧
    demoted primaryBlip ((cooldown 4).call (primaryBlip (n := 2))) 12 = 4 ∧
    recoveries (primaryBlip (n := 2)) 12 = 1 ∧
    demoted primaryBlip (sticky.call (primaryBlip (n := 2))) 12 = 11 ∧
    demoted allUp (roundRobin.call (allUp (n := 2))) 12 = 6 :=
  ⟨(preference_separation (n := 2) le_rfl 4 0).2.1, by decide, by decide, by decide, by decide⟩

/-- **Probes, `n = 2`, `K = 4`.** With the primary down for good, P1 fails 20 of the first 100
calls (its probes, `⌈100 / 5⌉`) and makes no switch; every policy that returns to the primary
within 4 calls of a recovery fails at least `⌊100 / 5⌋ = 20` of them. The sticky policy fails
1 and the no-fallback rule all 100. -/
theorem instance_probes {σ : Type} (P : Policy 2 σ)
    (hP : ∀ (e : Env 2) (r : ℕ), (∀ t, r ≤ t → e.up t 0 = true) →
      ∃ t, r ≤ t ∧ t ≤ r + 4 ∧ P.call e t = some 0) :
    stalls primaryOut ((cooldown 4).call (primaryOut (n := 2))) 100 = 20 ∧
    switches primaryOut ((cooldown 4).call (primaryOut (n := 2))) 100 = 0 ∧
    20 ≤ stalls primaryOut (P.call (primaryOut (n := 2))) 100 ∧
    stalls primaryOut (sticky.call (primaryOut (n := 2))) 100 = 1 ∧
    stalls primaryOut (primaryOnly.call (primaryOut (n := 2))) 100 = 100 :=
  ⟨(cooldown_primaryOut_counts le_rfl 4 100 (by norm_num)).1,
    (cooldown_primaryOut_counts le_rfl 4 100 (by norm_num)).2.1,
    (cooldown_probe_optimal le_rfl 4 100 (by norm_num) P hP).1,
    by decide, (primaryOnly_stalls 100).2⟩

/-- The same numbers from explicit runs. -/
theorem instance_runs :
    stalls primaryOut ((cooldown 4).call (primaryOut (n := 2))) 100 = 20 ∧
    switches primaryOut ((cooldown 4).call (primaryOut (n := 2))) 100 = 0 ∧
    changes ((cooldown 4).call (primaryOut (n := 2))) 100 = 40 ∧
    stalls primaryOut (primaryOnly.call (primaryOut (n := 2))) 100 = 100 := by
  decide

/-- **Doubling against fixed cooldowns, `n = 2`.** Over the first 100 calls of an outage of the
primary, the doubling cooldown `1, 2, 4, 8, 16, 16, …` probes 9 times, a fixed cooldown of 16
6 times and a fixed cooldown of 1 50 times. After a one-call failure of the primary the doubling
cooldown and the fixed cooldown of 1 are back after 1 call, the fixed cooldown of 16 after 16.
After a 37-call outage the doubling cooldown takes 16 calls to return, the fixed cooldown of 16
takes 14 and the fixed cooldown of 1 takes 1. -/
theorem instance_backoff :
    (stalls primaryOut ((backoff 1 16).call (primaryOut (n := 2))) 100 = 9 ∧
      stalls primaryOut ((cooldown 16).call (primaryOut (n := 2))) 100 = 6 ∧
      stalls primaryOut ((cooldown 1).call (primaryOut (n := 2))) 100 = 50) ∧
    (demoted primaryBlip ((backoff 1 16).call (primaryBlip (n := 2))) 100 = 1 ∧
      demoted primaryBlip ((cooldown 16).call (primaryBlip (n := 2))) 100 = 16 ∧
      demoted primaryBlip ((cooldown 1).call (primaryBlip (n := 2))) 100 = 1) ∧
    (demoted (outageUntil 37) ((backoff 1 16).call (outageUntil 37)) 100 = 16 ∧
      demoted (outageUntil 37) ((cooldown 16).call (outageUntil 37)) 100 = 14 ∧
      demoted (outageUntil 37) ((cooldown 1).call (outageUntil 37)) 100 = 1) := by
  decide

end Mettapedia.Protocols.ProviderFallback
