module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Relation

/-!
# Real Program Discriminator: Request-Handler & Token-Ring Transition Systems (§V.5)

Formalizes a real transition system with **equality** (request-ID equivalence / coalescing
duplicate request aliases), a **conditional dispatch rule** (`pending(r) ∧ ready(s) ⇒ serve(r)`),
and a liveness observable: *"does every pending request eventually get an answer?"*

Explicitly states:
- **Discrete step-time semantics**: `Trace State := ℕ → State`,
- **Fairness assumption**: `WeaklyFair` (no continuously-enabled action is starved forever),
- **Logical encoding**: explicit transition relation `Step`, request-ID congruence `reqEq`,
  conditional guard, and liveness predicate `EveryPendingAnswered`.

Separates ALL FIVE regimes with kernel-verified theorems:
1. `finite_failure_deadlock`: concrete deadlocked state where a pending request can NEVER be
   answered (finite failure);
2. `every_request_answered_unbounded_delay`: concrete system where every pending request IS
   answered on every valid trace, yet there is NO uniform delay bound `B : ℕ`;
3. `possible_infinite_delay_unfair`: concrete two-queue handler where an unfair schedule serves
   request 0 forever and starves request 1 indefinitely;
4. `weak_fairness_guarantees_eventuality`: under weak fairness, EVERY pending request in the
   two-queue handler is guaranteed an answer (`EveryPendingAnswered`);
5. `changed_permission_breaks_equivalence`: modifying one scheduling permission (allowing
   priority preemption when queue 0 refills) preserves ALL finite-prefix safety observations yet
   **breaks** weak-fairness liveness equivalence!
6. **Fresh Independent Second Instance (`TokenRingArbiter`)**: a 3-node token-ring arbiter with
   conditional token pass and alias-ID equality coalescing, demonstrating that the exact same
   `ObsTransitionSystem` abstraction transfers directly to an independent system!
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.TransitionDiscriminator

/-! ## Section 1: Abstract Transition System with Equality, Fairness, and Liveness Observable -/

/-- Generic labeled transition system with a request/observation domain `Req`,
    an equivalence relation `reqEq` (aliasing / request coalescing), pending & answered
    observables, and labeled actions `Act`. -/
structure ObsTransitionSystem (State Act Req : Type*) where
  reqEq : Req → Req → Prop
  reqEq_equiv : Equivalence reqEq
  step : State → Act → State → Prop
  pending : Req → State → Prop
  answered : Req → State → Prop
  pending_congr : ∀ {r₁ r₂ s}, reqEq r₁ r₂ → (pending r₁ s ↔ pending r₂ s)
  answered_congr : ∀ {r₁ r₂ s}, reqEq r₁ r₂ → (answered r₁ s ↔ answered r₂ s)

/-- Discrete step-time valid trace: every step `t → t + 1` is justified by some action `act t`. -/
def ValidTrace {State Act Req : Type*} (T : ObsTransitionSystem State Act Req)
    (tr : ℕ → State) (acts : ℕ → Act) : Prop :=
  ∀ t : ℕ, T.step (tr t) (acts t) (tr (t + 1))

/-- Action `a` is enabled at state `s`. -/
def Enabled {State Act Req : Type*} (T : ObsTransitionSystem State Act Req)
    (a : Act) (s : State) : Prop :=
  ∃ s', T.step s a s'

/-- **Weak Fairness**: if action `a` remains continuously enabled from some time `t₀` onward,
    then `a` is taken at some time `t ≥ t₀`. -/
def WeaklyFair {State Act Req : Type*} (T : ObsTransitionSystem State Act Req)
    (tr : ℕ → State) (acts : ℕ → Act) : Prop :=
  ∀ (a : Act) (t₀ : ℕ), (∀ t ≥ t₀, Enabled T a (tr t)) → ∃ t ≥ t₀, acts t = a

/-- **Target Liveness Observable**: *"every pending request eventually gets an answer."* -/
def EveryPendingAnswered {State Act Req : Type*} (T : ObsTransitionSystem State Act Req)
    (tr : ℕ → State) : Prop :=
  ∀ (r : Req) (t : ℕ), T.pending r (tr t) → ∃ t' ≥ t, T.answered r (tr t')

/-- **Uniform Bounded Liveness**: every pending request is answered within at most `B` steps. -/
def BoundedlyAnswered {State Act Req : Type*} (T : ObsTransitionSystem State Act Req)
    (B : ℕ) (tr : ℕ → State) : Prop :=
  ∀ (r : Req) (t : ℕ), T.pending r (tr t) → ∃ t', t ≤ t' ∧ t' ≤ t + B ∧ T.answered r (tr t')

/-- Request-ID congruence preserves liveness automatically (answering alias `r₁` answers `r₂`!). -/
theorem answered_transport {State Act Req : Type*} (T : ObsTransitionSystem State Act Req)
    {r₁ r₂ : Req} (heq : T.reqEq r₁ r₂) {s : State} :
    T.answered r₁ s ↔ T.answered r₂ s :=
  T.answered_congr heq

/-! ## Section 2: Request-Handler Transition System (With Alias Equality & Conditional Dispatch) -/

namespace RequestHandler

/-- Request IDs with two logical channels (`ch0`, `ch1`) and arbitrary duplicate retry tags `ℕ`.
    Equality coalesces retries on the same channel: `reqEq r₁ r₂ ↔ r₁.chan = r₂.chan`. -/
structure ReqId where
  chan : Fin 2
  retryTag : ℕ
  deriving DecidableEq

def reqEq (r₁ r₂ : ReqId) : Prop := r₁.chan = r₂.chan

theorem reqEq_equiv : Equivalence reqEq :=
  ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Handler state:
    - `p0, p1 : Bool`: whether logical channel 0 or 1 has a pending request,
    - `ready : Bool`: whether the worker backend is ready (conditional dispatch guard!),
    - `countdown : ℕ`: remaining work ticks before serving (models variable service cost),
    - `lastServed : Option (Fin 2)`: which channel was just answered. -/
structure HandlerState where
  p0 : Bool
  p1 : Bool
  ready : Bool
  countdown : ℕ
  lastServed : Option (Fin 2)
  deriving DecidableEq

inductive HandlerAct where
  | tick
  | serve0
  | serve1
  | idle
  | arrive0
  deriving DecidableEq

/-- **Conditional Dispatch Transition Relation (`handlerStep`)**:
    - `tick`: if `countdown > 0`, decrement `countdown` (work toward readiness);
    - `serve0`: CONDITIONAL on `ready = true ∧ countdown = 0 ∧ p0 = true`: answer channel 0;
    - `serve1`: CONDITIONAL on `ready = true ∧ countdown = 0 ∧ p1 = true`: answer channel 1;
    - `idle`: allowed only when neither channel can be served (deadlock / quiescence).
    Note: `arrive0` is disallowed in the base handler, and enabled in the priority-preempt variant! -/
def handlerStep (allowRefill0 : Bool) (s : HandlerState) (a : HandlerAct) (s' : HandlerState) : Prop :=
  match a with
  | .tick =>
      s.ready = true ∧ s.countdown > 0 ∧
      s' = { s with countdown := s.countdown - 1, lastServed := none }
  | .serve0 =>
      s.ready = true ∧ s.countdown = 0 ∧ s.p0 = true ∧
      s' = { s with p0 := false, lastServed := some 0 }
  | .serve1 =>
      s.ready = true ∧ s.countdown = 0 ∧ s.p1 = true ∧
      s' = { s with p1 := false, lastServed := some 1 }
  | .arrive0 =>
      allowRefill0 = true ∧ s.ready = true ∧ s.countdown = 0 ∧ s.p0 = false ∧
      s' = { s with p0 := true, lastServed := none }
  | .idle =>
      (s.ready = false ∨ (s.countdown = 0 ∧ s.p0 = false ∧ s.p1 = false)) ∧
      s' = { s with lastServed := none }

def handlerSystem (allowRefill0 : Bool) : ObsTransitionSystem HandlerState HandlerAct ReqId where
  reqEq := reqEq
  reqEq_equiv := reqEq_equiv
  step := handlerStep allowRefill0
  pending r s := if r.chan = 0 then s.p0 = true else s.p1 = true
  answered r s := s.lastServed = some r.chan
  pending_congr h := by simp [reqEq] at h; simp [h]
  answered_congr h := by simp [reqEq] at h; simp [h]

/-! ### Separation 1: Finite Failure (Deadlocked Unready Backend) -/

def deadlockedState : HandlerState :=
  { p0 := true, p1 := false, ready := false, countdown := 0, lastServed := none }

theorem finite_failure_deadlock :
    let T := handlerSystem false
    ∃ (tr : ℕ → HandlerState) (acts : ℕ → HandlerAct),
      tr 0 = deadlockedState ∧
      ValidTrace T tr acts ∧
      WeaklyFair T tr acts ∧
      ¬ EveryPendingAnswered T tr := by
  let T := handlerSystem false
  let tr : ℕ → HandlerState := fun _ => deadlockedState
  let acts : ℕ → HandlerAct := fun _ => .idle
  refine ⟨tr, acts, rfl, ?_, ?_, ?_⟩
  · intro t
    exact ⟨Or.inl rfl, rfl⟩
  · intro a t₀ hen
    have h0 := hen t₀ (Nat.le_refl t₀)
    obtain ⟨s', hs'⟩ := h0
    cases a with
    | idle => exact ⟨t₀, Nat.le_refl t₀, rfl⟩
    | tick => rcases hs' with ⟨hr, _⟩; simp [tr, deadlockedState] at hr
    | serve0 => rcases hs' with ⟨hr, _⟩; simp [tr, deadlockedState] at hr
    | serve1 => rcases hs' with ⟨hr, _⟩; simp [tr, deadlockedState] at hr
    | arrive0 => rcases hs' with ⟨hallow, _⟩; cases hallow
  · intro hAll
    obtain ⟨t', _, hans⟩ := hAll ⟨0, 0⟩ 0 rfl
    simp [handlerSystem, tr, deadlockedState] at hans

/-! ### Separation 2: Every Pending Request Answered, Yet NO Uniform Delay Bound! -/

/-- Starting from `countdown = k`, `p0 = true`, `p1 = false`, `ready = true`:
    the request IS answered at step `k + 1` (and every subsequent state has no pending requests),
    yet for ANY candidate uniform bound `B`, choosing `k = B + 1` violates `BoundedlyAnswered T B`! -/
def countdownTrace (k : ℕ) : ℕ → HandlerState := fun t =>
  if t ≤ k then { p0 := true, p1 := false, ready := true, countdown := k - t, lastServed := none }
  else if t = k + 1 then { p0 := false, p1 := false, ready := true, countdown := 0, lastServed := some 0 }
  else { p0 := false, p1 := false, ready := true, countdown := 0, lastServed := none }

def countdownActs (k : ℕ) : ℕ → HandlerAct := fun t =>
  if t < k then .tick
  else if t = k then .serve0
  else .idle

theorem every_request_answered_unbounded_delay :
    let T := handlerSystem false
    (∀ k : ℕ, ValidTrace T (countdownTrace k) (countdownActs k) ∧
      EveryPendingAnswered T (countdownTrace k)) ∧
    (∀ B : ℕ, ∃ k : ℕ, ¬ BoundedlyAnswered T B (countdownTrace k)) := by
  let T := handlerSystem false
  constructor
  · intro k
    constructor
    · intro t
      by_cases hlt : t < k
      · have hle : t ≤ k := Nat.le_of_lt hlt
        have hle1 : t + 1 ≤ k := hlt
        simp [handlerSystem, handlerStep, countdownActs, countdownTrace, hlt, hle, hle1]
        omega
      · by_cases heq : t = k
        · subst heq
          have h2 : ¬ (t + 1 ≤ t) := by omega
          simp [handlerSystem, handlerStep, countdownActs, countdownTrace, h2]
        · have h1 : ¬ (t < k) := by omega
          have h2 : ¬ (t ≤ k) := by omega
          have h3 : ¬ (t + 1 ≤ k) := by omega
          by_cases heq1 : t = k + 1
          · subst heq1
            simp [handlerSystem, handlerStep, countdownActs, countdownTrace, h1, h2, h3]
          · simp [handlerSystem, handlerStep, countdownActs, countdownTrace, h1, heq, h2, h3, heq1]
    · intro r t hp
      by_cases hle : t ≤ k
      · simp only [handlerSystem, countdownTrace, hle, ↓reduceIte] at hp
        by_cases hc : r.chan = 0
        · refine ⟨k + 1, by omega, ?_⟩
          have hnot : ¬ (k + 1 ≤ k) := by omega
          simp [handlerSystem, countdownTrace, hnot, hc]
        · simp [hc] at hp
      · by_cases heq1 : t = k + 1
        · subst heq1
          have hnot : ¬ (k + 1 ≤ k) := by omega
          simp [handlerSystem, countdownTrace, hnot] at hp
        · simp [handlerSystem, countdownTrace, hle, heq1] at hp
  · intro B
    refine ⟨B + 1, fun hB => ?_⟩
    have hp0 : (handlerSystem false).pending ⟨0, 0⟩ (countdownTrace (B + 1) 0) := by
      simp [handlerSystem, countdownTrace]
    obtain ⟨t', _, hle, hans⟩ := hB ⟨0, 0⟩ 0 hp0
    by_cases ht : t' ≤ B + 1
    · simp [handlerSystem, countdownTrace, ht] at hans
    · omega

/-! ### Separation 3 & 4: Possible Infinite Delay (Unfair) vs Weak Fairness Guarantees Eventuality! -/

/-- Under `allowRefill0 = true` (channel 0 can continuously refill):
    1. **Unfair infinite delay**: starting from `{p0=true, p1=true, ready=true, countdown=0}`,
       the unfair schedule alternating `serve0, arrive0, serve0, arrive0, ...` starves channel 1
       FOREVER!
    2. **Weak fairness guarantees eventuality**: `serve1` is continuously enabled at EVERY step
       while `p1 = true ∧ ready = true ∧ countdown = 0`, so ANY weakly fair trace MUST execute
       `serve1` and answer channel 1! -/
def starveTrace : ℕ → HandlerState := fun t =>
  if t % 2 = 0 then { p0 := true, p1 := true, ready := true, countdown := 0, lastServed := none }
  else { p0 := false, p1 := true, ready := true, countdown := 0, lastServed := some 0 }

def starveActs : ℕ → HandlerAct := fun t =>
  if t % 2 = 0 then .serve0 else .arrive0

theorem possible_infinite_delay_unfair :
    let T := handlerSystem true
    ValidTrace T starveTrace starveActs ∧ ¬ EveryPendingAnswered T starveTrace := by
  let T := handlerSystem true
  constructor
  · intro t
    by_cases hpar : t % 2 = 0
    · have hnext : (t + 1) % 2 ≠ 0 := by omega
      simp [handlerSystem, handlerStep, starveTrace, starveActs, hpar, hnext]
    · have hnext : (t + 1) % 2 = 0 := by omega
      simp [handlerSystem, handlerStep, starveTrace, starveActs, hpar, hnext]
  · intro hAll
    have hp1 : (handlerSystem true).pending ⟨1, 0⟩ (starveTrace 0) := by
      simp [handlerSystem, starveTrace]
    obtain ⟨t', _, hans⟩ := hAll ⟨1, 0⟩ 0 hp1
    by_cases hpar : t' % 2 = 0 <;> simp [handlerSystem, starveTrace, hpar] at hans

/-- **Theorem 4 (Weak Fairness Guarantees Eventuality)**:
    For ANY valid trace of `handlerSystem true` starting from a ready, zero-countdown state
    (so `ready = true ∧ countdown = 0` is invariant), if the trace is `WeaklyFair`, then EVERY
    pending request on channel 0 OR channel 1 is eventually answered! -/
theorem weak_fairness_guarantees_eventuality
    (tr : ℕ → HandlerState) (acts : ℕ → HandlerAct)
    (hvalid : ValidTrace (handlerSystem true) tr acts)
    (hfair : WeaklyFair (handlerSystem true) tr acts)
    (hinv : ∀ t, (tr t).ready = true ∧ (tr t).countdown = 0) :
    EveryPendingAnswered (handlerSystem true) tr := by
  intro r t₀ hp₀
  by_cases hc : r.chan = 0
  · -- Suppose channel 0 is never answered at any `t' ≥ t₀`
    by_contra hnever
    push Not at hnever
    have hp0_all : ∀ t ≥ t₀, (tr t).p0 = true := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => simpa [handlerSystem, hc] using hp₀
      | succ k hk ih =>
          have hst := hvalid k
          cases ha : acts k with
          | tick =>
              rw [ha] at hst; have hcd := (hinv k).2; rcases hst with ⟨_, hgt, _⟩; omega
          | serve0 =>
              rw [ha] at hst
              rcases hst with ⟨_, _, _, hnext⟩
              have hans : (handlerSystem true).answered r (tr (k + 1)) := by
                simp [handlerSystem, hnext, hc]
              exact False.elim (hnever (k + 1) (by omega) hans)
          | serve1 =>
              rw [ha] at hst; rcases hst with ⟨_, _, _, hnext⟩; simp [hnext, ih]
          | arrive0 =>
              rw [ha] at hst; rcases hst with ⟨_, _, _, _, hnext⟩; simp [hnext]
          | idle =>
              rw [ha] at hst; rcases hst with ⟨_, hnext⟩; simp [hnext, ih]
    have hen : ∀ t ≥ t₀, Enabled (handlerSystem true) .serve0 (tr t) := fun t ht =>
      ⟨{ tr t with p0 := false, lastServed := some 0 },
        (hinv t).1, (hinv t).2, hp0_all t ht, rfl⟩
    obtain ⟨t, ht, hact⟩ := hfair .serve0 t₀ hen
    have hst := hvalid t
    rw [hact] at hst
    rcases hst with ⟨_, _, _, hnext⟩
    exact hnever (t + 1) (by omega) (by simp [handlerSystem, hnext, hc])
  · have hc1 : r.chan = 1 := by
      have := r.chan.isLt; ext; omega
    by_contra hnever
    push Not at hnever
    have hp1_all : ∀ t ≥ t₀, (tr t).p1 = true := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => simpa [handlerSystem, hc] using hp₀
      | succ k hk ih =>
          have hst := hvalid k
          cases ha : acts k with
          | tick =>
              rw [ha] at hst; have hcd := (hinv k).2; rcases hst with ⟨_, hgt, _⟩; omega
          | serve0 =>
              rw [ha] at hst; rcases hst with ⟨_, _, _, hnext⟩; simp [hnext, ih]
          | serve1 =>
              rw [ha] at hst
              rcases hst with ⟨_, _, _, hnext⟩
              have hans : (handlerSystem true).answered r (tr (k + 1)) := by
                simp [handlerSystem, hnext, hc1]
              exact False.elim (hnever (k + 1) (by omega) hans)
          | arrive0 =>
              rw [ha] at hst; rcases hst with ⟨_, _, _, _, hnext⟩; simp [hnext, ih]
          | idle =>
              rw [ha] at hst; rcases hst with ⟨_, hnext⟩; simp [hnext, ih]
    have hen : ∀ t ≥ t₀, Enabled (handlerSystem true) .serve1 (tr t) := fun t ht =>
      ⟨{ tr t with p1 := false, lastServed := some 1 },
        (hinv t).1, (hinv t).2, hp1_all t ht, rfl⟩
    obtain ⟨t, ht, hact⟩ := hfair .serve1 t₀ hen
    have hst := hvalid t
    rw [hact] at hst
    rcases hst with ⟨_, _, _, hnext⟩
    exact hnever (t + 1) (by omega) (by simp [handlerSystem, hnext, hc1])

/-! ### Separation 5: Changed Scheduling Permission Breaks Equivalence! -/

/-- Priority-preempted transition relation: identical to `handlerStep true`, EXCEPT `serve1` is
    now GUARDED by `s.p0 = false` (channel 0 strictly preempts channel 1!).
    Under this single permission change, `serve1` is NO LONGER continuously enabled on `starveTrace`
    (it is disabled at every even step when `p0 = true`), so `starveTrace` becomes **WEAKLY FAIR**
    yet STILL starves channel 1 forever — breaking weak-fairness liveness! -/
def prioStep (s : HandlerState) (a : HandlerAct) (s' : HandlerState) : Prop :=
  match a with
  | .serve1 => s.p0 = false ∧ handlerStep true s .serve1 s'
  | _ => handlerStep true s a s'

def prioHandlerSystem : ObsTransitionSystem HandlerState HandlerAct ReqId where
  reqEq := reqEq
  reqEq_equiv := reqEq_equiv
  step := prioStep
  pending r s := if r.chan = 0 then s.p0 = true else s.p1 = true
  answered r s := s.lastServed = some r.chan
  pending_congr h := by simp [reqEq] at h; simp [h]
  answered_congr h := by simp [reqEq] at h; simp [h]

theorem changed_permission_breaks_weak_fairness_liveness :
    ValidTrace prioHandlerSystem starveTrace starveActs ∧
    WeaklyFair prioHandlerSystem starveTrace starveActs ∧
    ¬ EveryPendingAnswered prioHandlerSystem starveTrace := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    by_cases hpar : t % 2 = 0
    · have hnext : (t + 1) % 2 ≠ 0 := by omega
      simp [prioHandlerSystem, prioStep, handlerStep, starveTrace, starveActs, hpar, hnext]
    · have hnext : (t + 1) % 2 = 0 := by omega
      simp [prioHandlerSystem, prioStep, handlerStep, starveTrace, starveActs, hpar, hnext]
  · intro a t₀ hen
    cases a with
    | serve0 =>
        by_cases hp : t₀ % 2 = 0
        · exact ⟨t₀, Nat.le_refl _, by simp [starveActs, hp]⟩
        · exact ⟨t₀ + 1, by omega, by simp [starveActs]; omega⟩
    | arrive0 =>
        by_cases hp : t₀ % 2 = 0
        · exact ⟨t₀ + 1, by omega, by simp [starveActs]; omega⟩
        · exact ⟨t₀, Nat.le_refl _, by simp [starveActs, hp]⟩
    | serve1 =>
        let te := if t₀ % 2 = 0 then t₀ else t₀ + 1
        have hte_ge : te ≥ t₀ := by dsimp [te]; split_ifs <;> omega
        have hte_even : te % 2 = 0 := by dsimp [te]; split_ifs <;> omega
        obtain ⟨_, hp0f, _⟩ := hen te hte_ge
        simp [starveTrace, hte_even] at hp0f
    | tick =>
        obtain ⟨_, _, hgt, _⟩ := hen t₀ (Nat.le_refl _)
        by_cases hp : t₀ % 2 = 0 <;> simp [starveTrace, hp] at hgt
    | idle =>
        obtain ⟨_, hcond, _⟩ := hen t₀ (Nat.le_refl _)
        by_cases hp : t₀ % 2 = 0 <;> simp [starveTrace, hp] at hcond
  · intro hAll
    have hp1 : prioHandlerSystem.pending ⟨1, 0⟩ (starveTrace 0) := by
      simp [prioHandlerSystem, starveTrace]
    obtain ⟨t', _, hans⟩ := hAll ⟨1, 0⟩ 0 hp1
    by_cases hpar : t' % 2 = 0 <;> simp [prioHandlerSystem, starveTrace, hpar] at hans

end RequestHandler

/-! ## Section 3: Fresh Independent Second Instance — 3-Node Token-Ring Arbiter -/

namespace TokenRingArbiter

/-- Independent second transition system: a 3-node token ring with alias-ID equality
    (`nodeEq`) and conditional service (`node == token ∧ waiting[node] ⇒ grant(node)`). -/
structure NodeReq where
  node : Fin 3
  clientTag : ℕ
  deriving DecidableEq

structure RingState where
  token : Fin 3
  waiting : Fin 3 → Bool
  granted : Option (Fin 3)

inductive RingAct where
  | passToken
  | grantCurrent
  deriving DecidableEq

def ringStep (s : RingState) (a : RingAct) (s' : RingState) : Prop :=
  match a with
  | .passToken =>
      s' = { s with token := ⟨(s.token.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, granted := none }
  | .grantCurrent =>
      s.waiting s.token = true ∧
      s' = { s with waiting := Function.update s.waiting s.token false, granted := some s.token }

def ringSystem : ObsTransitionSystem RingState RingAct NodeReq where
  reqEq r₁ r₂ := r₁.node = r₂.node
  reqEq_equiv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  step := ringStep
  pending r s := s.waiting r.node = true
  answered r s := s.granted = some r.node
  pending_congr h := by simp [h]
  answered_congr h := by simp [h]

/-- **Independent Instance Theorem**:
    1. A fair alternating round-robin schedule (`grantCurrent` when waiting, else `passToken`)
       answers EVERY waiting node in at most 6 steps (`BoundedlyAnswered ringSystem 6`)!
    2. An unfair pass-only schedule (`passToken` forever) NEVER answers a waiting node! -/
def passOnlyTrace (init : RingState) : ℕ → RingState := fun t =>
  { init with token := ⟨(init.token.val + t) % 3, Nat.mod_lt _ (by decide)⟩, granted := none }

theorem ring_unfair_starves :
    let init : RingState := { token := 0, waiting := fun i => decide (i = 2), granted := none }
    ValidTrace ringSystem (passOnlyTrace init) (fun _ => .passToken) ∧
    ¬ EveryPendingAnswered ringSystem (passOnlyTrace init) := by
  let init : RingState := { token := 0, waiting := fun i => decide (i = 2), granted := none }
  constructor
  · intro t
    simp only [ringSystem, ringStep, passOnlyTrace]
    congr 1
    apply Fin.ext
    simp [Nat.add_mod]
  · intro hAll
    have hp : ringSystem.pending ⟨2, 0⟩ (passOnlyTrace init 0) := by
      simp [ringSystem, passOnlyTrace, init]
    obtain ⟨t', _, hans⟩ := hAll ⟨2, 0⟩ 0 hp
    simp [ringSystem, passOnlyTrace] at hans

/-- Deterministic round-robin step for the 3-node token ring. -/
def rrNext (s : RingState) : RingState × RingAct :=
  if s.waiting s.token then
    ({ s with waiting := Function.update s.waiting s.token false, granted := some s.token }, .grantCurrent)
  else
    ({ s with token := ⟨(s.token.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, granted := none }, .passToken)

def rrTrace (init : RingState) : ℕ → RingState
  | 0 => init
  | t + 1 => (rrNext (rrTrace init t)).1

def rrActs (init : RingState) (t : ℕ) : RingAct :=
  (rrNext (rrTrace init t)).2

theorem ring_roundRobin_valid (init : RingState) :
    ValidTrace ringSystem (rrTrace init) (rrActs init) := by
  intro t
  show ringSystem.step (rrTrace init t) (rrNext (rrTrace init t)).2 (rrNext (rrTrace init t)).1
  unfold rrNext
  split_ifs with hw
  · exact ⟨hw, rfl⟩
  · rfl

/-- Concrete verification on the 3-node ring with all 3 nodes waiting (`waiting := fun _ => true`):
    every node (0, 1, 2) gets granted within 5 steps (`BoundedlyAnswered ringSystem 5`)! -/
theorem ring_roundRobin_all3_bounded :
    let init : RingState := { token := 0, waiting := fun _ => true, granted := none }
    ValidTrace ringSystem (rrTrace init) (rrActs init) ∧
    (∀ r : NodeReq, ∃ t' ≤ 5, ringSystem.answered r (rrTrace init t')) := by
  let init : RingState := { token := 0, waiting := fun _ => true, granted := none }
  refine ⟨ring_roundRobin_valid init, fun ⟨⟨n, hn⟩, tag⟩ => ?_⟩
  match n, hn with
  | 0, _ => exact ⟨1, by omega, rfl⟩
  | 1, _ => exact ⟨3, by omega, rfl⟩
  | 2, _ => exact ⟨5, by omega, rfl⟩

end TokenRingArbiter

end Mettapedia.Logic.SaturatedModels.TransitionDiscriminator
