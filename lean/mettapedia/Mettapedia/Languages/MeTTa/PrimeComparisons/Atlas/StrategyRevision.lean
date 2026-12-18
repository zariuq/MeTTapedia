module

public import Mathlib.Data.List.Basic

/-!
# Comparison: evaluation strategies and revisable worlds interact

Two shared requirements meet when a bound computation reads a revisable world: the strategy decides
**which world** each use sees. A client binds a computation `read : W → V` at a world, then performs
a script of uses and revisions. Call-by-value reads at binding, call-by-need at the first use, and
call-by-name at every use (`run`).

* **Strategy choice is free exactly for reads invariant under the revisions.** For a set of allowed
  revisions, the three strategies give the same uses for every script and every starting world if
  and only if every allowed revision preserves the read (`strategies_agree_iff`).
* **Otherwise each pair is separated by a short script**, for a revision `f` that changes the read
  at a world:
  - revising before the first use separates call-by-value from call-by-need (`value_need_differ`);
  - revising between two uses separates call-by-need from call-by-name (`need_name_differ`).

  On a counter read after one increment the three strategies report `[0]`, `[1]`, and `[0, 0]`
  against `[0, 1]` (`counter_strategies`); the parity of a counter that only moves in steps of two
  is freely scheduled (`parity_free`).

**A constructive alternative.** Call-by-need with invalidation drops its cache at each revision
(`runInvalidating`). It has the meaning of call-by-name on every script and every read
(`invalidating_agrees_with_name`), while reading the world at most as often (`reads_le_uses`) and
strictly less when uses repeat between revisions (`shares_within_epoch`): memoization invalidated
by mutation, as in incremental computation.

**One criterion for both obstructions.** For a nondeterministic read `read : W → List V`, the three
strategies give the same branches on every script exactly when each read has exactly one result and
the allowed revisions preserve it (`branches_agree_iff`). Two results separate them without any
revision (`choice_separates`), and one changing result separates them through a revision. With
events as well (`read : W → List (V × List E)`), they agree on every script exactly when each read
has exactly one result, emits no events, and the allowed revisions preserve it
(`traces_agree_iff`); an event alone separates them, since call-by-value emits it at binding
(`event_separates`). For the clients of this model (scripts of uses and revisions), this is the
exact condition under which an implementation may switch among the three strategies for a bound read
without changing what clients observe.

This relativizes thunkability (`GSLT.Dynamics.EffectfulDemandAgreement.strategies_agree_iff`: the
strategies agree for every client exactly for pure computations) to revisions: a deterministic,
event-free read is still not freely re-scheduled when the world it reads can be revised between
binding and use. A language with programmable strategies and revisable worlds must therefore either
expose the strategy as part of the meaning of such reads, or restrict the revisions visible to them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyRevision

variable {W V : Type}

/-- The three strategies for a bound computation. -/
inductive Strategy where
  | value
  | need
  | name
  deriving DecidableEq

/-- A client step: use the bound variable, or revise the world. -/
inductive Step (W : Type) where
  | use
  | revise (f : W → W)

/-- Run a script from a world with a cache, recording the value of each use. -/
def runFrom (strategy : Strategy) (read : W → V) : W → Option V → List (Step W) → List V
  | _, _, [] => []
  | w, cache, .revise f :: rest => runFrom strategy read (f w) cache rest
  | w, cache, .use :: rest =>
      match strategy with
      | .name => read w :: runFrom strategy read w cache rest
      | .value | .need =>
          (cache.getD (read w)) :: runFrom strategy read w (some (cache.getD (read w))) rest

/-- **A client run**: call-by-value fills the cache at binding, call-by-need at the first use, and
call-by-name never. -/
def run (strategy : Strategy) (read : W → V) (w : W) (script : List (Step W)) : List V :=
  runFrom strategy read w (if strategy = .value then some (read w) else none) script

/-- The worlds reachable by allowed revisions. -/
inductive Reachable (allowed : Set (W → W)) (w : W) : W → Prop
  | start : Reachable allowed w w
  | revise {v : W} (f : W → W) : f ∈ allowed → Reachable allowed w v → Reachable allowed w (f v)

/-- The number of uses in a script. -/
def uses : List (Step W) → ℕ
  | [] => 0
  | .use :: rest => uses rest + 1
  | .revise _ :: rest => uses rest

/-- Under invariant reads, every strategy reports the read of the starting world at every use. -/
theorem runFrom_invariant {allowed : Set (W → W)} {read : W → V} {w₀ : W}
    (invariant : ∀ f ∈ allowed, ∀ w, read (f w) = read w) (strategy : Strategy) :
    ∀ (script : List (Step W)) (w : W), Reachable allowed w₀ w →
      (∀ f, Step.revise f ∈ script → f ∈ allowed) →
      ∀ cache : Option V, (∀ v, cache = some v → v = read w₀) →
        runFrom strategy read w cache script = List.replicate (uses script) (read w₀) := by
  have reads : ∀ w, Reachable allowed w₀ w → read w = read w₀ := by
    intro w reach
    induction reach with
    | start => rfl
    | revise f mem _ ih => exact (invariant f mem _).trans ih
  intro script
  induction script with
  | nil => intro _ _ _ _ _; rfl
  | cons step rest ih =>
      intro w reach allowedSteps cache cached
      have restAllowed : ∀ g, Step.revise g ∈ rest → g ∈ allowed :=
        fun g h => allowedSteps g (List.mem_cons_of_mem _ h)
      cases step with
      | revise f =>
          exact ih (f w) (.revise f (allowedSteps f List.mem_cons_self) reach) restAllowed cache cached
      | use =>
          have value : cache.getD (read w) = read w₀ := by
            cases cache with
            | none => exact reads w reach
            | some v => exact cached v rfl
          have filled : ∀ v, some (read w₀) = some v → v = read w₀ :=
            fun _ h => (Option.some.inj h).symm
          cases strategy with
          | name =>
              change read w :: runFrom .name read w cache rest =
                read w₀ :: List.replicate (uses rest) (read w₀)
              rw [reads w reach, ih w reach restAllowed cache cached]
          | value =>
              change cache.getD (read w) :: runFrom .value read w (some (cache.getD (read w))) rest =
                read w₀ :: List.replicate (uses rest) (read w₀)
              rw [value, ih w reach restAllowed _ filled]
          | need =>
              change cache.getD (read w) :: runFrom .need read w (some (cache.getD (read w))) rest =
                read w₀ :: List.replicate (uses rest) (read w₀)
              rw [value, ih w reach restAllowed _ filled]

/-- **Revising before the first use separates call-by-value from call-by-need.** -/
theorem value_need_differ (read : W → V) (w : W) (f : W → W) :
    run .value read w [.revise f, .use] = [read w] ∧ run .need read w [.revise f, .use] = [read (f w)] :=
  ⟨rfl, rfl⟩

/-- **Revising between two uses separates call-by-need from call-by-name.** -/
theorem need_name_differ (read : W → V) (w : W) (f : W → W) :
    run .need read w [.use, .revise f, .use] = [read w, read w] ∧
      run .name read w [.use, .revise f, .use] = [read w, read (f w)] :=
  ⟨rfl, rfl⟩

/-- **Strategy choice is free exactly for reads invariant under the allowed revisions**: the three
strategies give the same uses for every script of allowed revisions and every starting world if and
only if every allowed revision preserves the read. -/
theorem strategies_agree_iff (allowed : Set (W → W)) (read : W → V) :
    (∀ (w : W) (script : List (Step W)), (∀ f, Step.revise f ∈ script → f ∈ allowed) →
        run .value read w script = run .need read w script ∧
          run .need read w script = run .name read w script) ↔
      ∀ f ∈ allowed, ∀ w, read (f w) = read w := by
  constructor
  · intro agree f mem w
    have only : ∀ g, Step.revise g ∈ ([.revise f, .use] : List (Step W)) → g ∈ allowed := by
      intro g hg
      simp only [List.mem_cons, Step.revise.injEq, List.not_mem_nil, or_false, reduceCtorEq] at hg
      exact hg ▸ mem
    have same := (agree w [.revise f, .use] only).1
    rw [(value_need_differ read w f).1, (value_need_differ read w f).2] at same
    exact (List.singleton_inj.mp same).symm
  · intro invariant w script allowedSteps
    have start : ∀ v, (none : Option V) = some v → v = read w := fun _ h => by cases h
    have bound : ∀ v, some (read w) = some v → v = read w := fun _ h => (Option.some.inj h).symm
    have byValue := runFrom_invariant invariant .value script w .start allowedSteps _ bound
    have byNeed := runFrom_invariant invariant .need script w .start allowedSteps _ start
    have byName := runFrom_invariant invariant .name script w .start allowedSteps _ start
    exact ⟨byValue.trans byNeed.symm, byNeed.trans byName.symm⟩

/-- **On a counter, all three differ**: reading the counter, with one increment. -/
theorem counter_strategies :
    run .value id 0 [.revise Nat.succ, .use] = [0] ∧ run .need id 0 [.revise Nat.succ, .use] = [1] ∧
      run .need id 0 [.use, .revise Nat.succ, .use] = [0, 0] ∧
      run .name id 0 [.use, .revise Nat.succ, .use] = [0, 1] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **A read the revisions preserve is freely scheduled**: the parity of a counter under steps of
two. -/
theorem parity_free (w : ℕ) (script : List (Step ℕ))
    (allowedSteps : ∀ f, Step.revise f ∈ script → f ∈ ({fun n => n + 2} : Set (ℕ → ℕ))) :
    run .value (· % 2) w script = run .need (· % 2) w script ∧
      run .need (· % 2) w script = run .name (· % 2) w script :=
  (strategies_agree_iff _ _).mpr (fun f mem n => by
    have step : f = fun n => n + 2 := mem
    subst step
    show (n + 2) % 2 = n % 2
    omega) w script allowedSteps

/-! ## A constructive alternative: sharing with invalidation -/

/-- **Call-by-need with invalidation**: the first use after binding or after a revision reads the
world, later uses before the next revision share that value, and a revision drops the cache. -/
def runInvalidating (read : W → V) : W → Option V → List (Step W) → List V
  | _, _, [] => []
  | w, _, .revise f :: rest => runInvalidating read (f w) none rest
  | w, cache, .use :: rest =>
      cache.getD (read w) :: runInvalidating read w (some (cache.getD (read w))) rest

/-- A cache consistent with the current world gives the uses of call-by-name. -/
theorem runInvalidating_consistent (read : W → V) :
    ∀ (script : List (Step W)) (w : W) (cache : Option V), (cache = none ∨ cache = some (read w)) →
      runInvalidating read w cache script = runFrom .name read w none script := by
  intro script
  induction script with
  | nil => intro _ _ _; rfl
  | cons step rest ih =>
      intro w cache consistent
      cases step with
      | revise f => exact ih (f w) none (.inl rfl)
      | use =>
          have value : cache.getD (read w) = read w := by
            rcases consistent with rfl | rfl <;> rfl
          change cache.getD (read w) :: runInvalidating read w (some (cache.getD (read w))) rest =
            read w :: runFrom .name read w none rest
          rw [value, ih w (some (read w)) (.inr rfl)]

/-- **Sharing with invalidation has the meaning of call-by-name** on every script and every read. -/
theorem invalidating_agrees_with_name (read : W → V) (w : W) (script : List (Step W)) :
    runInvalidating read w none script = run .name read w script :=
  runInvalidating_consistent read script w none (.inl rfl)

/-- The reads of the world that sharing with invalidation performs: one per use that follows
binding or a revision. -/
def readsInvalidating : Bool → List (Step W) → ℕ
  | _, [] => 0
  | _, .revise _ :: rest => readsInvalidating false rest
  | false, .use :: rest => readsInvalidating true rest + 1
  | true, .use :: rest => readsInvalidating true rest

/-- **It reads the world at most as often as call-by-name**, which reads at every use. -/
theorem reads_le_uses : ∀ (cached : Bool) (script : List (Step W)),
    readsInvalidating cached script ≤ uses script
  | _, [] => Nat.le_refl 0
  | _, .revise _ :: rest => reads_le_uses false rest
  | false, .use :: rest => Nat.succ_le_succ (reads_le_uses true rest)
  | true, .use :: rest => Nat.le_succ_of_le (reads_le_uses true rest)

/-- **And strictly less when uses repeat within an epoch.** -/
theorem shares_within_epoch :
    readsInvalidating false ([.use, .use] : List (Step W)) = 1 ∧ uses ([.use, .use] : List (Step W)) = 2 :=
  ⟨rfl, rfl⟩

/-! ## Nondeterministic reads: one criterion for both obstructions -/

/-- Runs of a nondeterministic read: every branch, with the values its uses see. -/
def branchesFrom (strategy : Strategy) (read : W → List V) :
    W → Option V → List (Step W) → List (List V)
  | _, _, [] => [[]]
  | w, cache, .revise f :: rest => branchesFrom strategy read (f w) cache rest
  | w, cache, .use :: rest =>
      match strategy, cache with
      | .name, _ => (read w).flatMap fun v => (branchesFrom strategy read w cache rest).map (v :: ·)
      | .value, some v | .need, some v => (branchesFrom strategy read w (some v) rest).map (v :: ·)
      | .value, none | .need, none =>
          (read w).flatMap fun v => (branchesFrom strategy read w (some v) rest).map (v :: ·)

/-- **A client run of a nondeterministic read**: call-by-value chooses at binding. -/
def branches (strategy : Strategy) (read : W → List V) (w : W) (script : List (Step W)) :
    List (List V) :=
  match strategy with
  | .value => (read w).flatMap fun v => branchesFrom .value read w (some v) script
  | .need | .name => branchesFrom strategy read w none script

/-- Under a single result on reachable worlds, every strategy has one branch seeing that result at
every use. -/
theorem branchesFrom_single {allowed : Set (W → W)} {read : W → List V} {w₀ : W} {v₀ : V}
    (reads : ∀ w, Reachable allowed w₀ w → read w = [v₀]) (strategy : Strategy) :
    ∀ (script : List (Step W)) (w : W), Reachable allowed w₀ w →
      (∀ f, Step.revise f ∈ script → f ∈ allowed) →
      ∀ cache : Option V, (cache = none ∨ cache = some v₀) →
        branchesFrom strategy read w cache script = [List.replicate (uses script) v₀] := by
  intro script
  induction script with
  | nil => intro _ _ _ _ _; rfl
  | cons step rest ih =>
      intro w reach allowedSteps cache consistent
      have restAllowed : ∀ g, Step.revise g ∈ rest → g ∈ allowed :=
        fun g h => allowedSteps g (List.mem_cons_of_mem _ h)
      cases step with
      | revise f =>
          exact ih (f w) (.revise f (allowedSteps f List.mem_cons_self) reach) restAllowed cache
            consistent
      | use =>
          have here := reads w reach
          have fresh := ih w reach restAllowed none (.inl rfl)
          have shared := ih w reach restAllowed (some v₀) (.inr rfl)
          rcases consistent with rfl | rfl <;> cases strategy <;>
            simp [branchesFrom, here, fresh, shared, uses, List.replicate_succ]

/-- **For nondeterministic reads, the strategies agree on every script exactly when each read has
exactly one result and the allowed revisions preserve it.** One result is thunkability for a read
without events; preservation is invariance under the revisions. -/
theorem branches_agree_iff (allowed : Set (W → W)) (read : W → List V) :
    (∀ (w : W) (script : List (Step W)), (∀ f, Step.revise f ∈ script → f ∈ allowed) →
        branches .value read w script = branches .need read w script ∧
          branches .need read w script = branches .name read w script) ↔
      (∀ w, ∃ v, read w = [v]) ∧ ∀ f ∈ allowed, ∀ w, read (f w) = read w := by
  constructor
  · intro agree
    have single : ∀ w, ∃ v, read w = [v] := by
      intro w
      have same := congrArg List.length (agree w [] (by simp)).1
      simp [branches, branchesFrom] at same
      exact List.length_eq_one_iff.mp same
    refine ⟨single, fun f mem w => ?_⟩
    have only : ∀ g, Step.revise g ∈ ([.revise f, .use] : List (Step W)) → g ∈ allowed := by
      intro g hg
      simp only [List.mem_cons, Step.revise.injEq, List.not_mem_nil, or_false, reduceCtorEq] at hg
      exact hg ▸ mem
    have same := (agree w [.revise f, .use] only).1
    obtain ⟨a, ha⟩ := single w
    obtain ⟨b, hb⟩ := single (f w)
    simp [branches, branchesFrom, ha, hb] at same
    simp [ha, hb, same]
  · rintro ⟨single, invariant⟩ w script allowedSteps
    obtain ⟨v₀, h₀⟩ := single w
    have reads : ∀ u, Reachable allowed w u → read u = [v₀] := by
      intro u reached
      induction reached with
      | start => exact h₀
      | revise f mem _ ih => exact (invariant f mem _).trans ih
    have byValue : branches .value read w script = [List.replicate (uses script) v₀] := by
      simp only [branches, h₀, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact branchesFrom_single reads .value script w .start allowedSteps (some v₀) (.inr rfl)
    have byNeed := branchesFrom_single reads .need script w .start allowedSteps none (.inl rfl)
    have byName := branchesFrom_single reads .name script w .start allowedSteps none (.inl rfl)
    exact ⟨byValue.trans byNeed.symm, byNeed.trans byName.symm⟩

/-- **Two results separate the strategies without any revision**: call-by-value shares one choice
across two uses, call-by-name chooses at each. -/
theorem choice_separates :
    branches .value (fun _ : Unit => [1, 2]) () [.use, .use] = [[1, 1], [2, 2]] ∧
      branches .name (fun _ : Unit => [1, 2]) () [.use, .use] = [[1, 1], [1, 2], [2, 1], [2, 2]] :=
  ⟨rfl, rfl⟩

/-! ## Reads with events: the full criterion -/

section Events

variable {E : Type}

/-- Prepend a use's value and the events of its evaluation to a trace. -/
def record (v : V) (es : List E) (trace : List V × List E) : List V × List E :=
  (v :: trace.1, es ++ trace.2)

/-- Traces of a read with events: the values each use sees, and the events in the order emitted. -/
def tracesFrom (strategy : Strategy) (read : W → List (V × List E)) :
    W → Option V → List (Step W) → List (List V × List E)
  | _, _, [] => [([], [])]
  | w, cache, .revise f :: rest => tracesFrom strategy read (f w) cache rest
  | w, cache, .use :: rest =>
      match strategy, cache with
      | .name, _ => (read w).flatMap fun o => (tracesFrom strategy read w cache rest).map (record o.1 o.2)
      | .value, some v | .need, some v => (tracesFrom strategy read w (some v) rest).map (record v [])
      | .value, none | .need, none =>
          (read w).flatMap fun o => (tracesFrom strategy read w (some o.1) rest).map (record o.1 o.2)

/-- **A client run of a read with events**: call-by-value evaluates, and emits, at binding. -/
def traces (strategy : Strategy) (read : W → List (V × List E)) (w : W) (script : List (Step W)) :
    List (List V × List E) :=
  match strategy with
  | .value => (read w).flatMap fun o =>
      (tracesFrom .value read w (some o.1) script).map fun t => (t.1, o.2 ++ t.2)
  | .need | .name => tracesFrom strategy read w none script

theorem tracesFrom_pure {allowed : Set (W → W)} {read : W → List (V × List E)} {w₀ : W} {v₀ : V}
    (reads : ∀ w, Reachable allowed w₀ w → read w = [(v₀, [])]) (strategy : Strategy) :
    ∀ (script : List (Step W)) (w : W), Reachable allowed w₀ w →
      (∀ f, Step.revise f ∈ script → f ∈ allowed) →
      ∀ cache : Option V, (cache = none ∨ cache = some v₀) →
        tracesFrom strategy read w cache script = [(List.replicate (uses script) v₀, [])] := by
  intro script
  induction script with
  | nil => intro _ _ _ _ _; rfl
  | cons step rest ih =>
      intro w reach allowedSteps cache consistent
      have restAllowed : ∀ g, Step.revise g ∈ rest → g ∈ allowed :=
        fun g h => allowedSteps g (List.mem_cons_of_mem _ h)
      cases step with
      | revise f =>
          exact ih (f w) (.revise f (allowedSteps f List.mem_cons_self) reach) restAllowed cache
            consistent
      | use =>
          have here := reads w reach
          have fresh := ih w reach restAllowed none (.inl rfl)
          have shared := ih w reach restAllowed (some v₀) (.inr rfl)
          rcases consistent with rfl | rfl <;> cases strategy <;>
            simp [tracesFrom, here, fresh, shared, uses, List.replicate_succ, record]

/-- **The full criterion**: for reads with nondeterminism and events, the three strategies give the
same traces on every script exactly when each read has exactly one result, emits no events, and the
allowed revisions preserve it. -/
theorem traces_agree_iff (allowed : Set (W → W)) (read : W → List (V × List E)) :
    (∀ (w : W) (script : List (Step W)), (∀ f, Step.revise f ∈ script → f ∈ allowed) →
        traces .value read w script = traces .need read w script ∧
          traces .need read w script = traces .name read w script) ↔
      (∀ w, ∃ v, read w = [(v, [])]) ∧ ∀ f ∈ allowed, ∀ w, read (f w) = read w := by
  constructor
  · intro agree
    have pure : ∀ w, ∃ v, read w = [(v, [])] := by
      intro w
      have same := (agree w [] (by simp)).1
      simp only [traces, tracesFrom] at same
      obtain ⟨o, ho⟩ : ∃ o, read w = [o] := by
        have lengths := congrArg List.length same
        simp at lengths
        exact List.length_eq_one_iff.mp lengths
      rw [ho] at same
      simp at same
      exact ⟨o.1, by rw [ho, ← same]⟩
    refine ⟨pure, fun f mem w => ?_⟩
    have only : ∀ g, Step.revise g ∈ ([.revise f, .use] : List (Step W)) → g ∈ allowed := by
      intro g hg
      simp only [List.mem_cons, Step.revise.injEq, List.not_mem_nil, or_false, reduceCtorEq] at hg
      exact hg ▸ mem
    have same := (agree w [.revise f, .use] only).1
    obtain ⟨a, ha⟩ := pure w
    obtain ⟨b, hb⟩ := pure (f w)
    simp [traces, tracesFrom, ha, hb, record] at same
    simp [ha, hb, same]
  · rintro ⟨pure, invariant⟩ w script allowedSteps
    obtain ⟨v₀, h₀⟩ := pure w
    have reads : ∀ u, Reachable allowed w u → read u = [(v₀, [])] := by
      intro u reached
      induction reached with
      | start => exact h₀
      | revise f mem _ ih => exact (invariant f mem _).trans ih
    have byValue : traces .value read w script = [(List.replicate (uses script) v₀, [])] := by
      simp only [traces, h₀, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [tracesFrom_pure reads .value script w .start allowedSteps (some v₀) (.inr rfl)]
      rfl
    have byNeed := tracesFrom_pure reads .need script w .start allowedSteps none (.inl rfl)
    have byName := tracesFrom_pure reads .name script w .start allowedSteps none (.inl rfl)
    exact ⟨byValue.trans byNeed.symm, byNeed.trans byName.symm⟩

/-- **An event separates the strategies even with one result and no revision**: call-by-value emits
it at binding, so a client that never uses the value still sees it. -/
theorem event_separates :
    traces .value (fun _ : Unit => [((0 : ℕ), ["log"])]) () [] = [([], ["log"])] ∧
      traces .need (fun _ : Unit => [((0 : ℕ), ["log"])]) () [] = [([], [])] :=
  ⟨rfl, rfl⟩

end Events

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyRevision
