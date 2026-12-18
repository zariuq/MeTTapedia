module

public import Mettapedia.GSLT.Dynamics.PartialRegionPlan

/-!
# Retrying preparation across calls with different completion demands

A failed decision about the marks on one invocation's results is not a
refutation of the next invocation. A refusal may change when the strategy
next attempts compilation. It cannot change the call, the history of
observations or the state threaded between calls. The cost of the capped
doubling schedule is studied separately in `Machines.BackoffRetryCost`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.CompletionRetry
open Mettapedia.GSLT.Dynamics.PartialRegionPlan

variable {Call State Reply : Type}

structure Retry where
  exponent : Nat
  remaining : Nat
  deriving DecidableEq

def refused (cap : Nat) (r : Retry) : Retry :=
  ⟨min cap (r.exponent + 1), 2 ^ r.exponent - 1⟩

abbrev Step (Call State Reply : Type) := Call → State → Reply × State

def ordinary (step : Step Call State Reply) : List Call → State → List Reply × State
  | [], s => ([], s)
  | c :: cs, s =>
    let (a, s') := step c s
    let (as, last) := ordinary step cs s'
    (a :: as, last)

variable (step : Step Call State Reply)
  (attempt : Call → State → Attempt State (Reply × State))

/-- The state includes the live program. An edit which invalidates a
preparation starts a new retry interval before this invocation. -/
def run (cap : Nat) (invalid : Call → State → Bool) :
    List Call → State → Retry → List Reply × State
  | [], s, _ => ([], s)
  | c :: cs, s, previous =>
    let r := if invalid c s then (⟨0, 0⟩ : Retry) else previous
    let (reply, next) :=
      if r.remaining == 0 then
        match attempt c s with
        | .committed value => (value, (⟨0, 0⟩ : Retry))
        | .declined restored => (step c restored, refused cap r)
      else
        (step c s, {r with remaining := r.remaining - 1})
    let (as, last) := run cap invalid cs reply.2 next
    (reply.1 :: as, last)

/-- Even a policy which forgets all or none of the pauses is exact, for
arbitrary changing arguments and calls. Only preparation opportunities
depend on the heuristic. -/
theorem run_exact
    (restores : ∀ c, RestoresOnDecline (attempt c))
    (commits : ∀ c, ExactOnCommit (attempt c) (step c))
    (cap : Nat) (invalid : Call → State → Bool)
    (calls : List Call) (initial : State) (retry : Retry) :
    run step attempt cap invalid calls initial retry = ordinary step calls initial := by
  induction calls generalizing initial retry with
  | nil => rfl
  | cons c cs ih =>
    rw [run, ordinary]
    dsimp only
    cases h : attempt c initial with
    | committed value =>
      rw [commits c initial value h]
      simp only [ih]
      split_ifs <;> rfl
    | declined restored =>
      rw [restores c initial restored h]
      simp only [ih]
      split_ifs <;> rfl

/-- At the next invocation, the very same operation may return a value
twice. Treating a pause as an empty result would lose both occurrences. -/
theorem paused_call_preserves_duplicates :
    let source : Step Bool Nat (List Nat) :=
      fun demand n => (if demand then [n, n] else [], n + 1)
    run source (fun _ s => .declined s) 4 (fun _ _ => false)
      [false, false, true] 0 ⟨0, 0⟩ = ([[], [], [2, 2]], 3) := by
  decide

end Mettapedia.Machines.Specialization.CompletionRetry
