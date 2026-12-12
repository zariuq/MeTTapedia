module

public import Mettapedia.GSLT.Distinction.ProductiveBlocks

@[expose] public section

namespace Mettapedia.GSLT.Distinction.ProductiveBlocks.Machine

/-- Agreement on an invariant region gives equal finite runs, including the
ordered events and the exact terminal, suspended, or exhausted outcome. Only
silent and publishing steps need to stay in the region, since a run stops at
an external call and retains its saved continuation. -/
theorem run_eq_of_step_eq_on {State Event Verdict Request : Type}
    {first second : Machine State Event Verdict Request} {region : State → Prop}
    (agrees : ∀ state, region state → first.step state = second.step state)
    (silent : ∀ {before after}, region before →
      second.step before = some (.silent after) → region after)
    (publish : ∀ {before after events}, region before →
      second.step before = some (.publish events after) → region after)
    (fuel : Nat) (state : State) (inside : region state) :
    first.run fuel state = second.run fuel state := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
      rw [Machine.run, Machine.run, agrees state inside]
      cases stepped : second.step state with
      | none => rfl
      | some transition =>
          cases transition with
          | silent after => exact ih after (silent inside stepped)
          | publish _ after => simp only [ih after (publish inside stepped)]
          | finish _ => rfl
          | fail _ => rfl
          | call _ _ => rfl

/-- A prefix whose entire fuel allowance leads to a residual with an empty
event receipt resumes with the supplied remaining allowance. -/
def ResumesAfter {State Event Verdict Request : Type}
    (machine : Machine State Event Verdict Request) (used : Nat) (start saved : State) : Prop :=
  ∀ remaining, machine.run (used + remaining) start = machine.run remaining saved

theorem resumesAfter_iff {State Event Verdict Request : Type}
    {machine : Machine State Event Verdict Request} {used : Nat} {start saved : State} :
    machine.ResumesAfter used start saved ↔ machine.run used start = ([], .exhausted saved) := by
  constructor
  · intro resumed
    simpa only [Nat.add_zero, run] using resumed 0
  · intro paused remaining
    rw [machine.established_and_pending used remaining start saved [] paused, List.nil_append, Prod.mk.eta]

theorem ResumesAfter.one {State Event Verdict Request : Type}
    {machine : Machine State Event Verdict Request} {start saved : State}
    (stepped : machine.step start = some (.silent saved)) : machine.ResumesAfter 1 start saved := by
  intro remaining
  rw [Nat.add_comm 1 remaining]
  exact machine.run_succ_silent stepped

theorem ResumesAfter.trans {State Event Verdict Request : Type}
    {machine : Machine State Event Verdict Request} {used extra : Nat} {start middle saved : State}
    (first : machine.ResumesAfter used start middle) (second : machine.ResumesAfter extra middle saved) :
    machine.ResumesAfter (used + extra) start saved := by
  intro remaining
  rw [Nat.add_assoc]
  exact (first (extra + remaining)).trans (second remaining)

theorem ResumesAfter.recount {State Event Verdict Request : Type}
    {machine : Machine State Event Verdict Request} {used count : Nat} {start saved : State}
    (resumed : machine.ResumesAfter used start saved) (same : used = count) :
    machine.ResumesAfter count start saved := same ▸ resumed

end Mettapedia.GSLT.Distinction.ProductiveBlocks.Machine
