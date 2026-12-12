module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Replay

/-! # Checked call-schedule journals

A complete journal closes its stack of private tables and accounts
for its successful charges on the same work clock.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

structure Journal (limit work : Nat) where
  events : List Event
  state : State
  prior : Nat
  inheritedCut : Bool
  replayed : replayFrom limit prior 0 {denied := inheritedCut} events = .ok state
  complete : state.tables = []
  workExact : Event.work events = work

/-- The first denied tick exhausts the shared clock, including any
work carried into this journal. Every later event respects that denial. -/
theorem Journal.work_at_denial {limit work : Nat} (journal : Journal limit work)
    {before after : List Event} (bounded : journal.prior ≤ limit)
    (cut : journal.events = before ++ .tick false :: after) :
    journal.prior + Event.work before = limit ∧ Event.work after = 0 ∧
      journal.prior + work = limit ∧ after.all Event.afterDenial = true := by
  have ran := journal.replayed
  rw [cut] at ran
  obtain ⟨spent,free,safe⟩ := replayFrom_at_denial bounded ran
  have total := journal.workExact
  simp [cut,Event.cost,free] at total
  exact ⟨spent,free,(congrArg (journal.prior + ·) total).symm.trans spent,safe⟩

theorem Journal.work_exhausted_of_unfinished {limit work : Nat} (journal : Journal limit work)
    (initial : journal.inheritedCut = false) (bounded : journal.prior ≤ limit)
    {run : Finished} (reported : run ∈ journal.state.finished) (unfinished : run.closed = false) :
    journal.prior + work = limit := by
  classical
  by_cases denied : .tick false ∈ journal.events
  · obtain ⟨before,after,split⟩ := List.mem_iff_append.mp denied
    exact (journal.work_at_denial bounded split).2.2.1
  · have state := replayFrom_uncut ⟨initial,by simp⟩ denied journal.replayed
    rw [state.2 run reported] at unfinished
    cases unfinished

theorem Journal.finished_with_slack {limit work : Nat} (journal : Journal limit work)
    (initial : journal.inheritedCut = false) (slack : journal.prior + work < limit)
    {run : Finished} (reported : run ∈ journal.state.finished) : run.closed = true := by
  cases status : run.closed
  · have exhausted := journal.work_exhausted_of_unfinished initial (by omega) reported status
    omega
  · rfl

/-- A child table spends work on its caller's clock. Its own work count
does not include successful ticks before it opened. -/
def checkJournal (limit work : Nat) (events : List Event) (prior : Nat := 0)
    (inheritedCut : Bool := false) : Except String (Journal limit work) := do
  if charged : Event.work events = work then
    match replayed : replayFrom limit prior 0 {denied := inheritedCut} events with
    | .error reason => throw reason
    | .ok state =>
      if complete : state.tables = [] then return ⟨events,state,prior,inheritedCut,replayed,complete,charged⟩
      else throw "scheduler journal ended inside an open private table"
  else throw "native work count disagrees with recorded successful ticks"

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
