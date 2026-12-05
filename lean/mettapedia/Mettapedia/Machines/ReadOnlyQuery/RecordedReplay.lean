module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Checking a recorded query observation

A received observation supplies both a proposed answer and an ordered read
trace. Replay feeds the recorded values to the current program and checks
that it consumes exactly those reads. Agreement with the store then certifies
the observation. Subsequent reuse can check the certified reads directly.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

universe u v w

variable {Key : Type u} {Value : Type v} {Answer : Type w}

/-- Read the transcript in program order and accept exactly at its end. -/
def replayReads [DecidableEq Key] : Program Key Value Answer → Reads Key Value → Option Answer
  | .pure answer, [] => some answer
  | .pure _, _ :: _ => none
  | .read _ _, [] => none
  | .read key next, (recorded, value) :: tail =>
      if key = recorded then replayReads (next value) tail else none

theorem replayReads_run [DecidableEq Key] (store : Key → Value)
    (program : Program Key Value Answer) :
    replayReads program (run store program).reads = some (run store program).answer := by
  induction program with
  | pure answer => rfl
  | read key next ih =>
      simp [run, replayReads, ih]

theorem run_eq_of_replayReads [DecidableEq Key] {store : Key → Value}
    (program : Program Key Value Answer) {reads : Reads Key Value} {answer : Answer}
    (replayed : replayReads program reads = some answer) (agrees : Agrees store reads) :
    run store program = ⟨answer, reads⟩ := by
  induction program generalizing reads answer with
  | pure terminal =>
      cases reads with
      | nil =>
          have equal := Option.some.inj replayed
          subst answer
          rfl
      | cons first tail => simp [replayReads] at replayed
  | read key next ih =>
      cases reads with
      | nil => simp [replayReads] at replayed
      | cons first tail =>
          obtain ⟨recorded, value⟩ := first
          by_cases same : key = recorded
          · subst recorded
            have observed := agrees (key, value) (List.mem_cons_self ..)
            have tailAgrees : Agrees store tail :=
              fun read member => agrees read (List.mem_cons_of_mem _ member)
            have tailReplayed : replayReads (next value) tail = some answer := by
              simpa [replayReads] using replayed
            simp only [run, observed, ih value tailReplayed tailAgrees]
          · simp [replayReads, same] at replayed

/-- Check the received answer, its control path, and the values it read. -/
def checkObservation [DecidableEq Key] [DecidableEq Value] [DecidableEq Answer]
    (store : Key → Value) (program : Program Key Value Answer)
    (observation : Observation Key Value Answer) : Bool :=
  checkReads store observation.reads &&
    decide (replayReads program observation.reads = some observation.answer)

theorem checkObservation_iff [DecidableEq Key] [DecidableEq Value] [DecidableEq Answer]
    (store : Key → Value) (program : Program Key Value Answer)
    (observation : Observation Key Value Answer) :
    checkObservation store program observation = true ↔ run store program = observation := by
  constructor
  · intro accepted
    simp only [checkObservation, Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact run_eq_of_replayReads program accepted.2 ((checkReads_iff _ _).mp accepted.1)
  · rintro rfl
    simp [checkObservation, checkReads_iff, run_agrees, replayReads_run]

/-- An imported observation can be reused after its recorded reads agree
with the successor snapshot for the same program. -/
theorem reuse_checkedObservation [DecidableEq Key] [DecidableEq Value] [DecidableEq Answer]
    (original current : Key → Value) (program : Program Key Value Answer)
    (observation : Observation Key Value Answer)
    (certified : checkObservation original program observation = true)
    (valid : checkReads current observation.reads = true) :
    run current program = observation := by
  have ran := (checkObservation_iff original program observation).mp certified
  subst observation
  exact run_eq_of_agrees original current program ((checkReads_iff _ _).mp valid)

end Mettapedia.Machines.ReadOnlyQuery
