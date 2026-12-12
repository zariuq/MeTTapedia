module

public import Mathlib.Data.List.Basic

/-!
# Sampling independently keyed observations

A sampler observes an ordered word of actual event opportunities. Enabling
an observer must not change the sampling phase of a different observer, even
when their opportunities interleave. This is a law of observation, not an
assertion that two events or their effects commute in the source machine.

The period zero observes nothing; period one observes every opportunity
without a counter; higher periods observe the first and then every period-th
opportunity. Counters here are natural numbers, without implementation wrap.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Machines.RunContracts.KeyedSampling

variable {Key Event : Type*}

def selected (period position : Nat) : Bool :=
  decide (period ≠ 0 ∧ position % period = 0)

def next (period position : Nat) : Nat :=
  if 1 < period then position + 1 else position

/-- Ordered observation at a single port. Equal events remain different
occurrences even when both pass the same test. -/
def localSample (period : Nat) (position : Nat) : List Event → List Event
  | [] => []
  | event :: rest =>
      let suffix := localSample period (next period position) rest
      if selected period position then event :: suffix else suffix

variable [DecidableEq Key]

def project (key : Key) (events : List (Key × Event)) : List Event :=
  events.filterMap fun (source, event) => if source = key then some event else none

theorem project_cons (key source : Key) (event : Event) (rest : List (Key × Event)) :
    project key ((source, event) :: rest) =
      if source = key then event :: project key rest else project key rest := by
  by_cases same : source = key <;> simp [project, same]

def advance (period position : Key → Nat) (source : Key) : Key → Nat :=
  fun key => if key = source then next (period key) (position key) else position key

/-- Encounter an opportunity once, advancing only the cursor for that port. -/
def sample (period : Key → Nat) (position : Key → Nat) : List (Key × Event) → List (Key × Event)
  | [] => []
  | (key, event) :: rest =>
      let suffix := sample period (advance period position key) rest
      if selected (period key) (position key) then (key, event) :: suffix else suffix

/-- Regardless of the interleaving, observing one port gives the same
ordered word as sampling that port alone, from the same cursor. -/
theorem project_sample (period position : Key → Nat) (key : Key) (events : List (Key × Event)) :
    project key (sample period position events) =
      localSample (period key) (position key) (project key events) := by
  induction events generalizing position with
  | nil => rfl
  | cons tagged rest ih =>
      rcases tagged with ⟨source, event⟩
      by_cases same : source = key
      · subst source
        cases hit : selected (period key) (position key) <;>
          simp [sample, project_cons, localSample, advance, hit, ih]
      · cases hit : selected (period source) (position source) <;>
          simp [sample, project_cons, advance, same, Ne.symm same, hit, ih]

/-- Neither changing another observer's mode nor interleaving its events
changes what this observer sees, provided its own input word is unchanged. -/
theorem agrees_on_port (key : Key) (period₁ period₂ position₁ position₂ : Key → Nat)
    (events₁ events₂ : List (Key × Event)) (period : period₁ key = period₂ key)
    (position : position₁ key = position₂ key) (word : project key events₁ = project key events₂) :
    project key (sample period₁ position₁ events₁) =
      project key (sample period₂ position₂ events₂) := by
  rw [project_sample, project_sample, period, position, word]

omit [DecidableEq Key] in
theorem local_all (position : Nat) (events : List Event) :
    localSample 1 position events = events := by
  induction events with
  | nil => rfl
  | cons event rest ih => simp [localSample, selected, next, Nat.mod_one, ih]

/-- Full-rate checking preserves the ordered word seen at this port. -/
theorem project_full (period position : Key → Nat) (key : Key)
    (events : List (Key × Event)) (all : period key = 1) :
    project key (sample period position events) = project key events := by
  rw [project_sample, all, local_all]

/-- The phase retained at a cut counts opportunities, not successful
comparisons, and not opportunities of other observers. -/
def positionAfter (period position : Key → Nat) (front : List (Key × Event)) : Key → Nat :=
  fun key => if 1 < period key then position key + (project key front).length else position key

theorem positionAfter_cons (period position : Key → Nat) (source : Key) (event : Event)
    (rest : List (Key × Event)) :
    positionAfter period (advance period position source) rest =
      positionAfter period position ((source, event) :: rest) := by
  funext key
  by_cases same : source = key
  · subst source
    by_cases counting : 1 < period key
    · simp [positionAfter, advance, next, project_cons, counting]
      omega
    · simp [positionAfter, advance, next, counting]
  · simp [positionAfter, advance, project_cons, same, Ne.symm same]

/-- Splitting a schedule preserves the entire observation word, not just
counts, if the reached sampling phase is passed to the continuation. -/
theorem sample_append (period position : Key → Nat) (front rest : List (Key × Event)) :
    sample period position (front ++ rest) =
      sample period position front ++ sample period (positionAfter period position front) rest := by
  induction front generalizing position with
  | nil =>
      have same : positionAfter period position ([] : List (Key × Event)) = position := by
        funext key
        simp [positionAfter, project]
      simp [sample, same]
  | cons tagged front ih =>
      rcases tagged with ⟨source, event⟩
      cases hit : selected (period source) (position source) <;>
        simp [sample, hit, ih, positionAfter_cons period position source event front]

section Controls

def interleavedExample : List (Bool × Nat) := [(false, 0), (true, 4), (false, 1)]

theorem other_port_does_not_consume_a_sample :
    project false (sample (fun _ => 2) (fun _ => 0) interleavedExample) = [0] ∧
      project true (sample (fun _ => 2) (fun _ => 0) interleavedExample) = [4] := by
  decide_cbv

/-- Sampling the merged word first is not an implementation of independent
sampling: an unrelated event turns an unselected event into an observation. -/
theorem one_counter_is_not_independent :
    project false (localSample 2 0 interleavedExample) = [0, 1] ∧
      project false (sample (fun _ => 2) (fun _ => 0) interleavedExample) = [0] := by
  decide_cbv

/-- A sampled agreement cannot certify events that were not observed.
Here `false` represents an unseen failed check. -/
theorem same_samples_can_hide_a_failure :
    localSample 2 0 [true, true, true] = localSample 2 0 [true, false, true] ∧
      localSample 1 0 [true, true, true] ≠ localSample 1 0 [true, false, true] := by
  decide_cbv

/-- Restarting the counter at a cut would check a different occurrence. -/
theorem cut_is_not_a_new_sampling_phase :
    sample (fun _ => 2) (fun _ => 0) interleavedExample ≠
      sample (fun _ => 2) (fun _ => 0) (interleavedExample.take 1) ++
        sample (fun _ => 2) (fun _ => 0) (interleavedExample.drop 1) := by
  decide_cbv

end Controls
end Mettapedia.Machines.RunContracts.KeyedSampling
