module

public import Mettapedia.GSLT.Dynamics.IsolatedExecution
public import Mettapedia.GSLT.Core.OpenTotalityObservation

/-!
# Checked absence and admitted resumption for isolated programs

A selected observation may filter returned worlds. A negative answer
is a statement only about that filter, on a covered run. The stopping
status does not itself grant authority to resume. Captures here are
for pinned mathematical executions, not a licence for live replay.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.IsolatedObservation

open Mettapedia.GSLT.Core OpenTotalityObservation
open ContextualEffectHandlers IsolatedExecution

variable {S A I M R : Type} (c : Control S A I M) (p : Program S A I)
    (s : S) (b : BranchTrace) (keep : WorldResult S A I → Bool)
    (mayResume : R → Bool) (revision : R)

abbrev Residual (S A I M : Type) :=
  LiveControlledResidual (Job S A I) (WorldResult S A I) M

def admitted (x : Residual S A I M) (r : R) :=
  mayResume r = true ∧ ∃ n, x.snapshot = run c p s b n

abbrev Coverage (fuel : ℕ) :=
  ControlledCoverage machine c [start p s b] fuel

/-- This receipt records the public history and certifies live work.
    It does not expose the pending program if capture is denied. -/
structure Cut (keep : WorldResult S A I → Bool) (fuel : ℕ) where
  seen : List (WorldResult S A I)
  agrees : seen = (published (run c p s b fuel)).filter keep
  live : (run c p s b fuel).search.frontier ≠ []

abbrev Report (fuel : ℕ) :=
  Observation (WorldResult S A I) (Residual S A I M) R (Coverage c p s b fuel)
    ℕ (Cut c p s b keep fuel) Empty (admitted c p s b mayResume)

def observe (fuel : ℕ) : Report c p s b keep mayResume fuel :=
  let now := run c p s b fuel
  let out := (published now).filter keep
  if done : now.search.frontier = [] then
    Observation.withoutCapture out (.closed ⟨done⟩)
  else
    let token : Cut c p s b keep fuel := ⟨out,rfl,done⟩
    if granted : mayResume revision = true then
      Observation.exhaustedCaptured out fuel token ⟨now,done⟩ revision
        ⟨granted,fuel,rfl⟩
    else Observation.withoutCapture out (.exhausted fuel token)

theorem received (fuel : ℕ) :
    (observe c p s b keep mayResume revision fuel).occurrences =
      (published (run c p s b fuel)).filter keep := by
  unfold observe
  dsimp only
  split
  · rfl
  split <;> rfl

theorem closes (fuel : ℕ) :
    (∃ h, (observe c p s b keep mayResume revision fuel).completion = .closed h) ↔
      cost p s ≤ fuel := by
  rw [← closed_iff c p s b]
  unfold observe
  dsimp only
  split
  · exact ⟨fun _ => by assumption, fun h => ⟨⟨h⟩,rfl⟩⟩
  rename_i live
  split <;> constructor
  all_goals first
    | rintro ⟨_,bad⟩; cases bad
    | intro h; exact (live h).elim

theorem exported (fuel : ℕ) (x : Residual S A I M) (r : R) :
    (observe c p s b keep mayResume revision fuel).resume? = some (x,r) ↔
      x.snapshot = run c p s b fuel ∧ r = revision ∧ mayResume revision = true := by
  unfold observe
  dsimp only
  split
  · rename_i done
    have ne : x.snapshot ≠ run c p s b fuel := fun e => x.live (e.symm ▸ done)
    simp [ne]
  split
  · rename_i live permit
    cases x
    simp [Observation.resume?,Observation.exhaustedCaptured,permit,eq_comm]
  rename_i no
  simp [no]

theorem resume_pinned {n : ℕ} {x : Residual S A I M} {r : R}
    (receipt : (observe c p s b keep mayResume revision n).resume? = some (x,r))
    (extra : ℕ) :
    r = revision ∧ mayResume r = true ∧
      advance c extra x.snapshot = run c p s b (n+extra) := by
  obtain ⟨atCut,rfl,yes⟩ := (exported ..).mp receipt
  exact ⟨rfl,yes,by rw [atCut,resume]⟩

/-- No partial output can be mistaken for a completed negative
    answer. This equivalence includes completeness in the other
    direction: a genuine empty filtered result is eventually certified. -/
theorem absence (fuel : ℕ) :
    (observe c p s b keep mayResume revision fuel).EstablishesClosedAbsence ↔
      cost p s ≤ fuel ∧ (runWorldsAt p s b).filter keep = [] := by
  rw [Observation.EstablishesClosedAbsence,received,closes,and_comm]
  apply and_congr_right
  intro enough
  have size := ((finished c p s b enough).filter keep).length_eq
  rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,size]

theorem paused {fuel : ℕ} (short : fuel < cost p s) :
    ¬ (observe c p s b keep mayResume revision fuel).EstablishesClosedAbsence :=
  fun claimed => short.not_ge ((absence ..).mp claimed).1

theorem raw_not_absent (fuel : ℕ) :
    ¬ (observe c p s b (fun _ => true) mayResume revision fuel).EstablishesClosedAbsence := by
  rw [absence]
  simp [nonempty]

theorem captured_iff (fuel : ℕ) :
    (observe c p s b keep mayResume revision fuel).resume?.isSome = true ↔
      fuel < cost p s ∧ mayResume revision = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨x,r⟩,ok⟩
    obtain ⟨atCut,_,yes⟩ := (exported ..).mp ok
    have live := x.live
    rw [atCut,ne_eq,closed_iff] at live
    exact ⟨Nat.lt_of_not_ge live,yes⟩
  rintro ⟨lt,yes⟩
  have live : (run c p s b fuel).search.frontier ≠ [] :=
    fun e => lt.not_ge ((closed_iff ..).mp e)
  exact ⟨(⟨_,live⟩,revision),(exported ..).mpr ⟨rfl,rfl,yes⟩⟩

namespace Controls

open IsolatedExecution.Controls (specimen)

def wantsNo (w : WorldResult Bool Bool ℕ) := !w.answer
def wantsConflict (w : WorldResult Bool Bool ℕ) := w.intents == [10,20]

def permit (revision : ℕ) := revision == 1

/-- At the same cut the report is empty, the underlying run
    already has a positive occurrence, and the negative answer
    is still pending. -/
theorem paused_empty :
    (observe dfs specimen false [] wantsNo permit 1 5).occurrences = [] ∧
    ¬ (observe dfs specimen false [] wantsNo permit 1 5).EstablishesClosedAbsence ∧
    (observe dfs specimen false [] wantsNo permit 1 5).resume?.isSome = true ∧
    (observe dfs specimen false [] wantsNo permit 2 5).resume? = none ∧
    ((observe dfs specimen false [] wantsNo permit 1 8).occurrences.map (·.answer)) = [false] := by
  refine ⟨?_,paused _ _ _ _ _ _ _ (by decide),?_,?_,?_⟩
  · rw [received]
    rfl
  · rw [captured_iff]
    decide
  · rfl
  rw [received]
  rfl

theorem closed_empty :
    (observe fifo specimen false [] wantsConflict permit 1 8).EstablishesClosedAbsence := by
  rw [absence]
  exact ⟨by decide,rfl⟩

end Controls

end Mettapedia.GSLT.Dynamics.IsolatedObservation
