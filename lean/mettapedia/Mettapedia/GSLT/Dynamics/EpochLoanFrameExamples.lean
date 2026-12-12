module

public import Mettapedia.GSLT.Dynamics.EpochLoanFrames

/-! A borrower owns a private reference to a suspended sibling's value. It may keep the loan
after that sibling exits. The first sweep after the borrower rolls back drops the old epoch. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.Examples

open Mettapedia.GSLT.Dynamics.StoreReachability (Reach)
open SweepAccounting (Census)

inductive Cell where
  | saved | borrowed | scratch
  deriving DecidableEq

def base : Heap Cell Bool where
  region
    | .saved => .epoch 0
    | .borrowed => .epoch 1
    | .scratch => .owned true
  pointsTo _ _ := False
  staticRoot _ := False
  slot _ := False
  ownerRoot owner cell := (owner = true ∧ cell = .saved) ∨ (owner = false ∧ cell = .borrowed)
  live _ := True
  current := 2
  holds owner e := (owner = true ∧ e = 0) ∨ (owner = false ∧ e = 1)

theorem base_sound : base.WellFormed where
  staticClosed edge _ := edge.elim
  epochClosed edge _ := edge.elim
  staticRoots root := root.elim
  slotsCurrent slot := slot.elim
  ownerRoots _ source := by
    rcases source with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inr ⟨0, rfl, .inl ⟨rfl, rfl⟩⟩)
    · exact .inr (.inr ⟨1, rfl, .inr ⟨rfl, rfl⟩⟩)
  ownedBounded edge _ := edge.elim

def initial : State Cell Bool := ⟨base, fun _ => [], fun _ => true⟩
def paused := initial.suspend false

theorem paused_sound : paused.Sound where
  base := base_sound
  liveFrame _ _ inside := by cases inside
  roots _ _ inside := by cases inside
  references _ _ inside := by cases inside

theorem pause_is_not_release : ¬ paused.canRun false ∧ paused.visible.holds false 1 :=
  ⟨State.suspend_quiet initial false, .inl (.inr ⟨rfl, rfl⟩)⟩

theorem paused_can_resume : (paused.resume false).canRun false := State.resume_runs _ _ trivial

def loan : Frame Cell := ⟨[], [⟨.scratch, .borrowed, 1⟩]⟩

theorem licensed : paused.Loan false true loan where
  lenderLive := trivial
  borrowerLive := trivial
  available cell epoch inside := by
    have eq : (cell, epoch) = (Cell.borrowed, 1) := List.mem_singleton.mp inside
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨.inl (.inr ⟨rfl, rfl⟩), rfl⟩
  privateSources ref inside := by
    have same : ref = ⟨.scratch, .borrowed, 1⟩ := List.mem_singleton.mp inside
    subst ref
    rfl

def afterExit := (paused.pushLoan true loan).detach false
def rolledBack := afterExit.restore true (paused.frames true).length

theorem before_rollback : afterExit.Sound := State.detach_sound (State.push_sound paused_sound licensed) false
theorem after_rollback : rolledBack.Sound := State.restore_sound before_rollback _ _

theorem borrow_keeps_value : Reach afterExit.visible.store .borrowed ∧ ¬ afterExit.visible.Freeable 1 :=
  State.loan_outlives_lender licensed (by decide) (by show (Cell.borrowed, 1) ∈ [_]; simp)

theorem detach_is_not_pause : ¬ (afterExit.resume false).canRun false := State.detached_cannot_resume _ _

private theorem empty_frames (o : Bool) : rolledBack.frames o = [] := by
  cases o <;> rfl

theorem rollback_removes_reference :
    afterExit.visible.pointsTo .scratch .borrowed ∧ ¬ rolledBack.visible.pointsTo .scratch .borrowed := by
  refine ⟨.inr ⟨true, loan, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl⟩, ?_⟩
  rintro (baseEdge | ⟨owner, frame, present, _⟩)
  · exact baseEdge
  · rw [empty_frames] at present
    cases present

def live : Census afterExit.heap where
  owners := {true}
  epochs o := if o then {0} else ∅
  live_exact o := by cases o <;> simp [afterExit, paused, initial, base, State.detach, State.pushLoan, State.suspend, Heap.exit]
  held_exact o member e := by
    obtain rfl : o = true := Finset.mem_singleton.mp member
    simp [afterExit, paused, initial, base, State.detach, State.pushLoan, State.suspend, Heap.exit]

def queuedBefore := (afterExit.census live).queue [0, 1, 2]
def queuedAfter := (rolledBack.census live).queue [0, 1, 2]

theorem first_sweep_waits : queuedBefore = [] := by decide +kernel
theorem released_at_next_sweep : queuedAfter = [1] := by decide +kernel

theorem saved_value_survives : Reach (rolledBack.reap queuedAfter).visible.store .saved := by
  apply (State.sweep_safe after_rollback live [0, 1, 2]).2 _ |>.mpr
  exact .root (.inr (.inr ⟨true, ⟨trivial, by decide⟩, .inl (.inl ⟨rfl, rfl⟩)⟩))

theorem borrowed_value_disappears : ¬ Reach (rolledBack.reap queuedAfter).visible.store .borrowed := by
  intro kept
  have still := (State.sweep_safe after_rollback live [0, 1, 2]).2 .borrowed |>.mp kept
  cases still with
  | root rooted =>
    rcases rooted with noStatic | noSlot | ⟨o, alive, permanent | temporary⟩
    · exact noStatic
    · exact noSlot
    · rcases permanent with ⟨rfl, bad⟩ | ⟨left, _⟩
      · cases bad
      · exact alive.2 left
    · obtain ⟨f, present, _⟩ := temporary
      rw [empty_frames] at present
      cases present
  | step _ edge =>
    rcases edge with noEdge | ⟨o, f, present, _⟩
    · exact noEdge
    · rw [empty_frames] at present
      cases present

/-- Negative control: release just the epoch obligation without rolling back its reference. -/
def forgotOnlyHold : Heap Cell Bool :=
  { afterExit.visible with holds := fun owner e => afterExit.visible.holds owner e ∧ e ≠ 1 }

theorem false_release : forgotOnlyHold.Freeable 1 ∧ Reach forgotOnlyHold.store .borrowed :=
  ⟨⟨by decide, fun _ _ held => held.2 rfl⟩, borrow_keeps_value.1⟩

theorem false_release_breaks_soundness : ¬ forgotOnlyHold.WellFormed := by
  intro wf
  exact Heap.freeable_unreachable wf false_release.1 false_release.2 rfl

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.Examples
