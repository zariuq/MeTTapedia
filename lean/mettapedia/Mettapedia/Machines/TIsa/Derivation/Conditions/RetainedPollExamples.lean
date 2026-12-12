module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedPoll
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursorExamples
public import Mettapedia.GSLT.Dynamics.EpochAllocationWindowExamples

/-! The saved cell holds the continuation after the first of two equal
answers. While its lender is detached the paused loan still protects its
shared child. Moving the private cell does not replay the first answer. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedPoll.Examples

open Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames
open Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.Examples (loan)
open Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep
open Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep.Examples
  (Cell before before_sound borrowedLoop loop_origin loop_keeps_holders loan_owner_is_listed)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open Rows (Bindings matcher)
open FiringCursorExamples (service rule plan poll initial start first remaining resumed_keeps_equal_occurrences)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

def physical : Universe.Physical Cell (Config Nat RTm Expr Bindings)
  | .scratch => some (first.rest, [.borrowed, .borrowed])
  | .saved | .borrowed => some (start, [])

private theorem holds_cursor (n : Nat) : (borrowedLoop n).domain.state.loans.scopedRoot true .scratch := by
  refine ⟨loan, ?_, .inr ⟨⟨.scratch, .borrowed, 1⟩, List.mem_cons_self, rfl⟩⟩
  rw [(loop_keeps_holders n).1]
  exact List.mem_cons_self

private theorem borrower_alive (n : Nat) : (borrowedLoop n).domain.state.loans.heap.live true := by
  rw [(loop_keeps_holders n).2]
  exact ⟨trivial, by decide⟩

private theorem at_store : FiringFrontier.AtStore 1 initial first.rest := by
  simp only [first, poll, FiringCursor.compiled_eq]
  exact (FiringCursor.collect_invariant matcher service [rule] 32 1 start (.inl rfl)).1

def moved :=
  offerMove (some false) true true false true (fun _ => before) (fun _ => physical)

private theorem private_address_moves : before.location true .scratch = .inr .scratch := rfl

theorem moved_poll_preserves_remaining :
    fromCell poll 32 4 (moved false).2 (.inr .scratch) = some remaining := by
  have resumed := selected_poll matcher service [rule] plan (fun _ : Bool => before) (fun _ => physical)
    false true (loan_owner_is_listed 0) before_sound.loans (borrower_alive 0) (holds_cursor 0)
    (show physical .scratch = some (first.rest, [.borrowed, .borrowed]) from rfl) 32 4
  simpa only [moved, poll, remaining, FiringCursor.compiled_eq, private_address_moves] using resumed

theorem stale_private_placement_cannot_resume :
    fromCell poll 32 4 (moved false).2 (.inl .scratch) = none := rfl

theorem wrong_universe_cannot_use_moved_placement :
    fromCell poll 32 4 (moved true).2 (.inr .scratch) = none := rfl

theorem moved_root_keeps_both_shared_references :
    (moved false).2 (.inr .scratch) = some (first.rest, [.inl .borrowed, .inl .borrowed]) := rfl

/-- In this charging model each complete epoch and marked slot costs
one unit, and the private area costs two. The example runs arbitrarily
many allocations before actually loading the retained cursor. -/
theorem loop_resumes_with_nine_units (elapsed : Nat) :
    let reached := borrowedLoop elapsed
    let selected := offerMove (some ()) true true () true (fun _ => reached.domain) (fun _ => physical) ()
    ∃ packet : FiringCursor.Packet Nat RTm Expr Bindings,
      fromCell poll 32 4 selected.2 (reached.domain.location true .scratch) = some packet ∧
      packet.found.map (fun m => m.base.made) = [[.sym 4], [.sym 9]] ∧
      packet.stop = .drained ∧
      (selected.1.state.loans.resume true).canRun true ∧
      selected.1.inventory.toFinset.card + 2 + (⟨selected.1, 0⟩ : Window Cell Bool Bool).markSlots.card ≤ 9 := by
  obtain ⟨origin, ran, safe, paid⟩ := loop_origin elapsed
  obtain ⟨packet, resumes, exactly, _, runnable, charge⟩ :=
    poll_after_bounded_run matcher service [rule] plan ran safe paid physical true (loan_owner_is_listed elapsed)
      (borrower_alive elapsed) (holds_cursor elapsed) (address := .scratch) (cursor := first.rest)
      (references := [.borrowed, .borrowed]) rfl at_store 32 4 (fun _ => 1) (fun _ => 1) 2 2 1 1
      (by decide) (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  have answer : packet = remaining := by
    simpa only [remaining, poll, FiringCursor.compiled_eq] using exactly
  refine ⟨packet, resumes, ?_, ?_, runnable, ?_⟩
  · rw [answer]
    exact resumed_keeps_equal_occurrences.2.2.2
  · rw [answer]
    exact resumed_keeps_equal_occurrences.2.1
  · simpa using charge

end Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedPoll.Examples
