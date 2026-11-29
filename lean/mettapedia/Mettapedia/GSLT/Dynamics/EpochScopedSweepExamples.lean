import Mettapedia.GSLT.Dynamics.EpochRelocation
import Mettapedia.GSLT.Dynamics.EpochLoanFrameExamples

/-!
# A suspended loan, rollback, and an independent universe

Two universes may use the same numeric epoch names. Only the selected one runs the sweep.
Within it, a suspended or detached lender is not a licence to collect the borrower's value.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep.Examples

open RollbackMarks
open Mettapedia.GSLT.Dynamics.StoreReachability (Reach)
open Mettapedia.Machines

abbrev Cell := LoanFrames.Examples.Cell
private abbrev State := Guarded Cell Bool Bool
private abbrev Arena := Universe Cell Bool Bool

private def start : State := ⟨LoanFrames.Examples.paused, GenerationInvalidation.initial⟩
private def baseMark : Mark Bool Bool := ⟨true, false, 1⟩
private def loanMark : Mark Bool Bool := ⟨true, true, 1⟩

private def remember (s : State) (slot : Bool) : State := ((register 2 s true slot).map Prod.snd).getD s

private def checkpoint := remember start false
private def borrowed := borrow checkpoint true LoanFrames.Examples.loan
private def marked := remember borrowed true
private def unshared := detach marked false

private def rewind (s : State) : State := (rollback s true baseMark).getD s

def before : Arena :=
  ⟨unshared, LoanFrames.Examples.live, [true], rfl, [0, 1, 2], by decide⟩

private def after : Arena :=
  ⟨rewind unshared, LoanFrames.Examples.live, [true], rfl, [0, 1, 2], by decide⟩

private def foreign : Arena := { before with inventory := [0, 1, 2, 3], distinct := by decide }

private def world (point : Arena) : Bool → Arena
  | false => point
  | true => foreign

theorem checkpoints_are_issued :
    register 2 start true false = some (baseMark, checkpoint) ∧
    register 2 borrowed true true = some (loanMark, marked) ∧
    rollback unshared true baseMark = some after.state := ⟨rfl, rfl, rfl⟩

theorem drop_only_after_rollback :
    (offer (some false) true true false (world before) false).inventory = [0, 1, 2] ∧
    (offer (some false) true true false (world after) false).inventory = [0, 2] := ⟨rfl, rfl⟩

theorem shared_epoch_numbers_do_not_select_the_foreign_universe :
    (offer (some false) true true false (world after) true).inventory = [0, 1, 2, 3] ∧
    (offer (some true) true true true (world after) true).inventory = [0, 1, 2] := ⟨rfl, rfl⟩

theorem wrong_scope_or_guard_cannot_collect :
    (offer (some true) true true false (world after) false).inventory = [0, 1, 2] ∧
    (offer (some false) false true false (world after) false).inventory = [0, 1, 2] ∧
    (offer (some false) true false false (world after) false).inventory = [0, 1, 2] := ⟨rfl, rfl, rfl⟩

private theorem start_sound : Sound 2 start where
  loans := LoanFrames.Examples.paused_sound
  table := GenerationInvalidation.initial_wellFormed 2 (by decide)
  marks _ _ _ found _ := by cases found

private theorem marked_sound : Sound 2 marked :=
  register_sound (borrow_sound (register_sound start_sound trivial checkpoints_are_issued.1)
    LoanFrames.Examples.licensed) trivial checkpoints_are_issued.2.1

theorem before_sound : Sound 2 before.state := detach_sound marked_sound false

theorem eligible_sweep_preserves_saved_value :
    Reach (offer (some false) true true false (world after) false).state.loans.visible.store .saved := by
  have valid := rollback_sound (detach_sound marked_sound false) checkpoints_are_issued.2.2
  exact (admitted_keeps_reach false (world after) valid).2 _ |>.mpr
    (.root (.inr (.inr ⟨true, ⟨trivial, by decide⟩, .inl (.inl ⟨rfl, rfl⟩)⟩)))

private def sameDepth := borrow (rewind marked) true LoanFrames.Examples.loan

private theorem can_borrow_again : (rewind marked).loans.Loan false true LoanFrames.Examples.loan where
  lenderLive := trivial
  borrowerLive := trivial
  available c epoch entry := by
    obtain ⟨oldRoot, sameRegion⟩ := LoanFrames.Examples.licensed.available c epoch entry
    refine ⟨?_, sameRegion⟩
    rcases oldRoot with permanent | ⟨frame, had, _⟩
    · exact .inl permanent
    · change frame ∈ [] at had
      cases had
  privateSources := LoanFrames.Examples.licensed.privateSources

/-- The lender is still live here, so rollback permits a subsequent identical loan. A
numeric-depth-only check would accept the deeper mark, even though it was revoked. -/
theorem same_depth_is_not_the_same_mark :
    (rewind marked).loans.Loan false true LoanFrames.Examples.loan ∧
    lookup marked.table loanMark = some (sameDepth.loans.frames true).length ∧
    lookup sameDepth.table loanMark = none ∧ (rollback sameDepth true loanMark).isNone = true :=
  ⟨can_borrow_again, rfl, rfl, rfl⟩

private def reattached := attach (detach unshared true) true
private def newMark : Mark Bool Bool := ⟨true, false, 2⟩
private def renewed := remember reattached false

theorem reattach_starts_clean_and_issues_a_new_stamp :
    ¬ reattached.loans.visible.ownerRoot true .saved ∧
    register 2 reattached true false = some (newMark, renewed) ∧
    lookup renewed.table newMark = some 0 ∧ lookup renewed.table baseMark = none :=
  ⟨(fresh_holder_is_empty (detach unshared true) true).2.2.1 _, rfl, rfl, rfl⟩

theorem exhausted_stamps_do_not_wrap : (register 1 reattached true false).isNone = true := rfl

private def physical : Universe.Physical Cell String
  | .saved => some ("saved", [])
  | .borrowed => some ("borrowed", [])
  | .scratch => some ("private", [.borrowed, .borrowed])

private theorem physical_represents : Universe.Represents before physical where
  edges a b := by
    have actual : before.state.loans.visible.pointsTo a b ↔ a = .scratch ∧ b = .borrowed := by
      constructor
      · rintro (impossible | ⟨owner, frame, installed, ref, written, rfl, rfl⟩)
        · exact impossible.elim
        · cases owner with
          | false => change frame ∈ [] at installed; cases installed
          | true =>
            change frame ∈ [LoanFrames.Examples.loan] at installed
            obtain rfl := List.mem_singleton.mp installed
            change ref ∈ [Reference.mk (LoanFrames.Examples.Cell.scratch) .borrowed 1] at written
            obtain rfl := List.mem_singleton.mp written
            exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact .inr ⟨true, LoanFrames.Examples.loan, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl⟩
    rw [actual]
    cases a <;> cases b <;> simp [MovingCollectionHolders.Edge, physical]
  allocated a _ := by cases a <;> simp [physical]

theorem private_move_preserves_every_borrowed_edge :
    before.heapAfter true physical (.inl .scratch) = none ∧
    before.heapAfter true physical (.inr .scratch) = some ("private", [.inl .borrowed, .inl .borrowed]) ∧
    before.heapAfter true physical (.inl .borrowed) = some ("borrowed", []) ∧
    before.heapAfter true physical (.inr .borrowed) = none := ⟨rfl, rfl, rfl, rfl⟩

theorem reachable_private_value_survives_relocation (depth : Nat) :
    let view := MovingCollectionHolders.unfold (before.heapAfter true physical) depth (.inr .scratch)
    view = MovingCollectionHolders.unfold physical depth .scratch ∧ ¬ view.Dangles := by
  have root : Reach before.state.loans.visible.store .scratch := .root
    (.inr (.inr ⟨true, ⟨trivial, by decide⟩,
      .inr ⟨LoanFrames.Examples.loan, List.mem_cons_self, .inr ⟨_, List.mem_cons_self, rfl⟩⟩⟩))
  exact Universe.unfolds_and_never_dangles before_sound.loans physical_represents true root depth

private def alsoCopyShared : Universe.Physical (Cell ⊕ Cell) String :=
  MovingCollectionHolders.collect physical (fun c => c = .scratch ∨ c = .borrowed) (fun _ => False)

/-- Copying the borrowed child to make the moved subgraph closed changes an identity
observation even though both copies unfold to the same value. -/
theorem copying_a_borrowed_child_splits_identity :
    alsoCopyShared (.inr .scratch) = some ("private", [.inr .borrowed, .inr .borrowed]) ∧
    MovingCollectionHolders.unfold alsoCopyShared 2 (.inl .borrowed) =
      MovingCollectionHolders.unfold alsoCopyShared 2 (.inr .borrowed) ∧
    (Sum.inl .borrowed : Cell ⊕ Cell) ≠ .inr .borrowed := ⟨rfl, rfl, Sum.inl_ne_inr⟩

theorem selected_private_region_moves_without_moving_the_foreign_one :
    let result := offerMove (some false) true true false true (world before) (fun _ => physical)
    (result false).2 (.inr .scratch) = some ("private", [.inl .borrowed, .inl .borrowed]) ∧
    (result true).2 (.inr .scratch) = none ∧
    (result true).2 (.inl .scratch) = some ("private", [.inl .borrowed, .inl .borrowed]) := ⟨rfl, rfl, rfl⟩

theorem a_detached_holder_cannot_relocate_the_world :
    let result := offerMove (some false) true true false false (world after) (fun _ => physical)
    (result false).1.inventory = [0, 1, 2] ∧ (result false).2 (.inr .scratch) = none := ⟨rfl, rfl⟩

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep.Examples
