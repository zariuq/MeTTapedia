module

public import Mettapedia.Machines.CMemory.RetainedComposition

/-!
# Separating examples for retained ownership

Two arenas suffice to distinguish a surviving program from a lost literal,
a copy from a dependent call, a stable prefix from a revoked generation,
and a unique release authority from ordinary shared read permission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CMemory.Retained.Controls

open Mettapedia.Machines.CMemory.Borrowing
open Mettapedia.Machines.ArenaHeldResources

def literal : Origin Bool := ⟨false, 0, 1, ⟨10, 0, 4⟩⟩
def mark : Origin Bool := ⟨false, 1, 1, ⟨99, 0, 1⟩⟩
def temporary : Origin Bool := ⟨false, 2, 1, ⟨11, 0, 4⟩⟩
def programPlace : Origin Bool := ⟨true, 0, 1, ⟨20, 0, 16⟩⟩
def callPlace : Origin Bool := ⟨true, 1, 1, ⟨21, 0, 16⟩⟩
def copyPlace : Origin Bool := ⟨true, 2, 1, ⟨22, 0, 16⟩⟩

def source : Owner Bool := ⟨literal, 100, 1, []⟩
def program : Owner Bool := ⟨programPlace, 200, 2, [literal]⟩
def call : Owner Bool := ⟨callPlace, 300, 2, [programPlace]⟩
def image : Owner Bool := program.copy copyPlace 400

def history : World Bool :=
  ⟨fun a => if a then [[(20,1)], [(21,1)], [(22,1)]]
                 else [[(10,1)], [(99,1)], [(11,1)]], ∅⟩

theorem loaded : Valid history [program, source] := by
  refine ⟨?_, by decide, ?_⟩
  · intro _ _ _ _ _
    simp [history]
  · simp [resources, program, source, programPlace, literal, Live, Origin.stamp, history]

theorem running : Valid history [call, program, source] := by
  refine loaded.install (o := call) (by decide) ?_ ?_
  · simp [Live, call, callPlace, history, Origin.stamp]
  · simp [call, programPlace, Live, history, Origin.stamp]

theorem call_requires_literal :
    Needs [call, program, source] callPlace.stamp literal :=
  .via (owner := call) (middle := programPlace) List.mem_cons_self List.mem_cons_self
    (.direct (owner := program) (by simp) List.mem_cons_self)

/-- Inspecting just the immediate call's captures would permit a release
which the full live set forbids. -/
theorem one_edge_is_insufficient :
    MayRelease (reservations call.keeps) source.authority 100 1 ∧
    ¬CanRelease [call, program, source] [] source 100 1 :=
  ⟨by decide, call_requires_literal.excludes_release rfl⟩

theorem duplicate_loans_keep_distinct_names :
    ((reservations [literal, literal]).map LoanOf.id).Nodup ∧
    (reservations [literal, literal]).length = 2 :=
  ⟨reservation_names _, by decide⟩

theorem adjacent_write_only :
    Writable [literal, literal] ⟨10, 4, 1⟩ ∧
      ¬Writable [literal, literal] ⟨10, 3, 1⟩ := by
  rw [writable_iff, writable_iff]
  decide

theorem a_move_keeps_the_dependency_but_changes_the_holder :
    Needs [call.move 301, program, source] callPlace.stamp literal ∧
    ¬MayRelease (reservations (claims [call.move 301, program, source]))
      (call.move 301).authority 300 2 :=
  ⟨(needs_move_iff call 301).mpr call_requires_literal,
   move_excludes_old_holder (os := [call.move 301, program, source]) call 301 (by decide) []⟩

theorem program_releasable : CanRelease [program, source] [] program 200 2 :=
  ⟨List.mem_cons_self, by decide⟩

theorem copying_and_borrowing_differ :
    CanRelease [image, program, source] [] program 200 2 ∧
    ¬CanRelease [call, program, source] [] program 200 2 :=
  ⟨program_releasable.after_copy _ _,
   (Needs.direct (os := [call, program, source]) (owner := call)
     (part := programPlace) List.mem_cons_self List.mem_cons_self).excludes_release rfl⟩

theorem the_copy_still_holds_the_literal :
    Valid (revoke history programPlace.stamp) [image, source] ∧
    ¬CanRelease [image, source] [] source 100 1 := by
  have fresh : copyPlace.region.root ∉ [program, source].map Owner.root := by decide
  have storage : Live history copyPlace := by simp [Live, history, copyPlace, Origin.stamp]
  have result := copy_then_release loaded program_releasable fresh storage 400
  exact ⟨result.1, (result.2 literal List.mem_cons_self).excludes_release rfl⟩

theorem the_last_copy_frees_the_source_for_release :
    Valid (revoke (revoke history programPlace.stamp) copyPlace.stamp) [source] ∧
    CanRelease [source] [] source 100 1 := by
  have final : CanRelease [image, source] [] image 400 2 := ⟨List.mem_cons_self, by decide⟩
  exact ⟨the_copy_still_holds_the_literal.1.release final, List.mem_cons_self, by decide⟩

/-- The order differs by exactly one slot at the cut. Arbitrary release
candidates cannot invalidate an occurrence which is still held. -/
theorem prefix_boundary (candidates : Finset Stamp) :
    Valid (reset history false 2 candidates) [program, source] ∧
    ¬Live (reset history false 2 candidates) temporary ∧
    Live (reset history false 2 candidates) mark := by
  refine ⟨(loaded.reset_iff _ _ _).mpr (by decide), ?_, ?_⟩
  · intro kept
    have := ((live_reset_iff _ _ _ _ _).mp kept).2 rfl
    exact (by decide : ¬temporary.slot < 2) this
  · exact (live_reset_iff _ _ _ _ _).mpr
      ⟨by simp [Live, history, mark, Origin.stamp], fun _ => by decide⟩

theorem choosing_the_wrong_arena_fails :
    MayRewind history false mark (resources [program, source]) ∧
    ¬MayRewind history true mark (resources [program, source]) :=
  ⟨⟨rfl, by simp [Live, history, mark, Origin.stamp], by decide⟩, fun h => Bool.false_ne_true h.1⟩

theorem adding_the_next_borrow_prevents_rewind :
    ¬MayRewind history false mark (temporary :: resources [program, source]) :=
  no_rewind_past_dependency (d := temporary) List.mem_cons_self rfl (by decide)

/-- A different revision at the same arena, slot and byte offsets cannot
make the old reference valid again. -/
theorem reused_slot :
    let later := alloc (reset history false 0 {literal.stamp}) false [(10,2)]
    Live later { literal with revision := 2 } ∧ ¬Live later literal := by
  simp [Live, literal, history, Origin.stamp, reset, alloc]

theorem declaration_cannot_change_generation :
    Covers [literal] [{ literal with region := ⟨10, 1, 2⟩ }] ∧
    ¬Covers [literal] [{ literal with revision := 2 }] := by
  simp [Covers, Origin.Covers, Region.Contains, Region.finish, literal]

end Mettapedia.Machines.CMemory.Retained.Controls
