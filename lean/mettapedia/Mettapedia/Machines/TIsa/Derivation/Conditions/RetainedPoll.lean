module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursor
public import Mettapedia.GSLT.Dynamics.EpochAllocationWindow
public import Mettapedia.GSLT.Dynamics.EpochRelocation

/-!
# Polling a saved continuation after scoped collection

The suspended cursor is read from a cell of the reached heap. A live
loan frame protects that cell, including when publication has been
paused. A selected collection forwards its address and child list.
The ordinary or specialized poll can now read the restored cursor,
without acquiring publication authority. Its exact outcome includes
the pending frontier and source debit.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedPoll

open Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames
open Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep
open Mettapedia.GSLT.Dynamics.StoreReachability (Reach)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (RuleWithCondition)
open Mettapedia.Machines.MovingCollectionHolders (forward_entry)

variable {Address Owner Slot F T V B : Type} [DecidableEq Owner]

def fromCell (poll : FiringCursor.Poll F T V B) (fuel quota : Nat)
    (heap : Universe.Physical Address (Config F T V B)) (address : Address) :
    Option (FiringCursor.Packet F T V B) :=
  (heap address).map fun entry => FiringCursor.collect poll fuel quota entry.1

private theorem cell_reachable {d : Universe Address Owner Slot} {owner : Owner} {address : Address}
    (alive : d.state.loans.heap.live owner) (saved : d.state.loans.scopedRoot owner address) :
    Reach d.state.loans.visible.store address :=
  .root (.inr (.inr ⟨owner, alive, .inr saved⟩))

/-- Address forwarding preserves the actual cell that owns the saved
cursor, including the order and sharing of its outgoing references. -/
theorem cell_after_move {d : Universe Address Owner Slot} (sound : d.state.loans.Sound)
    (heap : Universe.Physical Address (Config F T V B)) (collector : Owner) {borrower : Owner} {address : Address}
    (alive : d.state.loans.heap.live borrower) (saved : d.state.loans.scopedRoot borrower address) :
    d.heapAfter collector heap (d.location collector address) =
      (heap address).map (fun entry => (entry.1, entry.2.map (d.location collector))) :=
  forward_entry heap (d.moves collector) d.drops (.inl (Universe.drops_no_live_cell sound (cell_reachable alive saved)))

variable [DecidableEq V] [DecidableEq F] [DecidableEq T] [DecidableEq B]
  (M : Matcher T V B) (A : Answers F T V B) (P : List (RuleWithCondition F T)) (specialized : SpecializedAsks M A)

/-- Resume the same reached cursor at the selected universe, without
reopening the source search. Both success and a budget-limited response
keep their ordinary meaning. The heap witness is read, not proposed. -/
theorem selected_poll {U : Type} [DecidableEq U]
    (world : U → Universe Address Owner Slot) (physical : U → Universe.Physical Address (Config F T V B))
    (target : U) (collector : Owner) (listed : collector ∈ (world target).census.owners)
    (sound : (world target).state.loans.Sound) {borrower : Owner} {address : Address}
    (alive : (world target).state.loans.heap.live borrower)
    (saved : (world target).state.loans.scopedRoot borrower address)
    {cursor : Config F T V B} {references : List Address}
    (stored : physical target address = some (cursor, references)) (fuel quota : Nat) :
    let collected := offerMove (some target) true true target collector world physical target
    fromCell (FiringCursor.compiled M A P specialized) fuel quota collected.2
        ((world target).location collector address) =
      some (FiringCursor.collect (FiringCursor.ordinary M A P) fuel quota cursor) := by
  dsimp only
  rw [offerMove_admitted target collector world physical listed]
  simp only [fromCell, cell_after_move sound (physical target) collector alive saved, stored, Option.map_some,
    FiringCursor.compiled_eq M A P specialized]

section Accounting

variable [DecidableEq Slot] [Fintype Owner] [Fintype Slot]

/-- The allocation run supplies the soundness needed to read the
collected cursor, as well as a bound on the whole charged arena. The
retained frontier and the byte bound refer to the same reached window. -/
theorem poll_after_bounded_run {limit window holders perHolder : Nat} {initial reached : Window Address Owner Slot}
    (run : Relation.ReflTransGen (Window.Advances limit window holders perHolder) initial reached)
    (sound : RollbackMarks.Sound limit initial.domain.state)
    (charged : Window.Bounded window (1 + holders * perHolder) initial)
    (physical : Universe.Physical Address (Config F T V B)) (collector : Owner)
    (listed : collector ∈ reached.domain.census.owners)
    {borrower : Owner} {address : Address} (alive : reached.domain.state.loans.heap.live borrower)
    (saved : reached.domain.state.loans.scopedRoot borrower address)
    {cursor : Config F T V B} {references : List Address} (stored : physical address = some (cursor, references))
    {capacity : Nat} {store : Store V} (atStore : FiringFrontier.AtStore capacity store cursor)
    (fuel quota : Nat) (epochBytes : Nat → Nat) (markBytes : Owner × Slot → Nat)
    (privateBytes maxPrivate maxEpoch maxMark : Nat) (privateBound : privateBytes ≤ maxPrivate)
    (epochBound : ∀ e ∈ reached.domain.inventory, epochBytes e ≤ maxEpoch)
    (markBound : ∀ key ∈ reached.markSlots, markBytes key ≤ maxMark) :
    let selected := offerMove (some ()) true true () collector (fun _ => reached.domain) (fun _ => physical) ()
    ∃ packet : FiringCursor.Packet F T V B,
      fromCell (FiringCursor.compiled M A P specialized) fuel quota selected.2
        (reached.domain.location collector address) = some packet ∧
      packet = FiringCursor.collect (FiringCursor.ordinary M A P) fuel quota cursor ∧
      cursor.pending M A P = packet.found ++ packet.rest.pending M A P ∧
      (selected.1.state.loans.resume borrower).canRun borrower ∧
      (∑ e ∈ selected.1.inventory.toFinset, epochBytes e) + privateBytes +
        (∑ k ∈ (⟨selected.1, 0⟩ : Window Address Owner Slot).markSlots, markBytes k) ≤
        (1 + holders * perHolder + (window - 1)) * maxEpoch + maxPrivate +
          (Fintype.card Owner * Fintype.card Slot) * maxMark := by
  have proved := Window.run_bounded run sound charged
  have selected : (offerMove (some ()) true true () collector (fun _ => reached.domain) (fun _ => physical) ()).1 =
      reached.domain.sweep := by
    rw [offerMove_admitted () collector (fun _ => reached.domain) (fun _ => physical) listed]
    simp [offer]
  refine ⟨FiringCursor.collect (FiringCursor.ordinary M A P) fuel quota cursor, ?_, rfl, ?_, ?_, ?_⟩
  · exact selected_poll M A P specialized (fun _ : Unit => reached.domain) (fun _ => physical) () collector
      listed proved.1.loans alive saved stored fuel quota
  · exact (FiringCursor.collect_invariant M A P fuel quota cursor atStore).2.1
  · rw [selected]
    apply State.resume_runs
    exact congrFun (RollbackMarks.reap_unchanged reached.domain.state.loans reached.domain.queue).2.1 borrower ▸ alive
  · rw [selected]
    have slots : (⟨reached.domain.sweep, 0⟩ : Window Address Owner Slot).markSlots = reached.markSlots := rfl
    rw [slots]
    have sub : reached.domain.sweep.inventory.toFinset ⊆ reached.domain.inventory.toFinset := by
      intro epoch kept
      rw [List.mem_toFinset] at kept ⊢
      exact (List.mem_filter.mp kept).1
    have reduced := Finset.sum_le_sum_of_subset sub (f := epochBytes)
    exact (Nat.add_le_add_right (Nat.add_le_add_right reduced _) _).trans
      (Window.run_bytes run sound charged epochBytes markBytes privateBytes maxPrivate maxEpoch maxMark
        privateBound epochBound markBound)

end Accounting

end Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedPoll
