module

public import Mettapedia.Languages.MeTTa.PeTTa.DispatchErrorScope
public import Mettapedia.Languages.MeTTa.OSLFCore.Atom
public import Mettapedia.Machines.ErrorBoundaryContracts.ScopedCollection

/-!
# PeTTa's bounded collections and dispatch scope

The dispatch source judgment determines which raising paths recover.
A normal returned atom is data even when its head is `Error`.
Scope-wide cutoff and branch-local recovery are different laws;
the raise-free case identifies their answer observations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.BoundedObservations

open Mettapedia.Machines
open Mettapedia.Machines.ErrorBoundaryContracts
open RunContracts.ScopedOutcome (Outcome)
open DispatchErrorScope (Path recoverList cutoff)

variable {A E S : Type}

def tag : Path A E → Outcome A E
  | .answer value => .value value
  | .raise error => .raised error

theorem tag_answers (paths : List (Path A E)) : BranchOutcomes.values (paths.map tag) = recoverList paths := by
  induction paths with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | answer value => exact congrArg (value :: ·) ih
    | raise error => exact ih

theorem branch_local_selection (paths : List (Path A E)) (bound : Nat) :
    ScopedCollection.result
      (ScopedCollection.collect .recoverPath (RunStop.complete : RunStop S) paths.length bound (paths.map tag)) =
        some (.ok ((recoverList paths).take bound)) := by
  rw [show paths.length = (paths.map tag).length by simp, ScopedCollection.recovered_select, tag_answers]

theorem agrees_with_dispatch_cutoff_on_raise_free_body (paths : List (Path A E))
    (clean : ∀ path ∈ paths, path.raised = false) (bound : Nat) :
    ScopedCollection.result
      (ScopedCollection.collect .recoverPath (RunStop.complete : RunStop S) paths.length bound (paths.map tag)) =
        some (.ok ((cutoff paths).take bound)) := by
  rw [branch_local_selection, DispatchErrorScope.cutoff_eq_recoverList_of_no_raise paths clean]

theorem permuted_dispatch_selects_the_right_number {actual canonical : List (Path A E)}
    (scheduled : actual.Perm canonical) (bound : Nat) :
    ∃ chosen : List A, ∃ unseen : Multiset A,
      ScopedCollection.result
        (ScopedCollection.collect .recoverPath (RunStop.complete : RunStop S)
          actual.length bound (actual.map tag)) = some (.ok chosen) ∧
      chosen.length = min bound (recoverList canonical).length ∧
      (chosen : Multiset A) + unseen = DispatchErrorScope.recover (canonical : Multiset (Path A E)) := by
  obtain ⟨values, later, read, size, bag⟩ :=
    ScopedCollection.recovered_bag_prefix (S := S) (scheduled.map tag) bound
  refine ⟨values, later, by simpa only [List.length_map] using read, ?_, ?_⟩
  · simpa only [tag_answers] using size
  · simpa only [DispatchErrorScope.recover_coe, tag_answers] using bag

theorem dispatch_diagnostics_are_reached_raises (policy : ScopedCollection.FaultPolicy)
    (paths : List (Path A E)) (bound fuel : Nat) (ending : RunStop S) (index : Nat) (error : E) :
    (index, error) ∈ (ScopedCollection.inspect policy bound fuel (paths.map tag) ending).diagnostics ↔
      index < (ScopedCollection.collect policy ending fuel bound (paths.map tag)).inspected ∧
        paths[index]? = some (.raise error) := by
  unfold ScopedCollection.inspect SearchDiagnostics.retain
  rw [SearchDiagnostics.findings_iff, List.getElem?_map]
  refine and_congr_right fun _ => ?_
  cases found : paths[index]? with
  | none => simp
  | some path =>
    cases path <;> simp [tag, WitnessEvidence.fault?]

namespace Examples

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def datum := Atom.error (.symbol "message") (.symbol "data")
def seven : Atom := .grounded (.int 7)
def paths : List (Path Atom String) :=
  [.answer datum, .raise "raised", .answer seven, .answer seven]

theorem literal_error_uses_a_slot_but_a_recovered_raise_does_not :
    ScopedCollection.result
      (ScopedCollection.collect .recoverPath (RunStop.complete : RunStop Unit) 4 2 (paths.map tag)) =
        some (.ok [datum, seven]) ∧
    (ScopedCollection.inspect .recoverPath 2 4 (paths.map tag) (RunStop.complete : RunStop Unit)).diagnostics =
      [(1, "raised")] := ⟨rfl, rfl⟩

theorem branch_local_dispatch_is_not_scope_cutoff :
    recoverList paths = [datum, seven, seven] ∧ cutoff paths = [datum] := ⟨rfl, rfl⟩

theorem ordinary_collection_propagates_the_reached_raise :
    ScopedCollection.result
      (ScopedCollection.collect .propagate (RunStop.complete : RunStop Unit) 4 2 (paths.map tag)) =
      some (.error "raised") := rfl

end Examples

end Mettapedia.Languages.MeTTa.PeTTa.BoundedObservations
