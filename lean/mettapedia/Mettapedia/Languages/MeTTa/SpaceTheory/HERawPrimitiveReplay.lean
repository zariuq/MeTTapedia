module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliationReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawSnapshotRestore
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify
-- Kernel cbv reduction needs Nat.repr body from Init.Data.Repr for RawBindingSnapshots.handle.
import all Init.Data.Repr

/-!
# Completed HE binding primitives survive immutable history growth

An appended snapshot cannot revise a completed match or a completed
restoration. Only completed words are covered by this law. More depth can
resolve a comparison that did not previously have a result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame)
open RawBindingReconciliation (Profile Query ask evaluate queryCovered traverseWord)
open RawBindingReconciliation.Replay (Ready completed_query_replays completed_query_covered extends_snapshot_history)
open RawBindingSnapshots (Store Result ReadsWord ReadsPacket)
open RawBindingSnapshots.Equality (GroundDecision)

private theorem coverage_guard_exact {A : Type} (profile : Profile) (depth : Nat) {query : Query (Option A)}
    (checked : Ready query) :
    (if queryCovered profile depth query then (run (evaluate profile depth) query).answer else none) =
      (run (evaluate profile depth) query).answer := by
  cases ready : (run (evaluate profile depth) query).answer with
  | none => simp
  | some out => simp [completed_query_covered profile depth checked ready]

private theorem unify_query_checked (caller : Frame) (left right : Value) : Ready (HERawUnify.matchAndMerge caller left right) := by
  unfold HERawUnify.matchAndMerge
  apply (Ready.ask _).thenChecked
  intro found
  apply Ready.traverse
  intro selected
  exact (Ready.ask _).map RawBindingReconciliation.nonLooping

/-- The partial read word itself suffices: a finished word is covered,
and an open word is not made into an answer by a coverage test. -/
theorem unify_one_query (profile : Profile) (caller : Frame) (left right : Value) (depth : Nat) :
    HERawUnify.capture profile caller left right depth =
      (run (evaluate profile depth) (HERawUnify.matchAndMerge caller left right)).answer :=
  coverage_guard_exact profile depth (unify_query_checked caller left right)

theorem completed_unify_survives_append (profile : Profile) (ordinary : GroundDecision)
    (history suffix : Store) (comparison moreComparison depth extra : Nat) (caller : Frame) (left right : Value)
    {word : List Frame} (finished : HERawUnify.capture (profile.atSnapshots ordinary history comparison)
      caller left right depth = some word) :
    HERawUnify.capture (profile.atSnapshots ordinary (history ++ suffix) (comparison + moreComparison))
      caller left right (depth + extra) = some word := by
  rw [unify_one_query] at finished ⊢
  have same := completed_query_replays (extends_snapshot_history profile ordinary history suffix comparison moreComparison)
    depth extra (unify_query_checked caller left right) finished
  rw [same,finished]

private theorem reads_word_append {history : Store} {pairs : List Value} {rows : List Result}
    (reads : ReadsWord history pairs rows) (suffix : Store) : ReadsWord (history ++ suffix) pairs rows := by
  induction reads with
  | nil => exact .nil
  | cons first _ ih =>
    obtain ⟨status,token,shape,loaded⟩ := first
    exact .cons ⟨status,token,shape,loaded.append suffix⟩ ih

private theorem reads_packet_append {history : Store} {packed : Value} {rows : List Result}
    (reads : ReadsPacket history packed rows) (suffix : Store) : ReadsPacket (history ++ suffix) packed rows := by
  obtain ⟨status,pairs,shape,reads⟩ := reads
  exact ⟨status,pairs,shape,reads_word_append reads suffix⟩

private theorem restoration_query_checked (caller : Frame) (rows : List Result) : Ready (HERawSnapshotRestore.prepare caller rows) := by
  unfold HERawSnapshotRestore.prepare
  apply Ready.traverse
  intro source
  exact (Ready.ask _).map (List.filterMap (HERawSnapshotRestore.accept source.1))

theorem restore_one_query (profile : Profile) (depth : Nat) (history : Store) (caller : Frame) (packet : Value) :
    HERawSnapshotRestore.restore profile depth history caller packet =
      match RawBindingSnapshots.readPacket history packet with
      | none => some .malformed
      | some rows => (run (evaluate profile depth) (HERawSnapshotRestore.prepare caller rows)).answer.map
          HERawSnapshotRestore.Outcome.ready := by
  cases decoded : RawBindingSnapshots.readPacket history packet with
  | none => simp [HERawSnapshotRestore.restore,decoded]
  | some rows =>
    by_cases enough : queryCovered profile depth (HERawSnapshotRestore.prepare caller rows) = true
    · simp [HERawSnapshotRestore.restore,decoded,enough]
    · have same := congrArg (Option.map HERawSnapshotRestore.Outcome.ready)
        (coverage_guard_exact profile depth (restoration_query_checked caller rows))
      simp only [HERawSnapshotRestore.restore,decoded,ite_eq_right enough]
      simpa only [ite_eq_right enough,Option.map_none] using same

theorem completed_restore_survives_append (profile : Profile) (ordinary : GroundDecision) (history suffix : Store)
    (comparison moreComparison depth extra : Nat) (caller : Frame) (packet : Value) {word : List Result}
    (finished : HERawSnapshotRestore.restoreAt profile ordinary depth comparison history caller packet = some (.ready word)) :
    HERawSnapshotRestore.restoreAt profile ordinary (depth + extra) (comparison + moreComparison)
      (history ++ suffix) caller packet = some (.ready word) := by
  obtain ⟨rows,decoded,_,prepared⟩ := (HERawSnapshotRestore.ready_iff ..).mp finished
  have result : (run (evaluate (profile.atSnapshots ordinary history comparison) depth)
      (HERawSnapshotRestore.prepare caller rows)).answer = some word := (HERawSnapshotRestore.prepare_word ..).trans prepared
  have same := completed_query_replays (extends_snapshot_history profile ordinary history suffix comparison moreComparison)
    depth extra (restoration_query_checked caller rows) result
  have preserved := (RawBindingSnapshots.read_packet_iff ..).mpr (reads_packet_append decoded suffix)
  simp only [HERawSnapshotRestore.restoreAt,restore_one_query,preserved,same,result,Option.map_some]

namespace Controls

protected def structural := RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay.Controls (structural)
protected def grounds : GroundDecision := fun l r => some ((Value.grounded l).erase == (Value.grounded r).erase)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay.Controls (grounds)
protected def shared : Frame := [⟨["x","y"],"x",none⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay.Controls (shared)
protected def apart : Frame := [⟨["y"],"y",none⟩,⟨["x"],"x",none⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay.Controls (apart)
protected def history : Store := [shared,apart]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay.Controls (history)
protected def lhs : Value := .grounded (RawBindingSnapshots.handle 0)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay.Controls (lhs)
protected def rhs : Value := .grounded (RawBindingSnapshots.handle 1)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay.Controls (rhs)

theorem a_finished_payload_match_survives_more_history_and_fuel :
    HERawUnify.capture (structural.atSnapshots grounds (history ++ [[]]) 30) [] lhs rhs 14 = some [[]] :=
  completed_unify_survives_append structural grounds history [[]] 24 6 10 4 [] lhs rhs (by cbv)

protected def held : Value := .expression .held [.symbol "retained",.var "y"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay.Controls (held)
protected def saved := RawBindingSnapshots.capture history [(held,shared),(held,shared)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay.Controls (saved)

theorem retained_duplicates_restore_when_the_history_grows :
    HERawSnapshotRestore.restoreAt structural grounds 14 30 (saved.2 ++ [apart]) [] saved.1 =
      some (.ready [(held,shared),(held,shared)]) :=
  completed_restore_survives_append structural grounds saved.2 [apart] 24 6 10 4 [] saved.1 (by cbv)

#print axioms a_finished_payload_match_survives_more_history_and_fuel
#print axioms retained_duplicates_restore_when_the_history_grows

end Controls

#print axioms completed_unify_survives_append
#print axioms completed_restore_survives_append
#print axioms unify_one_query
#print axioms restore_one_query

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveReplay
