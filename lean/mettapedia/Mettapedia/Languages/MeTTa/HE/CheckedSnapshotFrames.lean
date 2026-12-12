module

public import Mettapedia.Languages.MeTTa.HE.CheckedNativeOutcome
public import Mettapedia.Languages.MeTTa.HE.CheckedRawRecord
public import Mettapedia.Algorithms.ExhaustiveSearch

/-!
# Checked capture and restore of annotated HE frames

A reader enumerates only primitive service calls, not continuation
results. Restoration conjoins the caller's annotated packets with the
captured environment. A proved conflict rejects that occurrence;
insufficient allowance declines. The reached program world is never
taken from the captured frame.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedSnapshotFrames

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Spec.Eval Spec.Eval.Completed
open Spec.Type.Presentation.BindingTheory (ReadoutCertificate)
open Spec.Bindings.ScopeObservation (LogicalMergeRel bindingSatisfied_append_iff)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open CheckedNativeOutcome (conjoined)

inductive Merge (p : Policy) (captured caller : Frame) where
  | restored (frame : Frame) (valid : Frame.SnapshotMergeRel p captured caller frame)
  | rejected (conflict : ¬∃ out, LogicalMergeRel captured.bindings caller.bindings out)

def restored (p : Policy) (captured caller : Frame) (output : Entry.Value.Environment)
    (read : Entry.Value.UnifyRel p.rebuilding captured.environment caller.leftPacket caller.rightPacket output) :
    {after : Frame // Frame.SnapshotMergeRel p captured caller after} :=
  let binds := conjoined captured.bindings caller.bindings
  let certified : ReadoutCertificate binds (Entry.Value.eraseEnvironment output) := by
    apply ReadoutCertificate.of_normal_theory (read.output_normal captured.certified.normal)
    intro valuation
    rw [read.solutions captured.certified.normal valuation, captured.certified.theory valuation, caller.packet_theory valuation]
    exact (bindingSatisfied_append_iff valuation captured.bindings caller.bindings).symm
  ⟨⟨binds, output, certified⟩, .merged ⟨BindingSourceAgreement.refl _, certified.satisfiable⟩ read⟩

def merge (p : Policy) (captured caller : Frame) (allowance : Nat) : Option (Merge p captured caller) :=
  match CheckedAnnotatedDecision.check p.rebuilding allowance captured.environment caller.leftPacket caller.rightPacket with
  | .deferred => none
  | .solved output read =>
    let reached := restored p captured caller output read
    some (.restored reached.val reached.property)
  | .conflict absent =>
    some (.rejected (fun ⟨_, compatible⟩ => by
      obtain ⟨_, _, source⟩ := Frame.SnapshotMergeRel.of_logical_merge (policy := p) captured caller compatible
      cases source with
      | merged _ actual => exact absent _ actual))

theorem merge_rejected_eventually (p : Policy) (captured caller : Frame)
    (conflict : ¬∃ out, LogicalMergeRel captured.bindings caller.bindings out) :
    ∃ lower, ∀ allowance, lower ≤ allowance → merge p captured caller allowance = some (.rejected conflict) := by
  obtain ⟨lower, ready⟩ := CheckedAnnotatedDecision.check_eventually p.rebuilding captured.environment
    caller.leftPacket caller.rightPacket captured.certified.normal
  refine ⟨lower, fun allowance enough => ?_⟩
  cases computed : CheckedAnnotatedDecision.check p.rebuilding allowance captured.environment caller.leftPacket caller.rightPacket with
  | deferred => exact (ready allowance enough computed).elim
  | conflict _ => simp only [merge, computed]
  | solved output read =>
    let reached := restored p captured caller output read
    have formed := reached.property
    cases formed with
    | merged actual _ => exact (conflict ⟨_, actual⟩).elim

theorem restored_agrees {p : Policy} {captured caller first second : Frame}
    (left : Frame.SnapshotMergeRel p captured caller first)
    (right : Frame.SnapshotMergeRel p captured caller second) :
    first.environment = second.environment ∧ BindingSourceAgreement first.bindings second.bindings := by
  cases left with
  | merged leftBindings leftRead =>
    cases right with
    | merged rightBindings rightRead =>
      exact ⟨CheckedAnnotatedUnification.environment_unique leftRead rightRead,
        leftBindings.1.trans rightBindings.1.symm⟩

/-- Select a raw presentation of a successful restore. The read frame
and caller supply the actual annotated packets, not the proposal. -/
def select (p : Policy) (captured caller : Frame) (record : Bindings) (allowance : Nat) :
    Option {after : Frame // after.bindings = record ∧ Frame.SnapshotMergeRel p captured caller after} :=
  (CheckedRawRecord.conjoin p.rebuilding captured caller.bindings caller.leftPacket caller.rightPacket
    caller.packet_theory record allowance).map fun accepted =>
    ⟨accepted.reached, accepted.exactRecord, .merged accepted.merged.comm accepted.annotated⟩

theorem select_eventually (p : Policy) (captured caller after : Frame)
    (valid : Frame.SnapshotMergeRel p captured caller after) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ accepted,
      select p captured caller after.bindings allowance = some accepted ∧ accepted.val = after := by
  cases valid with
  | merged compatible annotated =>
    obtain ⟨lower, ready⟩ := CheckedRawRecord.conjoin_eventually p.rebuilding captured caller.bindings
      caller.leftPacket caller.rightPacket caller.packet_theory after compatible.comm annotated
    refine ⟨lower, fun allowance enough => ?_⟩
    obtain ⟨selected, computed, reached⟩ := ready allowance enough
    simp only [select, computed, Option.map_some]
    exact ⟨_, rfl, reached⟩

structure Reader {Context World : Type} (service : SnapshotServices Context World) where
  capture : ∀ label world frame, Option
    (Cover (fun entry : GroundedValue × World => service.capture label world frame entry.1 entry.2))
  restore : ∀ label world payload, Option (Cover (service.restore label world payload))

/-- A host must answer requests that its own snapshot relation supports.
This concerns primitive reads only, not a continuation or a proof of a run. -/
structure Reader.Available {Context World : Type} {service : SnapshotServices Context World}
    (reader : Reader service) : Prop where
  capture : ∀ {label world frame payload next}, service.capture label world frame payload next →
    ∃ cover, reader.capture label world frame = some cover
  restore : ∀ {label world payload frame}, service.restore label world payload frame →
    ∃ cover, reader.restore label world payload = some cover

def stored? (saved : List Frame) : GroundedValue → Option Frame
  | .int index => if 0 ≤ index then saved[index.toNat]? else none
  | _ => none

theorem stored_iff {Context Base : Type} (label : Context) (world : Base × List Frame)
    (payload : GroundedValue) (frame : Frame) :
    stored? world.2 payload = some frame ↔
      (SnapshotServices.appendModel Context Base).restore label world payload frame := by
  constructor
  · intro read
    cases payload with
    | int index =>
      simp only [stored?] at read
      split at read
      · exact ⟨index.toNat, congrArg GroundedValue.int (Int.toNat_of_nonneg ‹0 ≤ index›).symm, read⟩
      · cases read
    | _ => cases read
  · rintro ⟨idx, rfl, saved⟩
    simpa [stored?] using saved

def appendModel (Context Base : Type) : Reader (SnapshotServices.appendModel Context Base) where
  capture _ world frame := some (Cover.singleton (.int world.2.length, (world.1, world.2 ++ [frame]))
    ⟨rfl, rfl⟩ (fun entry saved => Prod.ext saved.1 saved.2))
  restore label world payload := some ⟨(stored? world.2 payload).toList, fun frame => by
    rw [← stored_iff label world payload frame]
    cases stored? world.2 payload <;> simp [Option.toList, eq_comm]⟩

theorem appendModel_available (Context Base : Type) : Reader.Available (appendModel Context Base) where
  capture _ := ⟨_, rfl⟩
  restore _ := ⟨_, rfl⟩

end Mettapedia.Languages.MeTTa.HE.CheckedSnapshotFrames
