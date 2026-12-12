module

public import Mettapedia.Machines.VersionedValidation.ReadReceipts
import all Batteries.Data.Except

/-!
# Reviewing a prepared admission

A proposal retains its owner lifetime, reads and ordered effects. The
receiving checker supplies evidence for the proposal. Publication rechecks
its authority against the live sources and applies the same effects there.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation.Publication

open ReadReceipts.Keyed (Address Query Read Trail View Write prepared)

structure Owner where
  handle : Nat
  generation : Nat
  deriving DecidableEq

structure Snapshot (Source Key Value Stamp : Type) where
  owner : Owner
  versions : Source → Option Stamp
  view : View Source Key Value

structure Proposal (Source Key Value Stamp : Type) where
  entry : Snapshot Source Key Value Stamp
  used : List Source
  reads : Trail Source Key Value
  writes : List (Option (Write Source Key Value))

inductive Failure (ReviewError : Type) where
  | foreignOwner
  | expiredOwner
  | review (reason : ReviewError)
  | authority (reason : ReadAuthority.Failure)
  deriving DecidableEq

variable {Source Key Value Stamp ReviewError Certificate : Type}

def Proposal.versions (proposal : Proposal Source Key Value Stamp)
    (live : Snapshot Source Key Value Stamp) : List (ReadReceipts.Admission.Read Source Stamp) :=
  proposal.used.map fun source => ⟨source, proposal.entry.versions source, live.versions source⟩

def publish [DecidableEq Source] [DecidableEq Key] [DecidableEq Stamp]
    (proposal : Proposal Source Key Value Stamp) (live : Snapshot Source Key Value Stamp)
    (review : Except ReviewError Certificate) : Except (Failure ReviewError) (Certificate × View Source Key Value) :=
  if proposal.entry.owner.handle ≠ live.owner.handle then .error .foreignOwner else
  if proposal.entry.owner.generation ≠ live.owner.generation then .error .expiredOwner else
  match review with
  | .error reason => .error (.review reason)
  | .ok trusted =>
    match ReadReceipts.Admission.verify (proposal.versions live) with
    | .error reason => .error (.authority reason)
    | .ok () => .ok (trusted, prepared live.view proposal.writes proposal.writes.length)

theorem publish_ok_iff [DecidableEq Source] [DecidableEq Key] [DecidableEq Stamp]
    {proposal : Proposal Source Key Value Stamp} {live : Snapshot Source Key Value Stamp}
    {review : Except ReviewError Certificate} {certificate : Certificate} {after : View Source Key Value} :
    publish proposal live review = .ok (certificate, after) ↔
      proposal.entry.owner = live.owner ∧ review = .ok certificate ∧
      ReadReceipts.Admission.verify (proposal.versions live) = .ok () ∧
      after = prepared live.view proposal.writes proposal.writes.length := by
  have owner : proposal.entry.owner = live.owner ↔
      proposal.entry.owner.handle = live.owner.handle ∧ proposal.entry.owner.generation = live.owner.generation := by
    cases proposal.entry.owner
    cases live.owner
    simp
  rw [owner]
  by_cases handle : proposal.entry.owner.handle = live.owner.handle
  · by_cases generation : proposal.entry.owner.generation = live.owner.generation
    · cases review <;> cases license : ReadReceipts.Admission.verify (proposal.versions live) <;>
        simp [publish, handle, generation, license, eq_comm]
    · simp [publish, handle, generation]
  · simp [publish, handle]

/-- A separately reviewed proposal that publishes still replays the source
query at each actual write prefix of the live cut. The resulting evidence
and ordered requests are the ones carried by the proposal. -/
theorem publish_replays [DecidableEq Source] [DecidableEq Key] [DecidableEq Stamp] [DecidableEq Value]
    {Reply : Type} {proposal : Proposal Source Key Value Stamp} {live : Snapshot Source Key Value Stamp}
    {review : Except ReviewError Certificate} {certificate : Certificate} {after : View Source Key Value}
    {query : Query Source Key Value Reply} {answer : Reply}
    (published : publish proposal live review = .ok (certificate, after))
    (checked : proposal.reads.checkPrepared proposal.entry.view proposal.writes = true)
    (covers : ∀ read ∈ proposal.reads.reads, read.source ∈ proposal.used)
    (same : ∀ source stamp, proposal.entry.owner = live.owner →
      proposal.entry.versions source = some stamp → live.versions source = some stamp →
      proposal.entry.view source = live.view source)
    (fed : proposal.reads.feed query = some (.done answer)) :
    review = .ok certificate ∧ after = prepared live.view proposal.writes proposal.writes.length ∧
    query.observe (View.atAddress (prepared live.view proposal.writes)) =
      (answer, proposal.reads.reads.map Read.address) := by
  obtain ⟨owner, certified, versions, effects⟩ := publish_ok_iff.mp published
  have valid := ReadReceipts.Keyed.check_at_licensed_cut
    (fun source stamp entryStamp liveStamp => same source stamp owner entryStamp liveStamp)
    covers versions proposal.writes checked
  simp only [Trail.checkPrepared, Bool.and_eq_true] at valid
  exact ⟨certified, effects, proposal.reads.finished_on_view valid.2 fed⟩

section Controls

private def entry : Snapshot Bool Bool Nat Nat :=
  ⟨⟨1, 7⟩, fun s => some (if s then 10 else 12), fun _ _ => none⟩

private def proposal : Proposal Bool Bool Nat Nat :=
  ⟨entry, [false], .observed ⟨false, true, none, 0, .absent⟩, [some ⟨false, true, some 3⟩]⟩

private def live : Snapshot Bool Bool Nat Nat :=
  {entry with versions := fun s => some (if s then 11 else 12), view := fun s _ => if s then some 9 else none}

private def result (active : Snapshot Bool Bool Nat Nat) (review : Except Unit Bool) :
    Except (Failure Unit) (Bool × Option Nat × Option Nat) :=
  (publish proposal active review).map fun (proof, after) => (proof, after false true, after true true)

example : result live (.ok true) = .ok (true, some 3, some 9) := by decide
example : result live (.error ()) = .error (.review ()) := by decide
example : result {entry with owner := ⟨1, 8⟩} (.ok true) = .error .expiredOwner := by decide
example : result {live with versions := fun s => some (if s then 11 else 13)} (.ok true) =
    .error (.authority .stale) := by decide

end Controls

#print axioms publish_ok_iff
#print axioms publish_replays

end Mettapedia.Machines.VersionedValidation.Publication
