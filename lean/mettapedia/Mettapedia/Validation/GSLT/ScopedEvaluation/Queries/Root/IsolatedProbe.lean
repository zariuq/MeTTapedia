module

public import Mettapedia.Tools.Formats.GSLT.RootProbeTrace
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.Journal
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Root.WorkBound
import all Mettapedia.Tools.Formats.GSLT.RootProbeTrace

/-! # Closed root probes inside an evaluator activation

Each probe is an isolated table on the caller's clock. A checked drain
justifies testing whether the root judgment has any replies. A work cut
leaves the negative judgment pending. Scoped probes decode
opened binder levels as distinct rigid names in the local term view.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.IsolatedProbe

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Data.List (mem_option_mapM)
open Control.AuthoredEvaluation (AnswerDemand)
open EvaluationLocalWords (Program root_occurrences)
open PrivateCalls.Queries.Root (Journal JournalEntry WireAnswer)
open PrivateCalls.Schedule (Event Finished Key checkJournal)
open PrivateCalls.Queries.Ordered.GuestDepth (betaNames rootReplyKey)

protected def Readback.journal (wire : Readback) (finished : Finished) (events : List Event) :
    Except String (Journal × List (Nat × Option Nat)) := do
  let subjectAt (slot : Nat) : Except String (Nat × Pattern) := do
    let some request := finished.table.entries[slot]? | throw "probe event refers to an unknown call"
    wire.subject finished.root.key.mode request.key
  let (_,subject) ← subjectAt 0
  let mut entries := #[]
  let mut identities := #[]
  for event in events do
    match event with
    | .request slot _ =>
      let (id,term) ← subjectAt slot
      entries := entries.push (.demand term)
      identities := identities.push (id,none)
    | .yield slot answer =>
      let (id,term) ← subjectAt slot
      entries := entries.push (.publish term (← wire.reply answer))
      identities := identities.push (id,some answer)
    | _ => pure ()
  let replies ← finished.root.answers.mapM wire.reply
  return (⟨subject,entries.toList,replies,finished.closed⟩,identities.toList)
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.IsolatedProbe.Readback (journal)

/-- The source allowance of an isolated probe. A scoped beta query uses
one activation. An ordinary query can traverse captured subterms. -/
def workCap (p : Program) (subject : Pattern) : Nat :=
  if (betaNames p).isSome then 1 else PrivateCalls.Queries.Root.WorkBound.cap p.presentation subject

structure Probe (p : Program) where
  input : Pattern
  replies : List WireAnswer
  closed : Bool
  work : Nat
  spentBefore : Nat
  caller : Nat × Nat
  beginEvent : Nat
  workBounded : work ≤ workCap p input
  sound : ∀ reply ∈ replies, ∃ step ∈ p.interface.roots input, rootReplyKey p step = some reply
  exhaustive : closed = true → ∀ step ∈ p.interface.roots input, ∃ reply ∈ replies,
    rootReplyKey p step = some reply

def Probe.acceptsMiss {p : Program} (probe : Probe p) : Bool :=
  probe.closed && probe.replies.isEmpty

/-- An empty reply set justifies the negative root instruction exactly
after a checked completion. This uses completeness for every occurrence,
including those that could be lost by a projection. -/
theorem Probe.miss_iff {p : Program} (probe : Probe p) (complete : probe.closed = true) :
    probe.replies = [] ↔ p.interface.roots probe.input = [] := by
  constructor
  · intro empty
    cases found : p.interface.roots probe.input with
    | nil => rfl
    | cons occurrence later =>
      obtain ⟨reply,present,_⟩ := probe.exhaustive complete occurrence (found ▸ List.mem_cons_self)
      simp [empty] at present
  · intro empty
    cases found : probe.replies with
    | nil => rfl
    | cons reply later =>
      obtain ⟨step,present,_⟩ := probe.sound reply (found ▸ List.mem_cons_self)
      simp [empty] at present

theorem Probe.acceptsMiss_iff {p : Program} (probe : Probe p) :
    probe.acceptsMiss = true ↔ probe.closed = true ∧ p.interface.roots probe.input = [] := by
  simp only [Probe.acceptsMiss,Bool.and_eq_true,List.isEmpty_iff]
  exact ⟨fun ⟨closed,empty⟩ => ⟨closed,(probe.miss_iff closed).mp empty⟩,
    fun ⟨closed,empty⟩ => ⟨closed,(probe.miss_iff closed).mpr empty⟩⟩

protected def checkOrdinary (p : Program) (kind : betaNames p = none)
    (source : ClosedPremises.Program p.presentation) {limit work : Nat}
    (schedule : PrivateCalls.Schedule.Journal limit work) (journal : Journal)
    (ids : List (Nat × Option Nat)) (caller : Nat × Nat) (beginEvent : Nat) : Except String (Probe p) := do
  let checked ← PrivateCalls.Queries.Root.ActivationReadback.verifyTable p.presentation journal.subject journal schedule ids
  let budget ← PrivateCalls.Queries.Root.WorkBound.certify source checked
  return ⟨journal.subject,checked.journal.replies,checked.journal.closed,checked.work,schedule.prior,caller,beginEvent,
    by simpa [workCap,kind] using budget.down,
    (by
      intro reply present
      obtain ⟨proof,value,valid,key⟩ := checked.reply_sound source present .empty
      exact ⟨(proof,value),(root_occurrences p .empty ..).mpr
        (source.transport .literal checked.canonical valid).2,by simpa [rootReplyKey,kind] using key⟩),
    (by
      rintro closed ⟨proof,value⟩ present
      have valid := (root_occurrences p .empty ..).mp present
      have seen := (checked.closed_step_iff source closed proof value .empty).mpr
        (source.transport .schematic checked.canonical valid).2
      obtain ⟨reply,key⟩ := List.exists_mapM_eq_some_iff.mp ⟨_,checked.observed⟩ _ seen
      exact ⟨reply,(mem_option_mapM checked.observed reply).mpr ⟨_,seen,key⟩,by simpa [rootReplyKey,kind] using key⟩)⟩
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.IsolatedProbe (checkOrdinary)

protected def checkScoped (p : Program) {limit work : Nat}
    (schedule : PrivateCalls.Schedule.Journal limit work) (run : Finished)
    (journal : Journal) (caller : Nat × Nat) : Except String (Probe p) := do
  unless run.table.entries.size == 1 && run.root.reads.isEmpty do
    throw "scoped root probe did work other than its single root activation"
  let .isTrue charged := (inferInstance : Decidable (work = if journal.closed then 1 else 0))
    | throw "scoped root probe did work other than its single root activation"
  let .isTrue scopedKind := (inferInstance : Decidable ((betaNames p).isSome = true))
    | throw "no scoped beta definition for the probe"
  match projected : (p.interface.roots journal.subject).mapM (rootReplyKey p) with
  | none => throw "could not project the scoped root occurrences"
  | some expected =>
    if sound : ∀ reply ∈ journal.replies, reply ∈ expected then
      if complete : journal.closed = true → expected = journal.replies then
        return ⟨journal.subject,journal.replies,journal.closed,work,schedule.prior,caller,run.table.beginEvent,
          by simpa [workCap,scopedKind,charged] using (show (if journal.closed then 1 else 0) ≤ 1 by split <;> decide),
          (fun reply present => (mem_option_mapM projected reply).mp (sound reply present)),
          (by
            intro closed step present
            obtain ⟨keys,key⟩ := List.exists_mapM_eq_some_iff.mp ⟨_,projected⟩ step present
            exact ⟨keys,(complete closed) ▸ (mem_option_mapM projected keys).mpr ⟨step,present,key⟩,key⟩)⟩
      else throw "closed scoped probe is missing an occurrence or changed its reply"
    else throw "scoped probe returned an occurrence absent from the source"
open Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.IsolatedProbe (checkScoped)

structure Checked (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) where
  evaluation : PrivateCalls.Queries.Ordered.Journal.Checked p mode start demand limit
  probes : List (Probe p)

def verifyProbes {p : Program} {mode : String} {start : Pattern} {demand : AnswerDemand} {limit : Nat}
    (evaluation : PrivateCalls.Queries.Ordered.Journal.Checked p mode start demand limit) (readback : Readback) :
    Except String (List (Probe p)) := do
  let definitions : Option {_program : ClosedPremises.Program p.presentation // betaNames p = none} ←
    match kind : betaNames p with
    | none => do pure (some ⟨← ClosedPremises.compile p.presentation,kind⟩)
    | some _ => pure none
  let tape := evaluation.schedule.events.toArray
  (evaluation.state.finished.reverse.filter (!·.outermost)).mapM fun run => do
    let some caller := run.table.caller | throw "root probe has no enclosing activation"
    let slice := (tape.extract run.table.beginEvent (run.endEvent + 1)).toList
    let work := run.work - run.table.prior
    let schedule ← checkJournal limit work slice run.table.prior run.table.inheritedCut
    let [isolated] := schedule.state.finished | throw "a root probe must contain one isolated table"
    unless isolated.root.key == run.root.key && isolated.root.answers == run.root.answers &&
        isolated.closed == run.closed && isolated.work == run.work do
      throw "isolated root replay differs from its enclosing trace"
    let (journal,ids) ← readback.journal run slice
    match definitions with
    | some ⟨source,kind⟩ => checkOrdinary p kind source schedule journal ids caller run.table.beginEvent
    | none => checkScoped p schedule run journal caller

def verify (p : Program) (mode : String) (start : Pattern) (demand : AnswerDemand) (limit : Nat) (wire : Json) :
    Except String (Checked p mode start demand limit) := do
  let [combined,events] := (← wire.getArr?).toList | throw "expected an evaluator schedule with root probes"
  let [report,terms] := (← combined.getArr?).toList | throw "expected an answer checkpoint and root readback"
  let evaluation ← PrivateCalls.Queries.Ordered.Journal.verify p mode start demand limit (.arr #[report,events])
  let readback ← readTerms p terms
  return ⟨evaluation,← verifyProbes evaluation readback⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root.IsolatedProbe
