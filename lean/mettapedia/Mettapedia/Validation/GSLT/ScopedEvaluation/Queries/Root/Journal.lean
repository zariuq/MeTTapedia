module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootWork
public import Mettapedia.GSLT.Compilation.EvaluationLocalWords
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality
public import Mettapedia.Tools.Formats.GSLT.RootJournal
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay
public import Mettapedia.Data.List.OptionMapMReflection

/-! # Checking native root journals against the authored premises

The engine supplies the final term and an ordered tree of rule ordinals.
The checker reconstructs each full source witness from the answers already
published at its premise requests. Completing a journal also checks for
omitted requests and omitted replies.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Hosting.Premises
open Hosting.Premises.CallTableReplay (Snapshot Entry)
open PrivateCalls.Source.RootCalls (Answer program)

local instance : DecidableEq Witness := witnessEq

abbrev Table := Snapshot Pattern Answer

def readEntry (language : LanguageDef.Source) (before : Table) : JournalEntry → Except String (Entry Pattern Answer)
  | .demand q => pure (.demand q)
  | .publish q reply => do
    let some found := ((CallTableReplay.scan (plan language) before.read q).replies.find?
      fun answer => observeAnswer answer == some reply)
      | throw "publication has no source producer among the earlier replies"
    return .publish q found

def readFrom (language : LanguageDef.Source) (before : Table) :
    List JournalEntry → Except String (List (Entry Pattern Answer) × Table)
  | [] => pure ([],before)
  | event :: later => do
    let entry ← readEntry language before event
    let some next := CallTableReplay.accept (plan language) before entry
      | throw "duplicate demand, duplicate publication or reply for an unrequested call"
    let (steps,after) ← readFrom language next later
    return (entry :: steps,after)

private theorem readFrom_replays {language : LanguageDef.Source} {before after : Table} {events} {steps}
    (found : readFrom language before events = .ok (steps,after)) :
    CallTableReplay.replayFrom (plan language) before steps = some after := by
  induction events generalizing before steps with
  | nil => cases found; rfl
  | cons event later ih =>
    cases entryRead : readEntry language before event with
    | error err => simp [readFrom, entryRead, bind, Except.bind] at found
    | ok entry =>
      cases admitted : CallTableReplay.accept (plan language) before entry with
      | none => simp [readFrom, entryRead, admitted, bind, Except.bind] at found
      | some next =>
        cases laterRead : readFrom language next later with
        | error err => simp [readFrom, entryRead, admitted, laterRead, bind, Except.bind] at found
        | ok pair =>
          obtain ⟨tail, final⟩ := pair
          simp only [readFrom, entryRead, admitted, laterRead, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl⟩ := found
          simp [CallTableReplay.replayFrom, admitted, ih laterRead]

/-- Read a journal against the independent authored root clauses. A budget
cut still requires every published reply to have a checked producer. -/
def verify (language : LanguageDef.Source) (asked : Pattern) (journal : Journal) : Except String Table := do
  unless asked.hasCanonicalBinderMetadata do throw "the constructor menu compares canonical inputs"
  unless asked = journal.subject do throw "journal answers a different subject"
  let (_,table) ← readFrom language .empty journal.entries
  unless (table.read asked).mapM observeAnswer = some journal.replies do
    throw "published root replies differ from the journal"
  if journal.closed then
    unless asked ∈ table.requests do throw "closed journal omits its root request"
    unless CallTableReplay.checkClosed (plan language) table do
      throw "closed journal omits a reachable request or reply"
  return table

private theorem canonical {language : LanguageDef.Source} {asked : Pattern} {journal : Journal} {table : Table}
    (checked : verify language asked journal = .ok table) : asked.hasCanonicalBinderMetadata := by
  by_contra absent
  simp [verify,absent,bind,Except.bind] at checked

private theorem verified {language : LanguageDef.Source} {asked : Pattern} {journal : Journal} {table : Table}
    (checked : verify language asked journal = .ok table) :
    ∃ steps, CallTableReplay.replay (plan language) steps = some table ∧
      (table.read asked).mapM observeAnswer = some journal.replies ∧
      (journal.closed = true → asked ∈ table.requests ∧ CallTableReplay.checkClosed (plan language) table = true) := by
  have clean := canonical checked
  by_cases subject : asked = journal.subject
  · subst asked
    cases replayed : readFrom language .empty journal.entries with
    | error reason => simp [verify, clean, replayed, bind, Except.bind] at checked
    | ok run =>
      obtain ⟨steps, snapshot⟩ := run
      by_cases replies : (snapshot.read journal.subject).mapM observeAnswer = some journal.replies
      · cases completion : journal.closed with
        | false =>
          simp [verify, clean, replayed, replies, completion, bind, Except.bind, pure, Except.pure] at checked
          subst table
          exact ⟨steps, readFrom_replays replayed, replies, by simp⟩
        | true =>
          by_cases root : journal.subject ∈ snapshot.requests <;>
            by_cases complete : CallTableReplay.checkClosed (plan language) snapshot = true <;>
            simp [verify, clean, replayed, replies, completion, root, complete, bind, Except.bind, pure, Except.pure] at checked
          subst table
          exact ⟨steps, readFrom_replays replayed, replies, fun _ => ⟨root, complete⟩⟩
      · simp [verify, clean, replayed, replies, bind, Except.bind] at checked
  · simp [verify, clean, subject, bind, Except.bind] at checked

theorem replies_readback {language : LanguageDef.Source} {asked : Pattern} {journal : Journal} {table : Table}
    (checked : verify language asked journal = .ok table) :
    (table.read asked).mapM observeAnswer = some journal.replies := by
  obtain ⟨_,_,replies,_⟩ := verified checked
  exact replies

theorem publish_sound {language : LanguageDef.Source} (source : ClosedPremises.Program language)
    {asked : Pattern} {journal : Journal} {table : Table} (checked : verify language asked journal = .ok table)
    {proof value} (published : (proof,value) ∈ table.read asked) (env : Engine.RelationEnv) :
    StepValid env language asked proof value := by
  obtain ⟨steps,replayed,_,_⟩ := verified checked
  obtain ⟨trace,ran⟩ := CallTableReplay.replay_supported (plan language) replayed asked (proof,value) published
  exact (PrivateCalls.Source.RootCalls.source_occurrence_iff_walk source asked value proof env (canonical checked)).mp
    ⟨trace, (Hosting.Premises.CallReturn.walk_iff _).mpr ran⟩

theorem closed_exact {language : LanguageDef.Source} (source : ClosedPremises.Program language)
    {asked : Pattern} {journal : Journal} {table : Table} (checked : verify language asked journal = .ok table)
    (complete : journal.closed = true) (proof : Witness) (value : Pattern) (env : Engine.RelationEnv) :
    (proof,value) ∈ table.read asked ↔ StepValid env language asked proof value := by
  obtain ⟨steps, replayed, _, closure⟩ := verified checked
  obtain ⟨root, ready⟩ := closure complete
  exact (CallTableReplay.exact_at (plan language) replayed ready root (proof,value)).trans
    (PrivateCalls.Source.RootCalls.source_occurrence_iff_walk source asked value proof env (canonical checked))

/-- A replayed publication at a work cut has the same source authority as
a publication in a completed query. -/
theorem wire_sound {language : LanguageDef.Source} (source : ClosedPremises.Program language)
    {asked : Pattern} {journal : Journal} {table : Table} (checked : verify language asked journal = .ok table)
    {reply : WireAnswer} (published : reply ∈ journal.replies) (env : Engine.RelationEnv) :
    ∃ proof value, StepValid env language asked proof value ∧ observeAnswer (proof,value) = some reply := by
  obtain ⟨⟨proof,value⟩, seen, same⟩ :=
    (Mettapedia.Data.List.mem_option_mapM (replies_readback checked) reply).mp published
  exact ⟨proof, value, publish_sound source checked seen env, same⟩

theorem wire_closed_exact {language : LanguageDef.Source} (source : ClosedPremises.Program language)
    {asked : Pattern} {journal : Journal} {table : Table} (checked : verify language asked journal = .ok table)
    (complete : journal.closed = true) (reply : WireAnswer) (env : Engine.RelationEnv) :
    reply ∈ journal.replies ↔
      ∃ proof value, StepValid env language asked proof value ∧ observeAnswer (proof,value) = some reply := by
  refine ⟨fun published => wire_sound source checked published env, ?_⟩
  rintro ⟨proof, value, valid, same⟩
  exact (Mettapedia.Data.List.mem_option_mapM (replies_readback checked) reply).mpr
    ⟨(proof,value), (closed_exact source checked complete proof value env).mpr valid, same⟩

theorem closed_empty_iff {language : LanguageDef.Source} (source : ClosedPremises.Program language)
    {asked : Pattern} {journal : Journal} {table : Table} (checked : verify language asked journal = .ok table)
    (complete : journal.closed = true) (env : Engine.RelationEnv) :
    journal.replies = [] ↔ ¬ ∃ proof value, StepValid env language asked proof value := by
  have projection := List.mapM_eq_some_iff_forall₂.mp (replies_readback checked)
  have length := projection.length_eq
  constructor
  · intro empty outcome
    obtain ⟨proof,value,valid⟩ := outcome
    have seen := (closed_exact source checked complete proof value env).mpr valid
    have none_ : table.read asked = [] := by
      apply List.length_eq_zero_iff.mp
      simpa [empty] using length
    simp [none_] at seen
  · intro none_
    apply List.length_eq_zero_iff.mp
    rw [← length]
    cases read : table.read asked with
    | nil => rfl
    | cons a rest =>
      obtain ⟨proof,value⟩ := a
      have seen : (proof,value) ∈ table.read asked := read ▸ List.mem_cons_self
      exact False.elim (none_ ⟨proof,value, (closed_exact source checked complete proof value env).mp seen⟩)

/-- The checked negative is exactly the empty-root case used by the
constructor-local strategy's root instruction. -/
theorem root_miss_exact (p : EvaluationLocalWords.Program) (source : ClosedPremises.Program p.presentation)
    {asked : Pattern} {journal : Journal} {table : Table} (checked : verify p.presentation asked journal = .ok table)
    (complete : journal.closed = true) : journal.replies = [] ↔ p.interface.roots asked = [] :=
  (closed_empty_iff source checked complete Engine.RelationEnv.empty).trans (root_empty_iff p asked source (canonical checked))

open Lean (Json)

def verifyWire (language : LanguageDef.Source) (asked : Pattern) (packet : Json) : Except String (Journal × Table) := do
  let journal ← readWire language packet
  let checked ← verify language asked journal
  return (journal,checked)

theorem checked_packet {language : LanguageDef.Source} (source : ClosedPremises.Program language)
    {asked : Pattern} {wire : Json} {journal : Journal} {table : Table}
    (checked : verifyWire language asked wire = .ok (journal,table)) (env : Engine.RelationEnv) :
    (∀ reply ∈ journal.replies,
      ∃ proof value, StepValid env language asked proof value ∧ observeAnswer (proof,value) = some reply) ∧
    (journal.closed = true → ∀ reply, reply ∈ journal.replies ↔
      ∃ proof value, StepValid env language asked proof value ∧ observeAnswer (proof,value) = some reply) := by
  cases decoded : readWire language wire with
  | error reason => simp [verifyWire, decoded, bind, Except.bind] at checked
  | ok raw =>
    cases verified : verify language asked raw with
    | error reason => simp [verifyWire, decoded, verified, bind, Except.bind] at checked
    | ok accepted =>
      simp [verifyWire, decoded, verified, bind, Except.bind, pure, Except.pure] at checked
      obtain ⟨rfl,rfl⟩ := checked
      exact ⟨fun _ member => wire_sound source verified member env,
        fun closed reply => wire_closed_exact source verified closed reply env⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root
