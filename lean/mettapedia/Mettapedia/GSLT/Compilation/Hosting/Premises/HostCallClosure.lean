module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay
public import Mettapedia.Machines.VersionedValidation.ReadAuthority

/-!
# Checking closure of a table with external reads

A host query supplies zero-premise answers to a private request. A closed
table must account for the entire answer set of every demanded host query
at the captured source revision. A completed empty read has its own entry.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.HostCallClosure

open CallReturn CallTableReplay
open Mettapedia.Machines.VersionedValidation

variable {Request Value Test RuleId Source Stamp : Type}

def withHost (P : Program Request Value Test RuleId) (read : Request → List Value) :
    Program Request Value Test (RuleId ⊕ Value) where
  entry q origin body := match origin with
    | .inl id => P.entry q id body
    | .inr reply => reply ∈ read q ∧ body = .yield reply
  holds := P.holds
  opensNames := P.opensNames

def plan {P : Program Request Value Test RuleId} (core : SharedCalls.Effective P)
    (read : Request → List Value) : SharedCalls.Effective (withHost P read) where
  entries q := (core.entries q).map (fun (id, body) => (.inl id, body)) ++
    (read q).map (fun reply => (.inr reply, .yield reply))
  entry_iff := by
    intro q origin body
    cases origin <;> simp [withHost, core.entry_iff, and_comm, eq_comm]
  test := core.test
  test_iff := core.test_iff
  opensNames := core.opensNames

structure Cut (Request Value Source Stamp : Type) where
  source : Request → Option Source
  stamped : Source → Option Stamp
  read : Source → Request → List Value

def Cut.replies (cut : Cut Request Value Source Stamp) (q : Request) : List Value :=
  (cut.source q).elim [] (cut.read · q)

abbrev Readings (Request Value : Type) := Request → Option (List Value)

def Cut.reported (cut : Cut Request Value Source Stamp) (seen : Readings Request Value)
    (q : Request) : List Value :=
  (cut.source q).elim [] (fun _ => (seen q).getD [])

inductive Refusal where
  | journal
  | missingRoot
  | source (reason : ReadAuthority.Failure)
  | unread
  | replies
  | openTable
  deriving DecidableEq

section Check

variable [DecidableEq Value] [DecidableEq Stamp]

def sameReplies (actual reported : List Value) : Bool :=
  reported.all (actual.contains ·) && actual.all (reported.contains ·)

def checkRead (cut : Cut Request Value Source Stamp) (live : Source → Option Stamp)
    (seen : Readings Request Value) (q : Request) : Except Refusal Unit :=
  match cut.source q with
  | none => .ok ()
  | some source =>
      match ReadAuthority.compare (cut.stamped source) (live source), seen q with
      | .error reason, _ => .error (.source reason)
      | .ok _, none => .error .unread
      | .ok _, some reported =>
          if sameReplies (cut.read source q) reported then .ok () else .error .replies

theorem checkRead_agrees {cut : Cut Request Value Source Stamp} {live : Source → Option Stamp}
    {seen : Readings Request Value} {q : Request} (checked : checkRead cut live seen q = .ok ())
    (value : Value) : value ∈ cut.replies q ↔ value ∈ cut.reported seen q := by
  cases source : cut.source q with
  | none => simp [Cut.replies, Cut.reported, source]
  | some owner =>
      cases stamp : ReadAuthority.compare (cut.stamped owner) (live owner) with
      | error reason => simp [checkRead, source, stamp] at checked
      | ok _ =>
          cases replies : seen q with
          | none => simp [checkRead, source, stamp, replies] at checked
          | some reported =>
              have agreed : sameReplies (cut.read owner q) reported = true := by
                by_cases yes : sameReplies (cut.read owner q) reported = true
                · exact yes
                · simp [checkRead, source, stamp, replies, yes] at checked
              simp only [sameReplies, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at agreed
              simpa [Cut.replies, Cut.reported, source, replies] using
                show value ∈ cut.read owner q ↔ value ∈ reported from ⟨agreed.2 value, agreed.1 value⟩

theorem checkRead_complete {cut : Cut Request Value Source Stamp} {live : Source → Option Stamp}
    {seen : Readings Request Value} {q : Request} {source : Source} {stamp : Stamp} {replies : List Value}
    (selected : cut.source q = some source) (saved : cut.stamped source = some stamp)
    (current : live source = some stamp) (finished : seen q = some replies)
    (exactReplies : ∀ v, v ∈ cut.read source q ↔ v ∈ replies) : checkRead cut live seen q = .ok () := by
  have equal : sameReplies (cut.read source q) replies = true := by
    simp only [sameReplies, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    exact ⟨fun v => (exactReplies v).mpr, fun v => (exactReplies v).mp⟩
  simp [checkRead, selected, saved, current, finished, ReadAuthority.compare, equal]

variable [DecidableEq Request]

private theorem closed_at_source {P : Program Request Value Test RuleId} (core : SharedCalls.Effective P)
    {reported actual : Request → List Value} {table : Snapshot Request Value}
    (closed : checkClosed (plan core reported) table = true)
    (same : ∀ q ∈ table.requests, ∀ reply, reply ∈ actual q ↔ reply ∈ reported q) :
    checkClosed (plan core actual) table = true := by
  simp only [checkClosed, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at closed ⊢
  intro q present
  have entry {id body} (selected : (withHost P actual).entry q id body) :
      (withHost P reported).entry q id body := by
    cases id <;> simpa only [withHost, same q present] using selected
  obtain ⟨requests, replies⟩ := closed q present
  constructor
  · intro sub reached
    obtain ⟨id, body, selected, runs⟩ := (scan_demand (plan core actual) table.read q sub).mp reached
    exact requests sub ((scan_demand (plan core reported) table.read q sub).mpr ⟨id, body, entry selected, runs⟩)
  · intro reply received
    obtain ⟨id, body, selected, runs⟩ := (scan_reply (plan core actual) table.read q reply).mp received
    exact replies reply ((scan_reply (plan core reported) table.read q reply).mpr ⟨id, body, entry selected, runs⟩)

omit [DecidableEq Request] in
private theorem forM_reads {f : Request → Except Refusal Unit} {requests : List Request} :
    requests.forM f = .ok () ↔ ∀ q ∈ requests, f q = .ok () := by
  induction requests with
  | nil => simp [List.forM, pure, Except.pure]
  | cons first later ih =>
      simp only [List.forall_mem_cons]
      cases verdict : f first with
      | error reason => simp [List.forM, verdict, bind, Except.bind]
      | ok done_ =>
          cases done_
          simp [List.forM, verdict, bind, Except.bind]
          exact ih

def certify {P : Program Request Value Test RuleId} (core : SharedCalls.Effective P)
    (cut : Cut Request Value Source Stamp) (live : Source → Option Stamp)
    (seen : Readings Request Value) (root : Request) (journal : List (Entry Request Value)) :
    Except Refusal (Snapshot Request Value) := do
  let some table := replay (plan core cut.replies) journal | throw .journal
  unless root ∈ table.requests do throw .missingRoot
  table.requests.forM (checkRead cut live seen)
  unless checkClosed (plan core (cut.reported seen)) table do throw .openTable
  return table

/-- Checking the reported slices reduces closure to the actual captured
    provider, with the same finite table and publication journal. -/
theorem certify_iff {P : Program Request Value Test RuleId} (core : SharedCalls.Effective P)
    {cut : Cut Request Value Source Stamp} {live : Source → Option Stamp} {seen : Readings Request Value}
    {root : Request} {journal : List (Entry Request Value)} {table : Snapshot Request Value} :
    certify core cut live seen root journal = .ok table ↔
      replay (plan core cut.replies) journal = some table ∧ root ∈ table.requests ∧
      (∀ q ∈ table.requests, checkRead cut live seen q = .ok ()) ∧
      checkClosed (plan core cut.replies) table = true := by
  constructor
  · intro checked
    cases replayed : replay (plan core cut.replies) journal with
    | none => simp [certify, replayed] at checked
    | some obtained =>
        by_cases reached : root ∈ obtained.requests
        · cases found : obtained.requests.forM (checkRead cut live seen) with
          | error reason => simp [certify, replayed, reached, found, bind, Except.bind] at checked
          | ok done_ =>
              cases done_
              by_cases closed : checkClosed (plan core (cut.reported seen)) obtained = true
              · have same : obtained = table := by
                  simpa [certify, replayed, reached, found, closed, bind, Except.bind, pure, Except.pure]
                    using checked
                subst table
                have observed := forM_reads.mp found
                exact ⟨rfl, reached, observed,
                  closed_at_source core closed (fun q present reply => checkRead_agrees (observed q present) reply)⟩
              · simp [certify, replayed, reached, found, closed, bind, Except.bind] at checked
        · simp [certify, replayed, reached, bind, Except.bind] at checked
  · rintro ⟨replayed, reached, observed, actual⟩
    have reported := closed_at_source core actual
      (fun q present reply => (checkRead_agrees (observed q present) reply).symm)
    have found := forM_reads.mpr observed
    simp [certify, replayed, reached, found, reported, bind, Except.bind, pure, Except.pure]

/-- Sound replies come from the chronological journal. Exhaustion also
requires closure of every reached request at the captured host source. -/
theorem certify_exact {P : Program Request Value Test RuleId} (core : SharedCalls.Effective P)
    {cut : Cut Request Value Source Stamp} {live : Source → Option Stamp} {seen : Readings Request Value}
    {root : Request} {journal : List (Entry Request Value)} {table : Snapshot Request Value}
    (checked : certify core cut live seen root journal = .ok table) (value : Value) :
    value ∈ table.read root ↔
      ∃ trace, Walk (withHost P cut.replies) ⟨.call root, []⟩ trace ⟨.returned value, []⟩ := by
  obtain ⟨replayed, reached, _, closed⟩ := (certify_iff core).mp checked
  exact CallTableReplay.exact_at (plan core cut.replies) replayed closed reached value

end Check

#print axioms certify_iff
#print axioms certify_exact

end Mettapedia.GSLT.Compilation.Hosting.Premises.HostCallClosure
