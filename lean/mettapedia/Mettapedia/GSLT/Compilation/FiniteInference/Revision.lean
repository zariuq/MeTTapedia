module

public import Mettapedia.ProbabilityTheory.StochasticInference.Ledger

/-!
# Exact revision of identified count evidence

The finite executor scans a list of identified evidence entries. Its
observations distinguish a fresh registration, a replay, a conflict, an
activity change and a missing source. Distinct identities are the invariant
that makes stopping the activity scan at the first match sound.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference.Revision

open Mettapedia.ProbabilityTheory.StochasticInference

abbrev Counts := Nat × Nat
abbrev Entries (Id : Type*) := List (EvidenceEntry Id Counts)

inductive Request (Id : Type*)
  | observe (id : Id) (payload : Counts)
  | setActive (id : Id) (active : Bool)

inductive Result (Id : Type*)
  | recorded (entries : Entries Id)
  | replay (entries : Entries Id)
  | changed (entries : Entries Id)
  | conflict (id : Id)
  | unknown (id : Id)
  deriving DecidableEq

variable {Id : Type*} [DecidableEq Id]

/-- The payload lookup performed by the target, including inactive evidence. -/
def lookupPayload (id : Id) : Entries Id → Option Counts
  | [] => none
  | entry :: rest => if id = entry.id then some entry.payload else lookupPayload id rest

theorem lookupPayload_eq (id : Id) (entries : Entries Id) :
    lookupPayload id entries =
      (entries.find? fun entry => decide (entry.id = id)).map EvidenceEntry.payload := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    by_cases same : id = entry.id
    · subst id
      simp [lookupPayload]
    · simp [lookupPayload, same, Ne.symm same, ih]

def setActiveList (id : Id) (on : Bool) : Entries Id → Option (Entries Id)
  | [] => none
  | entry :: rest =>
    if id = entry.id then some ({ entry with active := on } :: rest)
    else (setActiveList id on rest).map (entry :: ·)

def mark (id : Id) (on : Bool) (entry : EvidenceEntry Id Counts) : EvidenceEntry Id Counts :=
  if entry.id = id then { entry with active := on } else entry

private theorem mark_other (id : Id) (on : Bool) (entries : Entries Id)
    (absent : id ∉ entries.map EvidenceEntry.id) :
    entries.map (mark id on) = entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    have different : entry.id ≠ id := fun same => absent (by simp [same])
    have rest_absent : id ∉ rest.map EvidenceEntry.id := fun member => absent (by simp [member])
    simp [mark, different, ih rest_absent]

theorem setActiveList_eq (id : Id) (on : Bool) (entries : Entries Id)
    (distinct : (entries.map EvidenceEntry.id).Nodup) :
    setActiveList id on entries =
      (entries.find? fun entry => decide (entry.id = id)).map
        (fun _ => entries.map (mark id on)) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨fresh, noDups⟩ := List.nodup_cons.mp distinct
    by_cases same : id = entry.id
    · subst id
      simp [setActiveList, mark, mark_other entry.id on rest fresh]
    · simp [setActiveList, mark, same, Ne.symm same, ih noDups, Option.map_map, Function.comp_def]

def execute (entries : Entries Id) (request : Request Id) : Result Id :=
  match request with
  | .observe id payload =>
    match lookupPayload id entries with
    | none => .recorded (⟨id, payload, true⟩ :: entries)
    | some existing => if existing = payload then .replay entries else .conflict id
  | .setActive id on =>
    match setActiveList id on entries with
    | none => .unknown id
    | some updated => .changed updated

def source (ledger : EvidenceLedger Id Counts) (request : Request Id) : Result Id :=
  match request with
  | .observe id payload =>
    match ledger.observe id payload with
    | .error conflict => .conflict conflict
    | .ok (.recorded, next) => .recorded next.entries
    | .ok (.replay, next) => .replay next.entries
  | .setActive id on =>
    if ledger.lookup id = none then .unknown id else .changed (ledger.setActive id on).entries

theorem execute_correct (ledger : EvidenceLedger Id Counts) (request : Request Id) :
    execute ledger.entries request = source ledger request := by
  cases request with
  | observe id payload =>
    unfold execute source
    dsimp only
    have lookup : lookupPayload id ledger.entries = (ledger.lookup id).map EvidenceEntry.payload :=
      lookupPayload_eq id ledger.entries
    rw [lookup]
    cases found : ledger.lookup id with
    | none => simp [EvidenceLedger.observe_fresh _ _ _ found]
    | some entry =>
      by_cases same : entry.payload = payload
      · rw [← same, EvidenceLedger.observe_replay _ _ _ found]
        simp
      · simp [same, EvidenceLedger.observe_conflict ledger id entry found payload same]
  | setActive id on =>
    unfold execute source
    dsimp only
    have update : setActiveList id on ledger.entries =
        (ledger.lookup id).map (fun _ => (ledger.setActive id on).entries) :=
      setActiveList_eq id on ledger.entries ledger.distinct
    rw [update]
    cases ledger.lookup id <;> rfl

def count : Entries Id → Counts
  | [] => (0, 0)
  | entry :: rest =>
    let tail := count rest
    if entry.active then (entry.payload.1 + tail.1, entry.payload.2 + tail.2) else tail

omit [DecidableEq Id] in
theorem count_eq (entries : Entries Id) :
    count entries =
      (((entries.filter EvidenceEntry.active).map (fun entry => entry.payload.1)).sum,
       ((entries.filter EvidenceEntry.active).map (fun entry => entry.payload.2)).sum) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    cases activity : entry.active <;> simp [count, activity, ih]

private theorem retract_filter (id : Id) (entries : Entries Id) :
    (entries.map (mark id false)).filter EvidenceEntry.active =
      (entries.filter EvidenceEntry.active).filter (fun entry => entry.id != id) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    by_cases same : entry.id = id <;>
      cases activity : entry.active <;> simp [mark, same, activity, ih]

theorem retract_exact (ledger : EvidenceLedger Id Counts) (id : Id) :
    (ledger.retract id).active = ledger.active.filter (fun entry => entry.id != id) :=
  retract_filter id ledger.entries

end Mettapedia.GSLT.Compilation.FiniteInference.Revision
