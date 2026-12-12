module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Specialize
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Retaining compiled conditions across theory edits

A condition service may read a theory, not just receive a fixed pointer to a function. Capture the
theory cells actually read by a compiled question. With a sound versioning, an unchanged stamp
preserves the question's full ordered list, including an empty list. An invalid block is removed
before the machine uses it; the ordinary question runs at the current snapshot. None of these
operations publishes a firing.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Tabulation)
open ReadOnlyQuery VersionedValidation

variable {F T V B Key Cell Class : Type} {steps : Nat}

abbrev Query (F T B V Key Cell : Type) := AskKey F T B → Program Key Cell (List V)

/-- Interpret the condition service in one snapshot of its theory. The output is ordered and may
have duplicates. `query` may read further declarations after reading an equation or a type. -/
def snapshotAnswers (table : Tabulation F T) (query : Query F T B V Key Cell) (theory : Key → Cell) :
    Answers F T V B := ⟨table, fun c θ => (ReadOnlyQuery.run theory (query (.ofCondition c θ))).answer⟩

@[simp] theorem askMemory_snapshotAnswers (table : Tabulation F T)
    (query : Query F T B V Key Cell) (theory : Key → Cell) (key : AskKey F T B) :
    askMemory (snapshotAnswers table query theory) key = (ReadOnlyQuery.run theory (query key)).answer := by
  rcases key with ⟨⟨name, value, arguments⟩, bindings⟩
  rfl

abbrev ConditionBlock (M : Matcher T V B) (table : Tabulation F T) :=
  Supercompilation.Block (askDescription M table)

variable {M : Matcher T V B} {table : Tabulation F T}

/-- Take the union as an ordered read list; reads of absent definitions are still reads. -/
def questionReads (query : Query F T B V Key Cell) (theory : Key → Cell)
    (block : ConditionBlock M table) : Reads Key Cell :=
  block.residual.reads.flatMap fun looked => (ReadOnlyQuery.run theory (query looked.1)).reads

theorem questionReads_agree (query : Query F T B V Key Cell) (theory : Key → Cell)
    (block : ConditionBlock M table) : Agrees theory (questionReads query theory block) := by
  intro observed inside
  obtain ⟨asked, _, read⟩ := List.mem_flatMap.mp inside
  exact run_agrees theory (query asked.1) observed read

variable [DecidableEq Class]

/-- A retained block records its captured code and a stamp on the *theory* reads that produced
the capture, rather than a hash of the answer or the apparent head alone. -/
structure StampedAsks (query : Query F T B V Key Cell) (history : History steps Key Cell)
    (classOf : Key → Class) (version : Cut steps → Class → Nat) (before : Cut steps) where
  entries : List (ConditionBlock M table × Stamp Class)
  answersAgree : ∀ entry ∈ entries,
    Agrees (askMemory (snapshotAnswers table query (history before))) entry.1.residual.reads
  records : ∀ entry ∈ entries,
    entry.2 = takeStamp classOf version before (questionReads query (history before) entry.1)

namespace StampedAsks

variable {query : Query F T B V Key Cell} {history : History steps Key Cell}
  {classOf : Key → Class} {version : Cut steps → Class → Nat} {before current : Cut steps}

def capture (plan : SpecializedAsks M (snapshotAnswers table query (history before))) :
    StampedAsks (M := M) (table := table) query history classOf version before where
  entries := plan.blocks.map fun b => (b, takeStamp classOf version before (questionReads query (history before) b))
  answersAgree := by
    intro entry located
    obtain ⟨b, inside, rfl⟩ := List.mem_map.mp located
    exact plan.captures b inside
  records := by
    intro entry located
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp located
    rfl

theorem accepted_agrees (plan : StampedAsks (M := M) (table := table) query history classOf version before)
    (law : IsVersioning history classOf version) (forward : before ≤ current)
    (entry : ConditionBlock M table × Stamp Class) (member : entry ∈ plan.entries)
    (accepts : checkStamp version current entry.2 = true) :
    Agrees (askMemory (snapshotAnswers table query (history current))) entry.1.residual.reads := by
  intro asked present
  have agrees := agrees_of_stampAgrees law forward (questionReads_agree query (history before) entry.1)
    (plan.records entry member ▸ (checkStamp_iff _ _ _).mp accepts)
  have readsAgree : Agrees (history current) (ReadOnlyQuery.run (history before) (query asked.1)).reads := by
    intro observed read
    exact agrees observed (List.mem_flatMap.mpr ⟨asked, present, read⟩)
  have same := congrArg Observation.answer
    (run_eq_of_agrees (history before) (history current) (query asked.1) readsAgree)
  rw [askMemory_snapshotAnswers, same, ← askMemory_snapshotAnswers table query (history before)]
  exact plan.answersAgree entry member asked present

/-- Re-enter an edited theory with just the still-valid blocks. Re-entry compares stamps; it
does not rerun the retained questions. It produces the usual executable driving graph, now
proved against the current service, so all existing handback theorems apply. -/
def retain (plan : StampedAsks (M := M) (table := table) query history classOf version before)
    (law : IsVersioning history classOf version) (forward : before ≤ current) :
    SpecializedAsks M (snapshotAnswers table query (history current)) where
  blocks := (plan.entries.filter fun e => checkStamp version current e.2).map Prod.fst
  captures := by
    intro block member
    obtain ⟨entry, kept, rfl⟩ := List.mem_map.mp member
    obtain ⟨member, accepted⟩ := List.mem_filter.mp kept
    exact plan.accepted_agrees law forward entry member accepted

end StampedAsks

end Mettapedia.Machines.TIsa.Derivation.Conditions
