module

public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Visibility of program observations

A policy chooses when to sample each observation. This is independent of
what is observed and of how long an already obtained result is retained.
At an adaptive lookup, the sampled value chooses the rest of the query.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ProgramVisibility

open ReadOnlyQuery (Program Observation Agrees)
open GSLT.Contracts.ReadWindowCuts (Cut Discipline)
open VersionedValidation (History IsVersioning ClassChangedAt)

/-- Four possible boundaries at which to sample the same observation. -/
inductive Grain where
  | unit | scope | call | read
  deriving DecidableEq, Repr

universe u v w x y
variable {Time : Type u} {Key : Type v} {Value : Type w} {Answer : Type x}

/-- The boundaries applicable to a particular lookup. Different lookups of
the same key can have different boundaries. -/
structure Site (Time : Type u) where
  translated : Time
  scopeEntry : Time
  entered : Time
  reached : Time

def Grain.sample (g : Grain) (s : Site Time) : Time :=
  match g with
  | .unit => s.translated
  | .scope => s.scopeEntry
  | .call => s.entered
  | .read => s.reached

def Grain.rank : Grain → Nat
  | .unit => 0
  | .scope => 1
  | .call => 2
  | .read => 3

def Site.nested [LE Time] (s : Site Time) : Prop :=
  s.translated ≤ s.scopeEntry ∧ s.scopeEntry ≤ s.entered ∧ s.entered ≤ s.reached

/-- The four grains order the age of the sample when their boundaries nest.
This orders timestamps, without ordering the values stored there. -/
theorem Grain.sample_mono [Preorder Time] {s : Site Time} (nested : s.nested)
    {first second : Grain} (finer : first.rank ≤ second.rank) :
    first.sample s ≤ second.sample s := by
  obtain ⟨unitScope, scopeCall, callRead⟩ := nested
  cases first <;> cases second <;> simp [Grain.rank, Grain.sample] at finer ⊢ <;>
    first | assumption | exact unitScope.trans scopeCall |
      exact scopeCall.trans callRead | exact unitScope.trans (scopeCall.trans callRead)

abbrev Request (Time : Type u) (Key : Type v) := Site Time × Key

/-- Give an existing adaptive query a boundary at each read. The ordinal
lets two reads of the same key occur under different boundary choices. -/
def atSites (sites : Nat → Key → Site Time) (ordinal : Nat) :
    Program Key Value Answer → Program (Request Time Key) Value Answer
  | .pure answer => .pure answer
  | .read key next => .read (sites ordinal key, key) fun value =>
      atSites sites (ordinal + 1) (next value)

def lookup (history : Time → Key → Value) (policy : Key → Grain) :
    Request Time Key → Value :=
  fun request => history ((policy request.2).sample request.1) request.2

def run (history : Time → Key → Value) (policy : Key → Grain)
    (program : Program (Request Time Key) Value Answer) :
    Observation (Request Time Key) Value Answer :=
  ReadOnlyQuery.run (lookup history policy) program

/-- Assigning one boundary to a query gives the existing single-snapshot
semantics, with the corresponding site recorded on each read. -/
theorem at_one_site (history : Time → Key → Value) (grain : Grain)
    (site : Site Time) (program : Program Key Value Answer) (ordinal : Nat) :
    run history (fun _ => grain) (atSites (fun _ _ => site) ordinal program) =
      let one := ReadOnlyQuery.run (history (grain.sample site)) program
      ⟨one.answer, one.reads.map fun (key, value) => ((site, key), value)⟩ := by
  induction program generalizing ordinal with
  | pure => rfl
  | read key next ih =>
      change
        (let observed := history (grain.sample site) key
         let rest := run history (fun _ => grain) (atSites (fun _ _ => site) (ordinal + 1) (next observed))
         (⟨rest.answer, ((site, key), observed) :: rest.reads⟩ :
           Observation (Request Time Key) Value Answer)) = _
      simp only [ReadOnlyQuery.run, List.map_cons, ih]

/-- Exact agreement is expressed on the actual, answer-dependent sequence
of observations. Negative lookups are included. -/
theorem run_eq_iff (history : Time → Key → Value) (first second : Key → Grain)
    (program : Program (Request Time Key) Value Answer) :
    run history second program = run history first program ↔
      Agrees (lookup history second) (run history first program).reads := by
  constructor
  · intro same
    rw [← same]
    exact ReadOnlyQuery.run_agrees _ _
  · exact ReadOnlyQuery.run_eq_of_agrees _ _ _

/-- Different complete observations have a witness in the first run's
actual read path. The second run need not reach any later key on that path. -/
theorem different_run_has_changed_read (history : Time → Key → Value)
    (first second : Key → Grain) (program : Program (Request Time Key) Value Answer)
    (different : run history second program ≠ run history first program) :
    ∃ entry ∈ (run history first program).reads, lookup history second entry.1 ≠ entry.2 := by
  classical
  by_contra! agrees
  exact different ((run_eq_iff history first second program).mpr agrees)

/-- Every observed value at the earlier boundary suffices. A history is
constant here only on program observations, so other state can still change. -/
theorem run_eq_of_constant (history : Time → Key → Value) (first second : Key → Grain)
    (program : Program (Request Time Key) Value Answer)
    (constant : ∀ key t₁ t₂, history t₁ key = history t₂ key) :
    run history second program = run history first program := by
  have same : lookup history second = lookup history first := by
    funext request
    exact constant request.2 _ _
  exact congrArg (fun view => ReadOnlyQuery.run view program) same

section Versions

variable {steps : Nat} {Region : Type y}
  {history : History steps Key Value} {cls : Key → Region} {version : Cut steps → Region → Nat}
  {first second : Key → Grain}
  {program : Program (Request (Cut steps) Key) Value Answer}

/-- A sample's version test involves the key and the two times chosen for
that particular lookup. A single current version for the entire query is
unnecessary. -/
theorem run_eq_of_versions (law : IsVersioning history cls version)
    (ordered : ∀ entry ∈ (run history first program).reads,
      (first entry.1.2).sample entry.1.1 ≤ (second entry.1.2).sample entry.1.1)
    (stamps : ∀ entry ∈ (run history first program).reads,
      version ((first entry.1.2).sample entry.1.1) (cls entry.1.2) =
        version ((second entry.1.2).sample entry.1.1) (cls entry.1.2)) :
    run history second program = run history first program := by
  apply (run_eq_iff history first second program).mpr
  intro entry member
  have sampled := ReadOnlyQuery.run_agrees (lookup history first) program entry member
  have same := law.same_of_stamps entry.1.2 (ordered entry member) (by
    intro region inside
    rw [VersionedValidation.mem_classFootprint.mp inside]
    exact stamps entry member)
  exact same.symm.trans sampled

/-- For exact counters, equal stamps characterize the absence of a changed
key in that version class, including edits that would later be reversed. -/
theorem versions_eq_iff [∀ k : Region, DecidablePred (ClassChangedAt history cls k)]
    (ordered : ∀ entry ∈ (run history first program).reads,
      (first entry.1.2).sample entry.1.1 ≤ (second entry.1.2).sample entry.1.1) :
    (∀ entry ∈ (run history first program).reads,
      VersionedValidation.countingVersion history cls ((first entry.1.2).sample entry.1.1) (cls entry.1.2) =
        VersionedValidation.countingVersion history cls ((second entry.1.2).sample entry.1.1) (cls entry.1.2)) ↔
    (∀ entry ∈ (run history first program).reads, ∀ i : Fin steps,
      (first entry.1.2).sample entry.1.1 ≤ i.castSucc →
      i.succ ≤ (second entry.1.2).sample entry.1.1 →
      ¬ ClassChangedAt history cls (cls entry.1.2) i) := by
  constructor <;> intro property entry member
  · exact (VersionedValidation.countingVersion_eq_iff (ordered entry member)).mp (property entry member)
  · exact (VersionedValidation.countingVersion_eq_iff (ordered entry member)).mpr (property entry member)

end Versions

#print axioms Grain.sample_mono
#print axioms at_one_site
#print axioms run_eq_iff
#print axioms different_run_has_changed_read
#print axioms run_eq_of_versions
#print axioms versions_eq_iff

end Mettapedia.Machines.ProgramVisibility
