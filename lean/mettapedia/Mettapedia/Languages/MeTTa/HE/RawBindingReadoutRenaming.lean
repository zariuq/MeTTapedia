module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReadout

/-!
# Coherent names for raw HE reads

A renaming applies to the visited path as well as to each variable and
its reply. The read transport preserves the complete adaptive certificate,
and does not require the two graphs to use the same entry order.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReadout

open Spec.Eval.Entry (Value)
open Mettapedia.Machines.ReadOnlyQuery

def Request.rename (names : Equiv.Perm String) (request : Request) : Request :=
  ⟨request.visited.map names, names request.name⟩

def Reply.rename (names : Equiv.Perm String) : Reply → Reply
  | .missing => .missing
  | .cycle => .cycle
  | .value term => .value (term.rename names)

def Slot.rename (names : Equiv.Perm String) : Slot → Slot
  | .representative name => .representative (names name)
  | .assigned value => .assigned (value.rename names)

/-- Correspondence of logical reads, not equality of the graph lists. -/
def RenamesLookups (names : Equiv.Perm String) (before after_ : Graph) : Prop :=
  ∀ name, after_.lookup (names name) = (before.lookup name).map (Slot.rename names)

def renamedGraph (names : Equiv.Perm String) (graph : Graph) : Graph :=
  graph.map fun entry => (names entry.1, entry.2.rename names)

theorem renamedGraph_has_renamed_lookups (names : Equiv.Perm String) (graph : Graph) :
    RenamesLookups names graph (renamedGraph names graph) := by
  intro name
  induction graph with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, slot⟩ := entry
    by_cases equal : name = key
    · subst key
      simp [renamedGraph]
    · have different : names name ≠ names key := fun same => equal (names.injective same)
      have absent : (name == key) = false := by simp [equal]
      have renamedAbsent : (names name == names key) = false := by simp [different]
      simpa [renamedGraph, List.lookup_cons, absent, renamedAbsent] using ih

def ReadStoreRenames (names : Equiv.Perm String) (before after_ : Request → Reply) : Prop :=
  ∀ request, after_ (request.rename names) = (before request).rename names

def renameObservation {A B : Type} (names : Equiv.Perm String) (answer : A → B)
    (first : Observation Request Reply A) : Observation Request Reply B :=
  ⟨answer first.answer, first.reads.map fun item => (item.1.rename names, item.2.rename names)⟩

def renamedTerm (names : Equiv.Perm String) : Option (Value × Bool) → Option (Value × Bool) :=
  Option.map fun item => (item.1.rename names, item.2)

private def renamedTerms (names : Equiv.Perm String) : Option (List Value × Bool) → Option (List Value × Bool) :=
  Option.map fun item => (item.1.map (Value.rename names), item.2)

private theorem consume_rename (names : Equiv.Perm String) (position : Position) (key : String) (reply : Reply) :
    consume position (names key) (reply.rename names) = renamedTerm names (consume position key reply) := by
  cases position <;> cases reply <;> simp [consume, Reply.rename, renamedTerm]

theorem walk_renames_observation (names : Equiv.Perm String) (before after_ : Request → Reply)
    (related : ReadStoreRenames names before after_) (position : Position) (visited : List String) (term : Value) :
    run after_ (walk position (visited.map names) (term.rename names)) =
      renameObservation names (renamedTerm names) (run before (walk position visited term)) := by
  induction term using Value.rec (motive_2 := fun terms =>
      run after_ (walkList position (visited.map names) (terms.map (Value.rename names))) =
        renameObservation names (renamedTerms names) (run before (walkList position visited terms))) with
  | symbol | grounded => simp [walk, run, renameObservation, renamedTerm]
  | var key =>
    have read := related ⟨visited, key⟩
    simp only [Request.rename] at read
    simp [walk, run, read, consume_rename, renameObservation, Request.rename]
  | expression status children ih =>
    simp only [Value.rename_expression, walk, run_map, ih]
    cases observed : (run before (walkList position visited children)).answer with
    | none => simp [renameObservation, renamedTerm, renamedTerms, observed]
    | some reply =>
      obtain ⟨values, changed⟩ := reply
      simp [renameObservation, renamedTerm, renamedTerms, observed]
  | nil => rfl
  | cons first later head rest =>
    simp only [List.map_cons, walkList, run_bind, head]
    cases observed : (run before (walk position visited first)).answer with
    | none => simp [renameObservation, renamedTerm, renamedTerms, observed, run]
    | some reply =>
      obtain ⟨value, changed⟩ := reply
      simp only [renameObservation, renamedTerm, observed, Option.map_some, run_map, rest]
      cases tail : (run before (walkList position visited later)).answer with
      | none => simp [renamedTerms]
      | some reply =>
        obtain ⟨values, more⟩ := reply
        simp [renamedTerms]

private theorem stored_rename (names : Equiv.Perm String) (answer : Option (Value × Bool)) :
    stored (renamedTerm names answer) = (stored answer).rename names := by
  cases answer with
  | none => rfl
  | some answer => rcases answer with ⟨value,changed⟩; rfl

private theorem body_renames_reply (names : Equiv.Perm String) {first second : Graph}
    (graphs : RenamesLookups names first second) (before after_ : Request → Reply)
    (stores : ReadStoreRenames names before after_) (request : Request) :
    (run after_ (body second (request.rename names))).answer =
      ((run before (body first request)).answer).rename names := by
  obtain ⟨visited, name⟩ := request
  have member : names name ∈ visited.map names ↔ name ∈ visited := by
    simp [List.mem_map]
  by_cases seen : name ∈ visited
  · simp [Request.rename, body, run, seen, member, Reply.rename]
  · have lookup := graphs name
    simp only [Request.rename, body, member, ite_eq_right seen, lookup]
    cases found : first.lookup name with
    | none => rfl
    | some slot =>
      cases slot with
      | representative _ => simp [Slot.rename, run, Reply.rename]
      | assigned value =>
        simp only [Option.map_some, Slot.rename, run_map]
        have read := walk_renames_observation names before after_ stores .stored (name :: visited) value
        simp only [List.map_cons] at read
        rw [read]
        exact stored_rename names _

theorem depth_renames_reply (names : Equiv.Perm String) {first second : Graph}
    (graphs : RenamesLookups names first second) (fuel : Nat) :
    ReadStoreRenames names (depth first fuel) (depth second fuel) := by
  induction fuel with
  | zero => intro request; rfl
  | succ fuel ih => intro request; exact body_renames_reply names graphs _ _ ih request

theorem resolve_renames_reply (names : Equiv.Perm String) {first second : Graph}
    (graphs : RenamesLookups names first second) : ReadStoreRenames names (resolve first) (resolve second) := by
  intro request
  let next := request.rename names
  let budget := max (rank first request) (rank second next) + 1
  have left : rank first request < budget := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have right : rank second next < budget := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  change resolve second next = (resolve first request).rename names
  rw [← resolve_eq_covered_depth first request budget left, ← resolve_eq_covered_depth second next budget right]
  exact depth_renames_reply names graphs budget request

theorem materialize_renames_value (names : Equiv.Perm String) {first second : Graph}
    (graphs : RenamesLookups names first second) (term : Value) :
    materialize second (term.rename names) = (materialize first term).rename names := by
  have read := walk_renames_observation names (resolve first) (resolve second)
    (resolve_renames_reply names graphs) .surface [] term
  simp only [List.map_nil] at read
  simp only [materialize, surface, run_map, read, renameObservation]
  cases observed : (run (resolve first) (walk .surface [] term)).answer with
  | none => simp [renamedTerm]
  | some reply =>
    obtain ⟨value, changed⟩ := reply
    cases changed with
    | false => simp [renamedTerm]
    | true => simp [renamedTerm]

end Mettapedia.Languages.MeTTa.HE.RawBindingReadout
