module

public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.List.Sections
public import Mettapedia.Languages.MeTTa.HE.RawBindingKey

/-! Finite record inventories for raw matching keys. Existing duplicate
assignments are retained verbatim. An assignment can replace a value or
append a previously unknown name, but neither operation increases the
number of duplicate name slots in a record. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawMatchingInventory

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open RawBindingKey (key eraseDups_snoc eraseDups_nodup)
open Spec.Match.Merge (Constraint constraints)

def assignmentNames (record : Bindings) : List String := record.assignments.map Prod.fst

def duplicateSlots (record : Bindings) : Nat := (assignmentNames record).length - (assignmentNames record).eraseDups.length

private theorem lookup_names (entries : List (String × Atom)) (name : String) :
    (entries.lookup name).isSome = true ↔ name ∈ entries.map Prod.fst := by
  induction entries with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨first, old⟩ := entry
    by_cases same : name = first
    · subst first
      simp [List.lookup]
    · have different : (name == first) = false := by simp [same]
      simp [List.lookup, different, same, ih]

theorem isBound_iff (record : Bindings) (name : String) :
    record.isBound name = true ↔ name ∈ assignmentNames record := lookup_names _ _

theorem assignmentNames_assign (record : Bindings) (name : String) (atom : Atom) :
    assignmentNames (record.assign name atom) =
      if record.isBound name then assignmentNames record else assignmentNames record ++ [name] := by
  unfold assignmentNames Bindings.assign
  split
  · simp only [List.map_map]
    apply List.map_congr_left
    intro slot _
    obtain ⟨first, previous⟩ := slot
    simp only [Function.comp_def]
    split <;> rfl
  · simp

@[simp] theorem duplicateSlots_assign (record : Bindings) (name : String) (atom : Atom) :
    duplicateSlots (record.assign name atom) = duplicateSlots record := by
  unfold duplicateSlots
  rw [assignmentNames_assign]
  by_cases bound : record.isBound name = true
  · rw [ite_eq_left bound]
  · have fresh : name ∉ assignmentNames record := fun present => bound ((isBound_iff _ _).mpr present)
    simp only [ite_eq_right bound, eraseDups_snoc, ite_eq_right fresh, List.length_append, List.length_singleton]
    omega

structure Alphabet where
  names : List String
  atoms : List Atom
  copies : Nat

def Alphabet.writes (alphabet : Alphabet) : List (String × Atom) := alphabet.names.product alphabet.atoms
def Alphabet.edges (alphabet : Alphabet) : List (String × String) := alphabet.names.product alphabet.names
def Alphabet.constraints (alphabet : Alphabet) : List Constraint :=
  alphabet.writes.map (fun p => .value p.1 p.2) ++ alphabet.edges.map (fun p => .equality p.1 p.2)

structure Within (alphabet : Alphabet) (record : Bindings) : Prop where
  writes : record.assignments ⊆ alphabet.writes
  edges : record.equalities ⊆ alphabet.edges
  copies : duplicateSlots record ≤ alphabet.copies

theorem Within.empty (alphabet : Alphabet) : Within alphabet Bindings.empty := by
  constructor <;> simp [Bindings.empty, duplicateSlots, assignmentNames]

theorem Within.recode {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record) :
    Within alphabet (key record) :=
  ⟨known.writes, fun _ present => known.edges (List.mem_eraseDups.mp present), known.copies⟩

theorem Within.assign {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record)
    {name : String} {atom : Atom} (label : name ∈ alphabet.names) (value : atom ∈ alphabet.atoms) :
    Within alphabet (record.assign name atom) := by
  refine ⟨?_, known.edges, by simpa only [duplicateSlots_assign] using known.copies⟩
  intro incoming reached
  simp only [Bindings.assign] at reached
  split at reached
  · obtain ⟨⟨oldName, oldAtom⟩, stored, form⟩ := List.mem_map.mp reached
    simp only at form
    split at form
    · subst incoming
      exact List.mem_product.mpr ⟨(List.mem_product.mp (known.writes stored)).1, value⟩
    · subst incoming
      exact known.writes stored
  · rcases List.mem_append.mp reached with stored | single
    · exact known.writes stored
    · obtain rfl := List.mem_singleton.mp single
      exact List.mem_product.mpr ⟨label, value⟩

theorem Within.addEquality {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record)
    {left right : String} (first : left ∈ alphabet.names) (second : right ∈ alphabet.names) :
    Within alphabet (record.addEquality left right) := by
  refine ⟨known.writes, ?_, known.copies⟩
  intro edge present
  rcases List.mem_append.mp present with stored | single
  · exact known.edges stored
  · obtain rfl := List.mem_singleton.mp single
    exact List.mem_product.mpr ⟨first, second⟩

theorem Within.assignment_limit {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record) :
    record.assignments.length ≤ alphabet.copies + alphabet.names.length := by
  have included : (assignmentNames record).eraseDups ⊆ alphabet.names := by
    intro name seen
    obtain ⟨⟨slot, value⟩, listed, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp seen)
    exact (List.mem_product.mp (known.writes listed)).1
  have cap := (eraseDups_nodup (assignmentNames record)).length_le_of_subset included
  have slack := known.copies
  change (assignmentNames record).length - (assignmentNames record).eraseDups.length ≤ alphabet.copies at slack
  rw [show record.assignments.length = (assignmentNames record).length by simp [assignmentNames]]
  omega

theorem Within.classAtoms {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record) (root : String) :
    record.classValues root ⊆ alphabet.atoms := by
  intro value occurs
  obtain ⟨name, _, same⟩ := List.mem_filterMap.mp occurs
  obtain ⟨earlier, later, found, _⟩ := List.lookup_eq_some_iff.mp same
  have entry : (name, value) ∈ record.assignments := by rw [found]; simp
  exact (List.mem_product.mp (known.writes entry)).2

theorem Within.constraint_letters {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record) :
    constraints record ⊆ alphabet.constraints := by
  intro constraint appears
  simp only [constraints, List.mem_eraseDups, List.mem_append, List.mem_map] at appears
  rw [Alphabet.constraints, List.mem_append]
  rcases appears with ⟨entry, stored, rfl⟩ | ⟨edge, stored, rfl⟩
  · exact Or.inl (List.mem_map_of_mem (known.writes stored))
  · exact Or.inr (List.mem_map_of_mem (known.edges stored))

theorem Within.constraint_limit {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record) :
    (constraints record).length ≤ alphabet.constraints.length :=
  (eraseDups_nodup _).length_le_of_subset known.constraint_letters

def words {A : Type*} (letters : List A) (limit : Nat) : List (List A) :=
  (List.range (limit + 1)).flatMap (fun n => List.sections (List.replicate n letters))

theorem words_contains {A : Type*} {letters input : List A} {limit : Nat}
    (length : input.length ≤ limit) (allowed : input ⊆ letters) : input ∈ words letters limit := by
  apply List.mem_flatMap.mpr
  refine ⟨input.length, List.mem_range.mpr (Nat.lt_succ_of_le length), List.mem_sections.mpr ?_⟩
  clear length limit
  induction input with
  | nil => exact .nil
  | cons first rest ih =>
    exact .cons (allowed List.mem_cons_self) (ih (fun _ selected => allowed (List.mem_cons_of_mem _ selected)))

def Alphabet.records (alphabet : Alphabet) : List Bindings :=
  (words alphabet.writes (alphabet.copies + alphabet.names.length)).flatMap fun assignments =>
    (words alphabet.edges alphabet.edges.length).map (Bindings.mk assignments)

/-- Every projected record within the alphabet has a seat in the finite
enumeration, without reducing any distinct assignment or equality edge. -/
theorem Within.key_registered {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record) :
    key record ∈ alphabet.records := by
  have normalized : Within alphabet (key record) := known.recode
  have limit : (key record).equalities.length ≤ alphabet.edges.length :=
    (eraseDups_nodup record.equalities).length_le_of_subset normalized.edges
  apply List.mem_flatMap.mpr
  refine ⟨(key record).assignments, words_contains normalized.assignment_limit normalized.writes, ?_⟩
  exact List.mem_map.mpr ⟨(key record).equalities, words_contains limit normalized.edges, by cases record; rfl⟩

theorem Within.key_edge_limit {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record) :
    (key record).equalities.length ≤ alphabet.edges.length :=
  (eraseDups_nodup record.equalities).length_le_of_subset known.recode.edges

theorem Within.reconcile_limit {alphabet : Alphabet} {record : Bindings} (known : Within alphabet record)
    (left right : String) : (((key record).addEquality left right).classValues left).length ≤ 2 * (alphabet.edges.length + 1) + 1 := by
  have raw := RawBindingKey.values_length ((key record).addEquality left right) left
  have bounded := known.key_edge_limit
  calc
    _ ≤ 2 * ((key record).addEquality left right).equalities.length + 1 := raw
    _ ≤ _ := by
      simp only [Bindings.addEquality, List.length_append, List.length_singleton]
      omega

end Mettapedia.Languages.MeTTa.HE.RawMatchingInventory
