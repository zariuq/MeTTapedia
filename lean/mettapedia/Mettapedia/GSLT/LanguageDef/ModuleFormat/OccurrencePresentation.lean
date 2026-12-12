module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.Envelope
public import Mettapedia.Data.List.PositionedOccurrences
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.Dedup

/-!
# Reading a module envelope from a bag of declarations

A module has one name and two ordered fields: dependencies and exports.
Its occurrences share that name but have positions only within their own
field. Identical assertions of a declaration contract at the point of
reading; the space itself retains all occurrences. Ordinary facts and declarations of other modules are invisible to
that reading. The export payload is data; the reading has no evaluator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.OccurrencePresentation

open Mettapedia.Data.List.PositionedOccurrences (present read read_present)

inductive Entry (Fact : Type*) where
  | name (owner : String)
  | dependency (owner : String) (entry : Dependency × Nat)
  | exportSpec (owner : String) (entry : Export × Nat)
  | fact (value : Fact)

variable {Fact : Type*}

def populate (m : RawModule) : Multiset (Entry Fact) :=
  {Entry.name m.name} +
  (present m.dependencies).map (.dependency m.name) +
  (present m.exports).map (.exportSpec m.name)

def named (owner : String) : Entry Fact → Option Unit
  | .name key => if key = owner then some () else none
  | _ => none

def dependencyAt (owner : String) : Entry Fact → Option (Dependency × Nat)
  | .dependency key entry => if key = owner then some entry else none
  | _ => none

def exportAt (owner : String) : Entry Fact → Option (Export × Nat)
  | .exportSpec key entry => if key = owner then some entry else none
  | _ => none

def fromSpace (owner : String) (s : Multiset (Entry Fact)) : Option RawModule := do
  guard ((s.filterMap (named owner)).dedup = {()})
  let deps ← read (s.filterMap (dependencyAt owner)).dedup
  let exports ← read (s.filterMap (exportAt owner)).dedup
  return ⟨owner, deps, exports⟩

private theorem discard {α β : Type*} (s : Multiset α) :
    s.filterMap (fun _ => (none : Option β)) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a rest ih => simpa [Multiset.filterMap_cons] using ih

private theorem dedup_positions {α : Type*} [DecidableEq α] (word : List α) :
    (present word).dedup = present word :=
  Multiset.dedup_eq_self.mpr (Multiset.coe_nodup.mpr ((List.nodup_zipIdx_map_snd word).of_map _))

theorem from_populate (m : RawModule) :
    fromSpace (Fact := Fact) m.name (populate m) = some m := by
  cases m with
  | mk name deps exports =>
    simp [fromSpace, populate, Multiset.filterMap_cons, Multiset.filterMap_add, Multiset.filterMap_map,
      named, dependencyAt, exportAt, Function.comp_def, discard, Multiset.filterMap_some, dedup_positions, read_present]

/-- Snapshot locality: updates outside the three selected fields do not
change the readout, including its refusal of an ambiguous or absent name. -/
theorem unaffected (name : String) (s extra : Multiset (Entry Fact))
    (names : extra.filterMap (named name) = 0)
    (deps : extra.filterMap (dependencyAt name) = 0)
    (exports : extra.filterMap (exportAt name) = 0) :
    fromSpace name (s + extra) = fromSpace name s := by
  simp [fromSpace, Multiset.filterMap_add, names, deps, exports]

theorem adding_facts (name : String) (s : Multiset (Entry Fact)) (facts : Multiset Fact) :
    fromSpace name (s + facts.map Entry.fact) = fromSpace name s := by
  apply unaffected <;> simp [Multiset.filterMap_map, Function.comp_def, named, dependencyAt, exportAt, discard]

theorem adding_other_module (m : RawModule) (s : Multiset (Entry Fact))
    (name : String) (other : m.name ≠ name) :
    fromSpace name (s + populate m) = fromSpace name s := by
  apply unaffected <;>
    simp [populate, Multiset.filterMap_cons, Multiset.filterMap_add, Multiset.filterMap_map, Function.comp_def,
      named, dependencyAt, exportAt, other, discard]

/-- Source syntax and declarations have the same schema admission. This
does not interpret the contents of an export. -/
theorem admitted_round_trip (limits : Limits) (m : Module limits) :
    (fromSpace (Fact := Fact) m.val.name (populate m.val)).bind
      (fun result => decode? limits (encodeRaw result)) = some m := by
  simp [from_populate]

private theorem contract {α : Type*} [DecidableEq α] (s : Multiset α) :
    (s + s).dedup = s.dedup := Multiset.dedup_ext.mpr (by simp)

theorem repeated_population_exact (m : RawModule) :
    fromSpace (Fact := Fact) m.name (populate m + populate m) = some m := by
  rw [← from_populate (Fact := Fact) m]
  simp only [fromSpace, Multiset.filterMap_add, contract]

theorem conflicting_payloads_refused :
    read (({(7, 0), (8, 0)} : Multiset (Nat × Nat)).dedup) = none := by decide

#print axioms from_populate
#print axioms adding_facts
#print axioms adding_other_module
#print axioms admitted_round_trip
#print axioms repeated_population_exact
#print axioms conflicting_payloads_refused

end Mettapedia.GSLT.LanguageDef.ModuleFormat.OccurrencePresentation
