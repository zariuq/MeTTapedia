module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReadoutRenaming
public import Mettapedia.Algebra.OccurrenceIdentity

/-!
# Readout of an ordered binding record under renaming

The same class member provides the first stored value after renaming.
This is a fact about the record's actual lookup, not just its finite
models, so it also applies to records with cyclic stored values.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReadout

open Spec.Bindings.ScopeObservation (renameBindings renameBindings_eqVarsInOrder renameBindings_eqClassOrdered)
open Spec.Eval.Entry (Value)
open Mettapedia.Algebra.OccurrenceIdentity (eraseDups_map_injective)

private theorem first_value_renamed (p : Equiv.Perm String) (values : Value.Environment) (members : List String) :
    (members.map p).findSome? (fun key => (Value.renameEnvironment p values).lookup key) =
      (members.findSome? (fun key => values.lookup key)).map (Value.rename p) := by
  induction members with
  | nil => rfl
  | cons first later ih =>
    simp only [List.map_cons,List.findSome?_cons,Value.lookup_renameEnvironment]
    cases values.lookup first <;> simp only [Option.map_none,Option.map_some,ih]

theorem graphOf_renamed (p : Equiv.Perm String) (values : Value.Environment) (edges : List (String × String)) :
    graphOf (Value.renameEnvironment p values) (edges.map (fun edge => (p edge.1,p edge.2))) =
      renamedGraph p (graphOf values edges) := by
  let original : Bindings := ⟨[],edges⟩
  have same : (⟨[],edges.map fun edge => (p edge.1,p edge.2)⟩ : Bindings) = renameBindings p original := rfl
  have keys : (Value.renameEnvironment p values).map Prod.fst = (values.map Prod.fst).map p := by
    simp [Value.renameEnvironment,List.map_map,Function.comp_def]
  unfold graphOf
  rw [same]
  dsimp only
  rw [keys,renameBindings_eqVarsInOrder,← List.map_append,eraseDups_map_injective _ p.injective]
  simp only [renamedGraph,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro name _
  change (p name, (match ((renameBindings p original).eqClassOrdered (p name)).findSome?
      (fun key => (Value.renameEnvironment p values).lookup key) with
    | some value => Slot.assigned value
    | none => Slot.representative (((renameBindings p original).eqClassOrdered (p name)).headD (p name)))) =
    (p name, (match (original.eqClassOrdered name).findSome? (fun key => values.lookup key) with
    | some value => Slot.assigned value
    | none => Slot.representative ((original.eqClassOrdered name).headD name)).rename p)
  rw [renameBindings_eqClassOrdered,first_value_renamed]
  cases (original.eqClassOrdered name).findSome? (fun key => values.lookup key) with
  | none => cases original.eqClassOrdered name <;> rfl
  | some value => rfl

theorem ofRecord_renamed (p : Equiv.Perm String) (record : Bindings) :
    ofRecord (renameBindings p record) = renamedGraph p (ofRecord record) := by
  simpa only [renameBindings,ofRecord,List.map_map,Function.comp_def,Value.renameEnvironment,Value.rename_ofAtom] using
    graphOf_renamed p (record.assignments.map fun entry => (entry.1,Value.ofAtom entry.2)) record.equalities

theorem record_reads_renamed (p : Equiv.Perm String) (record : Bindings) :
    RenamesLookups p (ofRecord record) (ofRecord (renameBindings p record)) := by
  rw [ofRecord_renamed]
  exact renamedGraph_has_renamed_lookups p _

#print axioms graphOf_renamed
#print axioms record_reads_renamed

end Mettapedia.Languages.MeTTa.HE.RawBindingReadout
