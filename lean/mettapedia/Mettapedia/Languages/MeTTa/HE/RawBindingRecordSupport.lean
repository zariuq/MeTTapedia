module

public import Batteries.Tactic.OpenPrivate
public import Mettapedia.Languages.MeTTa.HE.RawBindingSupport
public import Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation
public import Mettapedia.Languages.MeTTa.HE.EquationFreshening
import all Mettapedia.Languages.MeTTa.HE.EquationFreshening

/-!
# Names observed in the raw binding presentation

Reading a stored binding cannot expose a key or a payload name
outside the binding record. For a frame with disjoint members, a
class member reads the actual slot of that class.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReadout

open Spec.Eval.Entry (Value)
open Spec.Bindings.ScopeObservation (specBindingVars)
open RawBindingReconciliation (termSupport)
open Mettapedia.Languages.MeTTa.HE.EquationFreshening (atomVariables_eq_typeVars)

private def recordValues (bindings : Bindings) : Value.Environment :=
  bindings.assignments.map fun (name, value) => (name, Value.ofAtom value)

private theorem record_domain_supported (bindings : Bindings) (name : String)
    (known : name ∈ ((recordValues bindings).map Prod.fst ++ (Bindings.mk [] bindings.equalities).eqVarsInOrder).eraseDups) :
    name ∈ specBindingVars bindings := by
  have seen := List.mem_eraseDups.mp known
  rcases List.mem_append.mp seen with assignment | equality
  · obtain ⟨entry,present,same⟩ := List.mem_map.mp assignment
    obtain ⟨⟨key,value⟩,stored,layout⟩ := List.mem_map.mp present
    have keyName : key = name := (congrArg Prod.fst layout).trans same
    rw [← keyName]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(key,value),stored,List.mem_cons_self⟩)
  · have fromEdges := EqualityClosure.mem_eqVarsInOrder_iff.mp equality
    exact List.mem_append_right _ fromEdges

private theorem stored_value_supported (bindings : Bindings) (key : String) (value : Value)
    (read : (recordValues bindings).lookup key = some value) : termSupport value ⊆ specBindingVars bindings := by
  obtain ⟨earlier,later,layout,_⟩ := List.lookup_eq_some_iff.mp read
  have seen : (key,value) ∈ recordValues bindings := by rw [layout]; simp
  obtain ⟨⟨owner,atom⟩,stored,pair⟩ := List.mem_map.mp seen
  have exactValue : Value.ofAtom atom = value := congrArg Prod.snd pair
  rw [← exactValue,termSupport,Value.erase_ofAtom,atomVariables_eq_typeVars]
  intro name used
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(owner,atom),stored,List.mem_cons_of_mem _ used⟩)

theorem record_lookup_support (bindings : Bindings) (key : String) (slot : Slot)
    (read : (ofRecord bindings).lookup key = some slot) :
    key ∈ specBindingVars bindings ∧ ∀ value, slot = .assigned value → termSupport value ⊆ specBindingVars bindings := by
  obtain ⟨earlier,later,layout,_⟩ := List.lookup_eq_some_iff.mp read
  have seen : (key,slot) ∈ ofRecord bindings := by rw [layout]; simp
  let edges := Bindings.mk [] bindings.equalities
  let values := recordValues bindings
  let chosen (name : String) := (edges.eqClassOrdered name).findSome? (values.lookup ·)
  dsimp only [ofRecord,graphOf] at seen
  obtain ⟨name,printed,pair⟩ := List.mem_map.mp seen
  obtain ⟨rfl,same⟩ := Prod.mk.inj pair
  refine ⟨record_domain_supported bindings name printed,?_⟩
  intro value assigned
  change (match chosen name with
    | some payload => Slot.assigned payload
    | none => Slot.representative ((edges.eqClassOrdered name).headD name)) = slot at same
  rw [assigned] at same
  cases found : chosen name with
  | none => rw [found] at same; cases same
  | some payload =>
    rw [found] at same
    obtain rfl := Slot.assigned.inj same
    obtain ⟨before,source,after,_,selected,_⟩ := List.findSome?_eq_some_iff.mp found
    exact stored_value_supported bindings source payload selected

#print axioms record_lookup_support

end Mettapedia.Languages.MeTTa.HE.RawBindingReadout

namespace Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

open RawBindingReadout (Slot Graph)

private theorem lookup_distinct (entries : Graph) (unique : (entries.map Prod.fst).Nodup)
    {key : String} {slot : Slot} (seen : (key,slot) ∈ entries) : entries.lookup key = some slot := by
  induction entries with
  | nil => cases seen
  | cons head tail ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · simp [List.lookup]
    · have notEarlier : key ≠ head.1 := by
        intro same
        have listed : key ∈ tail.map Prod.fst := List.mem_map.mpr ⟨(key,slot),later,rfl⟩
        exact (List.nodup_cons.mp unique).1 (same ▸ listed)
      have misses : (key == head.1) = false := Bool.eq_false_of_not_eq_true (fun yes => notEarlier (beq_iff_eq.mp yes))
      rw [List.lookup_cons,misses]
      exact ih (List.nodup_cons.mp unique).2 later

theorem graph_keys (frame : Frame) : (graph frame).map Prod.fst = names frame := by
  simp [graph,names,List.map_flatMap,List.map_map,Function.comp_def]

theorem graph_lookup_member {frame : Frame} {group : Class} {name : String} (unique : (names frame).Nodup)
    (listed : group ∈ frame) (member : name ∈ group.members) :
    (graph frame).lookup name = some (group.payload.elim (.representative group.representative) Slot.assigned) := by
  apply lookup_distinct _ (graph_keys frame ▸ unique)
  exact List.mem_flatMap.mpr ⟨group,listed,List.mem_map.mpr ⟨name,member,rfl⟩⟩

#print axioms graph_lookup_member

end Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
