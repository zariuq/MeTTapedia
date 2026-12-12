module

public import Mettapedia.Languages.MeTTa.HE.AnnotatedRawMatching
public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
public import Mettapedia.Languages.MeTTa.HE.EqualityClosure
public import Mettapedia.Util.LinearHash

/-!
# Reading ordered annotated records as raw frames

The representative groups the names, not the erased payload. The selected
annotated value is the first stored value of the ordered class, exactly
as in a local record read. Constructor cycles require no finite model.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.AnnotatedRawFrameReadout

open AnnotatedRawMatching (Record)
open Spec.Eval.Entry (Value)
open RawBindingReadout (Slot)
open RawBindingScopeExit (Frame Class)
open EqualityClosure

def support (record : Record) : List String :=
  ((record.assignments.map Prod.fst) ++ record.erase.eqVarsInOrder).eraseDups

def representatives (record : Record) : List String :=
  (support record |>.map record.erase.eqRepresentative).eraseDups

def classAt (record : Record) (root : String) : Class :=
  let members := record.erase.eqClassOrdered root
  ⟨members,root,members.findSome? (record.assignments.lookup ·)⟩

def frame (record : Record) : Frame :=
  (representatives record).map (classAt record)

private theorem self_mem (record : Record) (root : String) :
    root ∈ record.erase.eqClassOrdered root :=
  mem_eqClassOrdered_iff.mpr (mem_eqClass_iff_reachable.mpr .rfl)

private theorem leader_mem (record : Record) (root : String) :
    record.erase.eqRepresentative root ∈ record.erase.eqClassOrdered root := by
  have self := self_mem record root
  unfold Bindings.eqRepresentative
  cases seen : record.erase.eqClassOrdered root with
  | nil => simp [seen] at self
  | cons first rest => simp

private theorem ordered_eq {record : Record} {root name : String}
    (inside : name ∈ record.erase.eqClassOrdered root) :
    record.erase.eqClassOrdered root = record.erase.eqClassOrdered name :=
  eqClassOrdered_eq_of_reachable (mem_eqClass_iff_reachable.mp (mem_eqClassOrdered_iff.mp inside))

private theorem support_of_member {record : Record} {root name : String}
    (rootIn : root ∈ support record) (member : name ∈ record.erase.eqClassOrdered root) :
    name ∈ support record := by
  unfold Bindings.eqClassOrdered at member
  generalize found : record.erase.eqVarsInOrder.filter
      (fun key => (record.erase.eqClass root).contains key) = names at member
  cases names with
  | nil =>
    have same := List.mem_singleton.mp member
    exact same.symm ▸ rootIn
  | cons first rest =>
    have inFilter : name ∈ record.erase.eqVarsInOrder.filter
        (fun key => (record.erase.eqClass root).contains key) := by
      rw [found]
      exact member
    have inOrder : name ∈ record.erase.eqVarsInOrder :=
      (List.mem_filter.mp inFilter).1
    simp [support,inOrder]

private theorem root_in_support {record : Record} {root : String}
    (seen : root ∈ representatives record) : root ∈ support record := by
  obtain ⟨name,inside,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp seen)
  exact support_of_member inside (leader_mem ..)

theorem frame_has_exact_names (record : Record) (name : String) :
    name ∈ RawBindingScopeExit.names (frame record) ↔ name ∈ support record := by
  constructor
  · intro stored
    obtain ⟨group,inFrame,inClass⟩ := List.mem_flatMap.mp stored
    obtain ⟨root,inRoots,rfl⟩ := List.mem_map.mp inFrame
    exact support_of_member (root_in_support inRoots) inClass
  · intro known
    let root := record.erase.eqRepresentative name
    have rootListed : root ∈ representatives record :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨name,known,rfl⟩)
    refine List.mem_flatMap.mpr ⟨classAt record root,List.mem_map.mpr ⟨root,rootListed,rfl⟩,?_⟩
    change name ∈ record.erase.eqClassOrdered root
    rw [← ordered_eq (leader_mem record name)]
    exact self_mem record name

def recordSlot (record : Record) (key : String) : Slot :=
  (classAt record key).payload.elim (.representative (record.erase.eqRepresentative key)) Slot.assigned

private theorem slot_same_class {record : Record} {root name : String}
    (inside : name ∈ record.erase.eqClassOrdered root)
    (leader : record.erase.eqRepresentative root = root) :
    (classAt record root).payload.elim (.representative root) Slot.assigned = recordSlot record name := by
  have names := ordered_eq inside
  have sameLeader : record.erase.eqRepresentative root = record.erase.eqRepresentative name := by
    unfold Bindings.eqRepresentative
    rw [← names]
    have present := self_mem record root
    cases seen : record.erase.eqClassOrdered root with
    | nil => simp [seen] at present
    | cons _ _ => rfl
  simp only [recordSlot,classAt,names,← sameLeader,leader]

private theorem leader_idempotent (record : Record) (name : String) :
    record.erase.eqRepresentative (record.erase.eqRepresentative name) = record.erase.eqRepresentative name := by
  change (record.erase.eqClassOrdered (record.erase.eqRepresentative name)).headD _ =
    record.erase.eqRepresentative name
  have same := ordered_eq (leader_mem record name)
  rw [← same]
  have present := self_mem record name
  cases seen : record.erase.eqClassOrdered name with
  | nil => simp [seen] at present
  | cons _ _ => simp only [Bindings.eqRepresentative,seen,List.headD_cons]

private theorem graph_entry {record : Record} {name : String} {slot : Slot}
    (seen : (name,slot) ∈ RawBindingScopeExit.graph (frame record)) :
    name ∈ support record ∧ slot = recordSlot record name := by
  obtain ⟨group,listed,sourced⟩ := List.mem_flatMap.mp seen
  obtain ⟨root,inRoots,rfl⟩ := List.mem_map.mp listed
  obtain ⟨member,inClass,same⟩ := List.mem_map.mp sourced
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  refine ⟨support_of_member (root_in_support inRoots) inClass,slot_same_class inClass ?_⟩
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp inRoots)
  exact leader_idempotent record source

private theorem lookup_on_domain (items : List String) (value : String → Slot) (key : String) :
    (items.map (fun name => (name,value name))).lookup key = if key ∈ items then some (value key) else none := by
  induction items with
  | nil => rfl
  | cons name tail ih =>
    by_cases same : key = name
    · subst name
      simp
    · have different : (key == name) = false :=
        Bool.eq_false_of_not_eq_true (fun matched => same (beq_iff_eq.mp matched))
      simp [List.lookup,different,same,ih]

theorem record_graph_reads (record : Record) (name : String) :
    (RawBindingReadout.graphOf record.assignments record.equalities).lookup name =
      if name ∈ support record then some (recordSlot record name) else none := by
  have graph : RawBindingReadout.graphOf record.assignments record.equalities =
      (support record).map (fun key => (key,recordSlot record key)) := by
    unfold RawBindingReadout.graphOf
    change (support record).map _ = _
    apply List.map_congr_left
    intro key _
    change (key, match (record.erase.eqClassOrdered key).findSome? (record.assignments.lookup ·) with
      | some value => Slot.assigned value
      | none => .representative (record.erase.eqRepresentative key)) = (key,recordSlot record key)
    dsimp only [recordSlot,classAt]
    cases (record.erase.eqClassOrdered key).findSome? (record.assignments.lookup ·) <;> rfl
  rw [graph]
  exact lookup_on_domain (support record) _ name

theorem frame_graph_reads (record : Record) (name : String) :
    (RawBindingScopeExit.graph (frame record)).lookup name =
      (RawBindingReadout.graphOf record.assignments record.equalities).lookup name := by
  rw [record_graph_reads]
  cases observed : (RawBindingScopeExit.graph (frame record)).lookup name with
  | none =>
    by_cases known : name ∈ support record
    · obtain ⟨group,listed,member⟩ := List.mem_flatMap.mp ((frame_has_exact_names ..).mpr known)
      let slot := group.payload.elim (.representative group.representative) Slot.assigned
      have entry : (name,slot) ∈ RawBindingScopeExit.graph (frame record) :=
        List.mem_flatMap.mpr ⟨group,listed,List.mem_map.mpr ⟨name,member,rfl⟩⟩
      have impossible := (List.lookup_eq_none_iff.mp observed) (name,slot) entry
      simp at impossible
    · simp [known]
  | some slot =>
    obtain ⟨earlier,later,packed,_⟩ := List.lookup_eq_some_iff.mp observed
    have found : (name,slot) ∈ RawBindingScopeExit.graph (frame record) :=
      by rw [packed]; simp
    obtain ⟨known,rfl⟩ := graph_entry found
    simp [known]

theorem frame_materializes_exactly (record : Record) (value : Value) :
    RawBindingReadout.materialize (RawBindingScopeExit.graph (frame record)) value =
      RawBindingReadout.materialize (RawBindingReadout.graphOf record.assignments record.equalities) value :=
  RawBindingReadout.materialize_eq_of_lookup (frame_graph_reads record) value

/-- Equal payloads do not determine the class relation. The actual
encoded alias classes, including unvalued aliases, are retained. -/
theorem frame_has_exact_aliases (record : Record) (first second : String) :
    (∃ group ∈ frame record, first ∈ group.members ∧ second ∈ group.members) ↔
      first ∈ support record ∧ second ∈ record.erase.eqClassOrdered first := by
  constructor
  · rintro ⟨group,listed,left,right⟩
    obtain ⟨root,known,rfl⟩ := List.mem_map.mp listed
    refine ⟨support_of_member (root_in_support known) left,?_⟩
    rw [← ordered_eq left]
    exact right
  · rintro ⟨known,right⟩
    let root := record.erase.eqRepresentative first
    refine ⟨classAt record root,List.mem_map.mpr ⟨root,?_ ,rfl⟩,?_⟩
    · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨first,known,rfl⟩)
    · change first ∈ record.erase.eqClassOrdered root ∧ second ∈ record.erase.eqClassOrdered root
      rw [← ordered_eq (leader_mem record first)]
      exact ⟨self_mem record first,right⟩

private def insertUnseen (names : List String) (name : String) : List String :=
  if names.contains name then names else names ++ [name]

private theorem insert_unseen_nodup (names : List String) (name : String) (unique : names.Nodup) :
    (insertUnseen names name).Nodup := by
  unfold insertUnseen
  split
  · exact unique
  · rename_i absent
    exact List.nodup_append'.mpr ⟨unique,List.nodup_singleton _,List.disjoint_left.mpr (by
      intro value left right
      obtain rfl := List.mem_singleton.mp right
      exact absent (List.contains_iff_mem.mpr left))⟩

private theorem eq_order_nodup (record : Record) : record.erase.eqVarsInOrder.Nodup := by
  have fold (edges : List (String × String)) (names : List String) (unique : names.Nodup) :
      (edges.foldl (fun acc pair => insertUnseen (insertUnseen acc pair.1) pair.2) names).Nodup := by
    induction edges generalizing names with
    | nil => exact unique
    | cons first rest ih =>
      exact ih _ (insert_unseen_nodup _ _ (insert_unseen_nodup _ _ unique))
  exact fold record.equalities [] List.nodup_nil

private theorem members_nodup (record : Record) (name : String) :
    (record.erase.eqClassOrdered name).Nodup := by
  unfold Bindings.eqClassOrdered
  generalize found : record.erase.eqVarsInOrder.filter (fun key => (record.erase.eqClass name).contains key) = actual
  cases actual with
  | nil => exact List.nodup_singleton _
  | cons first rest =>
    have distinct := (eq_order_nodup record).filter (fun key => (record.erase.eqClass name).contains key)
    rw [found] at distinct
    exact distinct

private theorem representative_fixed {record : Record} {root : String} (listed : root ∈ representatives record) :
    record.erase.eqRepresentative root = root := by
  obtain ⟨name,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp listed)
  exact leader_idempotent record name

theorem frame_names_nodup (record : Record) : (RawBindingScopeExit.names (frame record)).Nodup := by
  unfold RawBindingScopeExit.names frame
  rw [List.flatMap_map]
  change ((representatives record).flatMap record.erase.eqClassOrdered).Nodup
  refine List.nodup_flatMap.mpr ⟨fun root _ => members_nodup record root,?_⟩
  have unique : (representatives record).Nodup := Mettapedia.Util.LinearHash.eraseDups_nodup _
  apply List.Pairwise.imp_of_mem _ unique
  intro first second firstListed secondListed different
  apply List.disjoint_left.mpr
  intro shared onFirst onSecond
  have equal := (ordered_eq onFirst).trans (ordered_eq onSecond).symm
  have sameRep : record.erase.eqRepresentative first = record.erase.eqRepresentative second := by
    unfold Bindings.eqRepresentative
    rw [← equal]
    have present := self_mem record first
    cases viewed : record.erase.eqClassOrdered first with
    | nil => simp [viewed] at present
    | cons _ _ => rfl
  exact different ((representative_fixed firstListed).symm.trans (sameRep.trans (representative_fixed secondListed)))

#print axioms frame_has_exact_names
#print axioms frame_graph_reads
#print axioms frame_materializes_exactly
#print axioms frame_has_exact_aliases
#print axioms frame_names_nodup

end Mettapedia.Languages.MeTTa.HE.AnnotatedRawFrameReadout
