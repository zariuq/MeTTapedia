import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation
import Mettapedia.Logic.Relation.BoundedReachability
import Mettapedia.Util.LinearHash

/-!
# Dependency narrowing of raw HE bindings

Narrowing follows variables mentioned in stored payloads, without
resolving those payloads or following a bare alias to every other name.
The finite closure includes absent names reached in the syntax; they
have no binding to copy. Query-variable visits precede dependency-only
visits. The first visited member of each retained class selects its new
representative. Marks and the class's optional value are copied exactly.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingNarrowing

open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Class Frame names graph)
open RawBindingReconciliation (classOf Partition)

def payloadNames (group : Class) : List String :=
  group.payload.elim [] (atomVariables ∘ Value.erase)

def dependencies (frame : Frame) (name : String) : List String :=
  (classOf frame name).elim [] payloadNames

def Depends (frame : Frame) (first second : String) : Prop :=
  second ∈ dependencies frame first

def carrier (frame : Frame) (roots : List String) : Finset String :=
  (roots ++ frame.flatMap payloadNames).toFinset

private theorem dependencies_in_carrier (frame : Frame) (roots : List String) (first second : String)
    (linked : Depends frame first second) : second ∈ carrier frame roots := by
  cases found : classOf frame first with
  | none => simp [Depends,dependencies,found] at linked
  | some group =>
    have present : group ∈ frame := List.mem_of_find?_eq_some found
    simp only [Depends,dependencies,found,Option.elim_some] at linked
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨group,present,linked⟩))

private def next (frame : Frame) (source : String) : Finset String := (dependencies frame source).toFinset

private theorem roots_in_carrier (frame : Frame) (roots : List String) : roots.toFinset ⊆ carrier frame roots := by
  intro key found
  exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp found))

private theorem carrier_closed (frame : Frame) (roots : List String) :
    ∀ key ∈ carrier frame roots, next frame key ⊆ carrier frame roots := by
  intro key _ target found
  exact dependencies_in_carrier frame roots key target (List.mem_toFinset.mp found)

private def namedCarrier (frame : Frame) (roots : List String) : List String :=
  (roots ++ frame.flatMap payloadNames).eraseDups

def reachedNames (frame : Frame) (roots : List String) : List String :=
  Mettapedia.Logic.Relation.saturateNames (dependencies frame) (namedCarrier frame roots).length roots.eraseDups

def closure (frame : Frame) (roots : List String) : Finset String := (reachedNames frame roots).toFinset

private theorem closure_refines (frame : Frame) (roots : List String) :
    closure frame roots = Mettapedia.Logic.Relation.saturate (next frame) (carrier frame roots).card roots.toFinset := by
  have same : (namedCarrier frame roots).toFinset = carrier frame roots := by
    ext name
    simp [namedCarrier,carrier]
  have size := List.toFinset_card_of_nodup (Mettapedia.Util.LinearHash.eraseDups_nodup (roots ++ frame.flatMap payloadNames))
  change (namedCarrier frame roots).toFinset.card = (namedCarrier frame roots).length at size
  rw [same] at size
  have seeds : roots.eraseDups.toFinset = roots.toFinset := by ext name; simp
  simp only [closure,reachedNames,← size,Mettapedia.Logic.Relation.saturateNames_refines _ _ _
    (Mettapedia.Util.LinearHash.eraseDups_nodup roots),seeds]
  rfl

theorem closure_exact (frame : Frame) (roots : List String) (name : String) :
    name ∈ closure frame roots ↔ ∃ root ∈ roots, Relation.ReflTransGen (Depends frame) root name := by
  rw [closure_refines]
  change _ ↔ ∃ root ∈ roots, Relation.ReflTransGen (fun first second => second ∈ dependencies frame first) root name
  simpa only [next,List.mem_toFinset] using
    (Mettapedia.Logic.Relation.mem_saturate_of_carrier_iff (roots_in_carrier frame roots) (carrier_closed frame roots)
      (target := name))

private theorem roots_in_closure (frame : Frame) (roots : List String) (name : String) (inside : name ∈ roots) :
    name ∈ closure frame roots := (closure_exact ..).mpr ⟨name,inside,.refl⟩

/-- The source orders the query-variable pass and the dependency-only
pass separately. Their support is fixed; neither order is sorted here. -/
structure Order (frame : Frame) (roots : List String) where
  requested : List String
  extra : List String
  request_exact : requested.toFinset = roots.toFinset
  extra_exact : extra.toFinset = closure frame roots \ roots.toFinset
  request_unique : requested.Nodup
  extra_unique : extra.Nodup

def Order.visits {frame : Frame} {roots : List String} (order : Order frame roots) : List String :=
  order.requested ++ order.extra

theorem Order.visits_exact {frame : Frame} {roots : List String} (order : Order frame roots) (name : String) :
    name ∈ order.visits ↔ name ∈ closure frame roots := by
  rw [Order.visits,List.mem_append,← List.mem_toFinset,← List.mem_toFinset,order.request_exact,order.extra_exact,Finset.mem_sdiff]
  constructor
  · rintro (requested | extra)
    · exact roots_in_closure frame roots name (List.mem_toFinset.mp requested)
    · exact extra.1
  · intro inside
    by_cases requested : name ∈ roots.toFinset
    · exact .inl requested
    · exact .inr ⟨inside,requested⟩

theorem Order.visits_nodup {frame : Frame} {roots : List String} (order : Order frame roots) : order.visits.Nodup := by
  refine List.nodup_append'.mpr ⟨order.request_unique,order.extra_unique,List.disjoint_left.mpr ?_⟩
  intro name requested extra
  have known := List.mem_toFinset.mpr requested
  have found := List.mem_toFinset.mpr extra
  rw [order.request_exact] at known
  rw [order.extra_exact,Finset.mem_sdiff] at found
  exact found.2 known

/-- One explicit finite traversal, useful for executable instances and
controls. It is not an assertion about the order of another space. -/
def supportOrder (frame : Frame) (roots : List String) : Order frame roots where
  requested := roots.eraseDups
  extra := (reachedNames frame roots).filter fun name => !roots.contains name
  request_exact := by ext name; simp
  extra_exact := by
    ext name
    simp [closure]
  request_unique := Mettapedia.Util.LinearHash.eraseDups_nodup _
  extra_unique := (Mettapedia.Logic.Relation.saturateNames_unique _ _ _
    (Mettapedia.Util.LinearHash.eraseDups_nodup roots)).filter _

private theorem classOf_sound {frame : Frame} {name : String} {group : Class}
    (found : classOf frame name = some group) : group ∈ frame ∧ name ∈ group.members := by
  have selected := List.find?_some (p := fun entry : Class => entry.members.contains name) found
  exact ⟨List.mem_of_find?_eq_some found,List.contains_iff_mem.mp selected⟩

private theorem classOf_complete {frame : Frame} {name : String} {group : Class}
    (unique : (names frame).Nodup) (listed : group ∈ frame) (member : name ∈ group.members) :
    classOf frame name = some group := by
  induction frame with
  | nil => cases listed
  | cons head rest ih =>
    rw [RawBindingScopeExit.names_cons] at unique
    rcases List.mem_cons.mp listed with rfl | later
    · simp [classOf,member]
    · have restName : name ∈ names rest := List.mem_flatMap.mpr ⟨group,later,member⟩
      have outside : name ∉ head.members := fun here => (List.nodup_append.mp unique).2.2 name here name restName rfl
      have tail := ih (List.nodup_append.mp unique).2.1 later
      have off : head.members.contains name = false :=
        Bool.eq_false_of_not_eq_true (fun found => outside (List.contains_iff_mem.mp found))
      simpa only [classOf,List.find?_cons,off] using tail

def retained (visits : List String) (group : Class) : List String := visits.filter group.members.contains

private def copy (frame : Frame) (visits : List String) (name : String) : Option Class := do
  let source ← classOf frame name
  match retained visits source with
  | [] => none
  | first :: rest => if first = name then some ⟨first :: rest,first,source.payload⟩ else none

def project (frame : Frame) (visits : List String) : Frame := visits.filterMap (copy frame visits)

private theorem copy_shape {frame : Frame} {visits : List String} {name : String} {group : Class}
    (copied : copy frame visits name = some group) : ∃ original, classOf frame name = some original ∧
      ∃ rest, retained visits original = name :: rest ∧ group = ⟨name :: rest,name,original.payload⟩ := by
  obtain ⟨original,known,kept⟩ := Option.bind_eq_some_iff.mp copied
  refine ⟨original,known,?_⟩
  cases seen : retained visits original with
  | nil => simp [seen] at kept
  | cons first rest =>
    by_cases starts : first = name
    · subst first
      have same : (⟨name :: rest,name,original.payload⟩ : Class) = group := by simpa [seen] using kept
      exact ⟨rest,rfl,same.symm⟩
    · simp [seen,starts] at kept

theorem projected_class_exact {frame : Frame} (unique : (names frame).Nodup) (visits : List String) (group : Class) :
    group ∈ project frame visits ↔ ∃ original ∈ frame, ∃ first rest,
      retained visits original = first :: rest ∧ group = ⟨first :: rest,first,original.payload⟩ := by
  constructor
  · intro inside
    obtain ⟨name,_,copied⟩ := List.mem_filterMap.mp inside
    obtain ⟨original,known,rest,seen,same⟩ := copy_shape copied
    exact ⟨original,(classOf_sound known).1,name,rest,seen,same⟩
  · rintro ⟨original,listed,first,rest,seen,rfl⟩
    have chosen : first ∈ retained visits original := by rw [seen]; simp
    obtain ⟨visit,member⟩ := List.mem_filter.mp chosen
    have found := classOf_complete unique listed (List.contains_iff_mem.mp member)
    exact List.mem_filterMap.mpr ⟨first,visit,by simp [copy,found,seen]⟩

theorem project_names_exact {frame : Frame} (unique : (names frame).Nodup) (visits : List String) (name : String) :
    name ∈ names (project frame visits) ↔ name ∈ visits ∧ name ∈ names frame := by
  constructor
  · intro inside
    obtain ⟨selected,used,member⟩ := List.mem_flatMap.mp inside
    obtain ⟨original,listed,first,rest,seen,rfl⟩ := (projected_class_exact unique ..).mp used
    change name ∈ first :: rest at member
    rw [← seen] at member
    obtain ⟨visited,declared⟩ := List.mem_filter.mp member
    exact ⟨visited,List.mem_flatMap.mpr ⟨original,listed,List.contains_iff_mem.mp declared⟩⟩
  · rintro ⟨visited,present⟩
    obtain ⟨original,listed,declared⟩ := List.mem_flatMap.mp present
    have kept : name ∈ retained visits original := List.mem_filter.mpr ⟨visited,List.contains_iff_mem.mpr declared⟩
    cases seen : retained visits original with
    | nil => simp [seen] at kept
    | cons first rest =>
      refine List.mem_flatMap.mpr ⟨⟨first :: rest,first,original.payload⟩,
        (projected_class_exact unique ..).mpr ⟨original,listed,first,rest,seen,rfl⟩,?_⟩
      simpa only [seen] using kept

theorem project_preserves_partition {frame : Frame} {visits : List String}
    (partition : Partition frame) (uniqueVisits : visits.Nodup) : Partition (project frame visits) := by
  constructor
  · rw [names,List.nodup_flatMap]
    constructor
    · intro group listed
      obtain ⟨original,_,first,rest,seen,rfl⟩ := (projected_class_exact partition.1 ..).mp listed
      change (first :: rest).Nodup
      rw [← seen]
      exact uniqueVisits.filter original.members.contains
    · change (visits.filterMap (copy frame visits)).Pairwise (fun a b => List.Disjoint a.members b.members)
      refine List.Pairwise.filterMap _ (fun first second apart a left b right => List.disjoint_left.mpr ?_) uniqueVisits
      intro name insideA insideB
      obtain ⟨oldA,knownA,restA,seenA,rfl⟩ := copy_shape left
      obtain ⟨oldB,knownB,restB,seenB,rfl⟩ := copy_shape right
      change name ∈ first :: restA at insideA
      change name ∈ second :: restB at insideB
      rw [← seenA] at insideA
      rw [← seenB] at insideB
      have sameA := classOf_complete partition.1 (classOf_sound knownA).1
        (List.contains_iff_mem.mp (List.mem_filter.mp insideA).2)
      have sameB := classOf_complete partition.1 (classOf_sound knownB).1
        (List.contains_iff_mem.mp (List.mem_filter.mp insideB).2)
      obtain rfl := Option.some.inj (sameA.symm.trans sameB)
      exact apart (List.cons.inj (seenA.symm.trans seenB)).1
  · intro group listed
    obtain ⟨_,_,_,_,_,rfl⟩ := (projected_class_exact partition.1 ..).mp listed
    exact List.mem_cons_self

def narrow {frame : Frame} {roots : List String} (order : Order frame roots) : Frame := project frame order.visits

theorem narrow_preserves_partition {frame : Frame} {roots : List String} (partition : Partition frame)
    (order : Order frame roots) : Partition (narrow order) := project_preserves_partition partition order.visits_nodup

theorem narrow_names_exact {frame : Frame} {roots : List String} (unique : (names frame).Nodup)
    (order : Order frame roots) (name : String) : name ∈ names (narrow order) ↔
      (∃ root ∈ roots, Relation.ReflTransGen (Depends frame) root name) ∧ name ∈ names frame := by
  rw [narrow,project_names_exact unique,order.visits_exact,closure_exact]

namespace Controls

private def target : Class := ⟨["private","q"],"private",some (.expression .held [.symbol "Node",.var "dep"])⟩
private def dependency : Class := ⟨["hidden","dep"],"hidden",some (.expression .active [.symbol "Link",.var "end"])⟩
private def terminal : Class := ⟨["end"],"end",some (.expression .held [.symbol "Leaf"])⟩
private def unrelated : Class := ⟨["unrelated"],"unrelated",some (.symbol "private")⟩
private def input : Frame := [target,dependency,terminal,unrelated]

theorem narrowing_follows_dependencies_and_keeps_original_payloads :
    narrow (supportOrder input ["q"]) =
      [⟨["q"],"q",target.payload⟩,⟨["dep"],"dep",dependency.payload⟩,terminal] := by cbv

private def aliases : Frame := [⟨["hidden","x","y"],"hidden",none⟩]

theorem first_retained_name_not_the_old_representative_is_selected :
    RawBindingReadout.resolve (graph aliases) ⟨[],"y"⟩ = .value (.var "hidden") ∧
    RawBindingReadout.resolve (graph (narrow (supportOrder aliases ["x","y"]))) ⟨[],"y"⟩ = .value (.var "x") ∧
    RawBindingReadout.resolve (graph (narrow (supportOrder aliases ["y","x"]))) ⟨[],"x"⟩ = .value (.var "y") := by cbv

private def cyclic : Frame := [⟨["x"],"x",some (.expression .held [.var "y"])⟩,
  ⟨["y"],"y",some (.expression .active [.var "x"])⟩,unrelated]

theorem a_cyclic_dependency_closes_without_keeping_unrelated_classes :
    (narrow (supportOrder cyclic ["x"])).length = 2 ∧
    RawBindingReadout.resolve (graph (narrow (supportOrder cyclic ["x"]))) ⟨[],"x"⟩ = .cycle := by cbv

#print axioms narrowing_follows_dependencies_and_keeps_original_payloads
#print axioms first_retained_name_not_the_old_representative_is_selected
#print axioms a_cyclic_dependency_closes_without_keeping_unrelated_classes

end Controls

#print axioms closure_exact
#print axioms Order.visits_exact
#print axioms Order.visits_nodup
#print axioms projected_class_exact
#print axioms narrow_preserves_partition
#print axioms narrow_names_exact

end Mettapedia.Languages.MeTTa.HE.RawBindingNarrowing
