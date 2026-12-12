module

public import Mettapedia.Languages.MeTTa.HE.RawBindingSupportRenaming
public import Mettapedia.Logic.Relation.BoundedReachabilityRenaming
public import Mettapedia.Algebra.OccurrenceIdentity
import all Mettapedia.Languages.MeTTa.HE.RawBindingNarrowing
import all Mettapedia.Languages.MeTTa.HE.RawBindingSupportRenaming

/-!
# Transport of the actual narrowing visit order

Narrowing selects the first retained member of each class as its
representative. Its law needs the ordered visits, not just their
set. The finite support order provides a concrete instance.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingNarrowing

open RawBindingScopeExit (Class Frame renameFrame contains_renamed)
open RawBindingReconciliation (classOf classOf_renamed classSupport frameSupport)
open Mettapedia.Algebra.OccurrenceIdentity (eraseDups_map_injective)
open Mettapedia.Logic.Relation (saturateNames_map)
open RawBindingReconciliation (payloadNames_renamed)

theorem dependencies_renamed (p : Equiv.Perm String) (frame : Frame) (name : String) :
    dependencies (renameFrame p frame) (p name) = (dependencies frame name).map p := by
  rw [dependencies, classOf_renamed, dependencies]
  cases classOf frame name <;> simp only [Option.map_none, Option.map_some, Option.elim_none, Option.elim_some,
    List.map_nil, payloadNames_renamed]

private theorem carrierWord_renamed (p : Equiv.Perm String) (frame : Frame) (roots : List String) :
    namedCarrier (renameFrame p frame) (roots.map p) = (namedCarrier frame roots).map p := by
  have moved : (renameFrame p frame).flatMap payloadNames = (frame.flatMap payloadNames).map p := by
    simp only [renameFrame, List.flatMap_map, List.map_flatMap, payloadNames_renamed]
  rw [namedCarrier, namedCarrier, moved, ← List.map_append, eraseDups_map_injective p p.injective]

theorem reachedNames_renamed (p : Equiv.Perm String) (frame : Frame) (roots : List String) :
    reachedNames (renameFrame p frame) (roots.map p) = (reachedNames frame roots).map p := by
  rw [reachedNames, reachedNames, carrierWord_renamed, List.length_map, eraseDups_map_injective p p.injective]
  exact saturateNames_map p.injective (dependencies_renamed p frame) _ _

theorem supportOrder_visits_renamed (p : Equiv.Perm String) (frame : Frame) (roots : List String) :
    (supportOrder (renameFrame p frame) (roots.map p)).visits = (supportOrder frame roots).visits.map p := by
  simp only [Order.visits, supportOrder, List.map_append, eraseDups_map_injective p p.injective,
    reachedNames_renamed, List.filter_map, Function.comp_def, contains_renamed]

private theorem retained_renamed (p : Equiv.Perm String) (visits : List String) (group : Class) :
    retained (visits.map p) (group.rename p) = (retained visits group).map p := by
  change (visits.map p).filter ((group.members.map p).contains) = (visits.filter group.members.contains).map p
  simp only [List.filter_map, Function.comp_def, contains_renamed]

private theorem copy_renamed (p : Equiv.Perm String) (frame : Frame) (visits : List String) (name : String) :
    copy (renameFrame p frame) (visits.map p) (p name) = (copy frame visits name).map (Class.rename p) := by
  simp only [copy, classOf_renamed]
  cases classOf frame name with
  | none => rfl
  | some group =>
    simp only [Option.map_some]
    change (match retained (visits.map p) (group.rename p) with
      | [] => none
      | first :: rest => if first = p name then some (Class.mk (first :: rest) first (group.rename p).payload)
        else none) =
      (match retained visits group with
      | [] => none
      | first :: rest => if first = name then some (Class.mk (first :: rest) first group.payload)
        else none).map (Class.rename p)
    rw [retained_renamed]
    cases retained visits group with
    | nil => rfl
    | cons first rest =>
      simp only [List.map_cons, p.injective.eq_iff]
      split <;> rfl

theorem project_renamed (p : Equiv.Perm String) (frame : Frame) (visits : List String) :
    project (renameFrame p frame) (visits.map p) = renameFrame p (project frame visits) := by
  change (visits.map p).filterMap (copy (renameFrame p frame) (visits.map p)) =
    (visits.filterMap (copy frame visits)).map (Class.rename p)
  simp only [List.filterMap_map, List.map_filterMap, Function.comp_def, copy_renamed]

theorem narrow_renamed (p : Equiv.Perm String) {frame : Frame} {roots : List String}
    (before : Order frame roots) (after : Order (renameFrame p frame) (roots.map p))
    (visits : after.visits = before.visits.map p) : narrow after = renameFrame p (narrow before) := by
  rw [narrow, narrow, visits, project_renamed]

/-- New representatives come from the retained members, and values
are copied unchanged. Hence narrowing uses no new coordinate. -/
theorem project_support (frame : Frame) (visits : List String) :
    frameSupport (project frame visits) ⊆ frameSupport frame := by
  intro name member
  obtain ⟨group,shown,mentioned⟩ := List.mem_flatMap.mp member
  obtain ⟨key,_,copied⟩ := List.mem_filterMap.mp shown
  obtain ⟨original,found,rest,keep,rfl⟩ := copy_shape copied
  refine List.mem_flatMap.mpr ⟨original,(classOf_sound found).1,?_⟩
  have fromClass (known : name ∈ key :: rest) : name ∈ original.members := by
    rw [← keep] at known
    exact List.contains_iff_mem.mp (List.mem_filter.mp known).2
  rcases List.mem_append.mp mentioned with aliases | rootOrValue
  · exact List.mem_append_left _ (fromClass aliases)
  · rcases List.mem_cons.mp rootOrValue with root | payload
    · exact List.mem_append_left _ (fromClass (List.mem_cons.mpr (.inl root)))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ payload)

#print axioms supportOrder_visits_renamed
#print axioms narrow_renamed
#print axioms project_support

end Mettapedia.Languages.MeTTa.HE.RawBindingNarrowing
