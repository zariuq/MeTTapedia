module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchPublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleTyping

/-!
# Distinct branching groups coexist with the standard library

The key of a group is recoverable from each emitted record name.
No standard record has such a key. Each group exports a first
vertex, so reusing a key with a different graph still causes a name
collision. Projection specialization is safe for every such group.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open _root_.Lean (Name)
open CanonicalSchedule (Item exports)
open LeanDeclarations.Revised (records)

namespace MutualBranches

def keyOf : Name → Option Nat
  | .num (.num _ key) _ | .str (.num (.num _ key) _) _ => some key
  | _ => none

def event (g : Graph) := Event.family (request g canonical)

def names (g : Graph) := exported g.key g.size

theorem exported_names (g : Graph) (t : Theory) :
    (LeanDeclarations.Revised.records t (event g)).map ConstInfo.name = names g :=
  generated g canonical

theorem included (g : Graph) : vertex g.key 0 ∈ names g := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  exact List.mem_map.mpr ⟨0,List.mem_range.mpr g.positive,rfl⟩

theorem recognized {g : Graph} {n : Name} (hit : n ∈ names g) : keyOf n = some g.key := by
  simp only [names,exported,List.mem_append,List.mem_map,List.mem_flatMap,constructors,List.mem_cons,
    List.mem_nil_iff,or_false] at hit
  rcases hit with (⟨_,_,rfl⟩ | ⟨_,_,rfl | rfl⟩) | ⟨_,_,rfl⟩ <;> rfl

theorem no_key {n : Name} {i : Item} (present : n ∈ exports i) : keyOf n = none := by
  have all : (CanonicalSchedule.catalogue.flatMap exports).all (fun n => (keyOf n).isNone) = true := by
    rfl
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all n
    (List.mem_flatMap.mpr ⟨i,CanonicalSchedule.listed i,present⟩))

theorem separate (g : Graph) (i : Item) : List.Disjoint (names g) (exports i) := by
  intro n left right
  cases (recognized left).symm.trans (no_key right)

theorem disjoint {g h : Graph} : List.Disjoint (names g) (names h) ↔ g.key ≠ h.key := by
  constructor
  · intro split same
    have common := included g
    rw [same] at common
    exact split common (included h)
  · intro diff n left right
    exact diff (Option.some.inj ((recognized left).symm.trans (recognized right)))

theorem projection_check (g : Graph) (t : Theory) :
    ProjectionUniverses.check (LeanDeclarations.Revised.records t (event g)) = true := by
  rw [ProjectionUniverses.check,List.all_eq_true]
  intro c mem
  change c ∈ (request g canonical).records at mem
  rw [Revision.Layout.Request.records,request,Revision.Layout.data,Block.typeInfos] at mem
  rcases List.mem_append.mp mem with base | recursor
  · rcases List.mem_append.mp base with type | ctor
    · obtain ⟨ty,present,rfl⟩ := List.mem_map.mp type
      obtain ⟨_,_,rfl⟩ := member (List.mem_of_mem_take present)
      rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ctor
      rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp recursor
    rfl

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
