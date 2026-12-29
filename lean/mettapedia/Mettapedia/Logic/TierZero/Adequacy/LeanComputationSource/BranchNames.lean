module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchDeclarations

/-!
# Names of all records emitted by a branching group

Each vertex contributes one public type, two constructors and a
recursor. Their names are disjoint across roles and vertices. No
reserved name is used. Neither the edge lists nor the proposed
field levels influence the public address space.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision.BlockNames (entries types ctors)
open Lean4Lean (recName)
open _root_.Lean (Name)

namespace MutualBranches

def constructors (key i : Nat) : List Name := [leafName key i,branchName key i]

def exported (key size : Nat) :=
  let ids := List.range size
  ids.map (vertex key) ++ ids.flatMap (constructors key) ++ ids.map (fun i => recName (vertex key i))

theorem tags (g : Graph) (levels : Levels) :
    (group g levels).types.zipIdx = (List.range g.size).map (fun i => (family g levels i,i)) := by
  apply List.ext_getElem
  · simp [group]
  · intro i h k; simp [group]

theorem table (g : Graph) (levels : Levels) :
    (group g levels).ctors.map (fun p => p.2.name) = (List.range g.size).flatMap (constructors g.key) := by
  rw [InductDecl.ctors,tags,List.flatMap_map,List.map_flatMap]
  rfl

theorem recursors (g : Graph) (levels : Levels) :
    (List.range (group g levels).ntypes).map (group g levels).recNameOf =
      (List.range g.size).map (fun i => recName (vertex g.key i)) := by
  rw [count]
  apply List.map_congr_left
  intro i m
  have inside := List.mem_range.mp m
  rw [InductDecl.recNameOf,public_only,count,ite_eq_left inside,(formers levels inside).1]

theorem generated (g : Graph) (levels : Levels) :
    (request g levels).records.map ConstInfo.name = exported g.key g.size := by
  rw [← FamilyReading.record_names (r := request g levels) (a := options) (public_only g levels) rfl rfl]
  change Revision.BlockNames.names (group g levels) = _
  simp only [Revision.BlockNames.names,entries,List.map_append,List.map_map,Function.comp_def,types,ctors]
  rw [table,recursors]
  unfold exported
  change ((List.range g.size).map (family g levels)).map InductiveType.name ++ _ ++ _ = _
  rw [List.map_map]; rfl

theorem apart (key : Nat) {i j : Nat} (ne : i ≠ j) : List.Disjoint (constructors key i) (constructors key j) := by
  intro name left right
  simp only [constructors,List.mem_cons,List.mem_nil_iff,or_false] at left right
  rcases left with rfl | rfl <;> simp [leafName,branchName,vertex,ne] at right

theorem distinct (key size : Nat) : (exported key size).Nodup := by
  have ids := List.nodup_range (n := size)
  have originals : Function.Injective (vertex key) := fun _ _ h => (Name.num.inj h).2
  have callers : Function.Injective (fun i => recName (vertex key i)) :=
    fun _ _ h => originals (Name.str.inj h).1
  unfold exported
  dsimp only
  rw [List.nodup_append,List.nodup_append]
  refine ⟨⟨ids.map originals,?_,?_⟩,ids.map callers,?_⟩
  · exact List.nodup_flatMap.mpr ⟨fun i _ => by simp [constructors,leafName,branchName],
      ids.imp (fun ne => apart key ne)⟩
  · intro a h b k
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp k
    simp [constructors] at mem
    rcases mem with rfl | rfl <;> nofun
  · intro a h b k
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
    rcases List.mem_append.mp h with ordinary | field
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ordinary; nofun
    · obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp field
      simp [constructors] at mem
      rcases mem with rfl | rfl <;> simp [leafName,branchName,recName]

theorem unreserved (key size : Nat) : ∀ n ∈ exported key size, isQuotFamily n = false := by
  intro name found
  simp only [exported,List.mem_append,List.mem_map,List.mem_flatMap,constructors,List.mem_cons,
    List.mem_nil_iff,or_false] at found
  rcases found with (⟨i,_,rfl⟩ | ⟨i,_,rfl | rfl⟩) | ⟨i,_,rfl⟩ <;>
    simp [isQuotFamily,quotName,quotMkName,quotLiftName,quotIndName,vertex,leafName,branchName,recName]

theorem records (g : Graph) (levels : Levels) :
    FamilyAdmission.Records .empty (request g levels) options (List.replicate (g.size-1) options) := by
  refine ⟨rfl,?_,rfl,rfl,fun _ _ => rfl,?_,?_⟩
  · change some (List.replicate g.size options) = _
    rw [← List.replicate_succ,Nat.sub_add_cancel g.positive]
  · rw [generated]; exact distinct g.key g.size
  · intro ci mem
    exact unreserved g.key g.size _ (by rw [← generated g levels]; exact List.mem_map_of_mem mem)

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
