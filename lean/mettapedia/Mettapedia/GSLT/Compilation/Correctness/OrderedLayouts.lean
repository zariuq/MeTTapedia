module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSelection

/-!
# Rule images consuming a subsequence of source premises

A commitment can use any ordered subsequence of the original rule's
premises. Quantified bodies always transport the complete collection,
including every repeated occurrence. A recursive call can in turn use
a different subsequence at its own rule. The target proof is computed
from the actual source tree, before testing it against the receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

structure Layout where
  image : Image
  keep : Nat → Nat → Bool

namespace Layout

def full (f : Image) : Layout := ⟨f,fun _ _ => true⟩
def comp (d e : Layout) : Layout :=
  ⟨d.image.comp e.image, fun i => both (d.keep i) (e.keep (d.image.plan.site i))⟩

variable (d e : Layout)

mutual
def tree : Witness → Witness
  | .rule i bs ws => .rule (d.image.plan.site i) (Expansion.values d.image.plan.term bs)
      (trees (d.keep i) 0 ws)
  | .premiseStep w y ms z => .premiseStep (tree w) (d.image.plan.term y)
      (Expansion.values d.image.plan.term ms) (Expansion.values d.image.plan.term z)
  | .base z => .base (Expansion.values d.image.plan.term z)
  | .forAll ws => .forAll (trees (fun _ => true) 0 ws)

def trees (k : Nat → Bool) : Nat → List Witness → List Witness
  | _,[] => []
  | j,w :: ws => if k j then tree w :: trees k (j+1) ws else trees k (j+1) ws
end

def send (c : Call) : Call :=
  ⟨c.depth,d.image.plan.term c.start,d.tree c.proof,d.image.plan.term c.finish⟩

def mark : Mark → Mark
  | .step c => .step (d.send c)
  | m => d.image.mark m

def deliver (i : Nat) (xs : List (List Mark)) :=
  select (d.keep i) (List.map d.mark) 0 xs

mutual
theorem tree_comp : ∀ w, (d.comp e).tree w = e.tree (d.tree w)
  | .rule i bs ws => by
    simp only [tree,comp,Image.comp,Plan.values_comp]
    exact congrArg (Witness.rule _ _) (trees_comp (d.keep i) (e.keep (d.image.plan.site i)) 0 ws)
  | .forAll ws => by
    simp only [tree]
    exact congrArg Witness.forAll (trees_comp (fun _ => true) (fun _ => true) 0 ws)
  | .base .. => by simp only [tree,comp,Image.comp,Plan.values_comp]
  | .premiseStep w .. => by
    simp only [tree,tree_comp,show (d.comp e).image = d.image.comp e.image from rfl,
      Image.comp,Plan.values_comp]
    rfl

theorem trees_comp : ∀ (k l : Nat → Bool) j ws,
    (d.comp e).trees (both k l) j ws = e.trees l (rank k j) (d.trees k j ws)
  | _,_,_,[] => rfl
  | k,l,j,w :: ws => by
    rw [trees,trees,tree_comp,trees_comp,rank,both]
    by_cases h : k j <;> simp [h,trees]
end

theorem send_comp (c : Call) : (d.comp e).send c = e.send (d.send c) := by
  simp only [send,tree_comp]
  rfl

theorem mark_comp (m : Mark) : (d.comp e).mark m = e.mark (d.mark m) := by
  have h := d.image.mark_comp e.image m
  cases m with
  | step => rw [mark,mark,mark,send_comp]
  | _ => exact h

theorem deliver_comp (i : Nat) (xs : List (List Mark)) :
    (d.comp e).deliver i xs = e.deliver (d.image.plan.site i) (d.deliver i xs) := by
  have eq : List.map (d.comp e).mark = List.map e.mark ∘ List.map d.mark := by
    funext ms
    rw [Function.comp_apply,List.map_map]
    exact congrArg (fun h => ms.map h) (funext (mark_comp d e))
  rw [deliver,eq]
  exact select_comp (d.keep i) (e.keep (d.image.plan.site i)) (List.map d.mark) (List.map e.mark) 0 xs

theorem calls_map (xs : List Mark) :
    calls (xs.map d.mark) = (calls xs).map d.send := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    unfold calls at *
    cases m <;> simp [mark,Image.mark,Mark.step?,ih,List.filterMap_cons]

theorem call_in {i : Nat} {xs : List (List Mark)} {c : Call} :
    c ∈ calls (d.deliver i xs).flatten ↔
      ∃ (n : Nat), ∃ ms, xs[n]? = some ms ∧ d.keep i n ∧
        ∃ a ∈ calls ms, d.send a = c := by
  rw [calls_flatten,List.mem_flatMap]
  constructor
  · rintro ⟨ys,hit,mem⟩
    obtain ⟨n,ms,atN,yes,rfl⟩ := (select_iff _ _).mp hit
    rw [calls_map] at mem
    exact ⟨n,ms,atN,yes,List.mem_map.mp mem⟩
  · rintro ⟨n,ms,atN,yes,mem⟩
    exact ⟨_,(select_iff _ _).mpr ⟨n,ms,atN,yes,rfl⟩,by rw [calls_map];exact List.mem_map.mpr mem⟩

variable (f : Image)
mutual
theorem full_tree : ∀ w, (full f).tree w = f.plan.proof w
  | .rule .. => by rw [tree,Plan.proof]; exact congrArg _ (full_trees 0 _)
  | .forAll .. => by rw [tree,Plan.proof]; exact congrArg _ (full_trees 0 _)
  | .base .. => rfl
  | .premiseStep .. => by rw [tree,Plan.proof,full_tree];rfl

theorem full_trees : ∀ j ws, (full f).trees (fun _ => true) j ws = f.plan.proofs ws
  | _,[] => rfl
  | j,w :: ws => by simp only [trees,Plan.proofs,↓reduceIte,full_tree,full_trees]
end

theorem full_send (c : Call) : (full f).send c = f.plan.send c := by
  rw [send,full_tree];rfl

theorem full_mark (m : Mark) : (full f).mark m = f.mark m := by
  cases m <;> try rfl
  rw [mark,full_send];rfl

theorem full_deliver (i : Nat) (xs : List (List Mark)) :
    (full f).deliver i xs = xs.map (List.map f.mark) := by
  rw [deliver,funext (full_mark f)]
  exact select_all _ _ _

#print axioms send_comp
#print axioms deliver_comp
#print axioms call_in
#print axioms full_send

end Layout
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
