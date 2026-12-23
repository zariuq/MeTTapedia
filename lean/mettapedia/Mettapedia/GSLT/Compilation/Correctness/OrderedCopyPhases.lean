module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopySequence

/-!
# A phase that can consume a source premise repeatedly

Multiplicity applies to whole premises. A phase with several copies
reuses the same child witness and the same assignments in every copy.
A quantified premise includes all members at their given positions.
The receiving matcher still checks each copy in its new local frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Copying.Order (Counts once)

structure Phase where
  image : Image
  copies : Nat → Counts

namespace Phase

def fromLayout (d : Layout) : Phase := ⟨d.image,fun i => Order.count (d.keep i)⟩
def comp (d e : Phase) : Phase :=
  ⟨d.image.comp e.image,fun i => Order.comp (d.copies i) (e.copies (d.image.plan.site i))⟩

variable (d e : Phase)

mutual
def tree : Witness → Witness
  | .rule i bs ws => .rule (d.image.plan.site i) (Expansion.values d.image.plan.term bs)
      (trees (d.copies i) 0 ws)
  | .base z => .base (Expansion.values d.image.plan.term z)
  | .premiseStep w y ms z => .premiseStep (tree w) (d.image.plan.term y)
      (Expansion.values d.image.plan.term ms) (Expansion.values d.image.plan.term z)
  | .forAll ws => .forAll (trees once 0 ws)

def trees (k : Counts) : Nat → List Witness → List Witness
  | _,[] => []
  | j,w :: ws => List.replicate (k j) (tree w) ++ trees k (j+1) ws
end

def send (c : Call) : Call :=
  ⟨c.depth,d.image.plan.term c.start,d.tree c.proof,d.image.plan.term c.finish⟩

def mark : Mark → Mark
  | .step c => .step (d.send c)
  | m => d.image.mark m

def deliver (i : Nat) (xs : List (List Mark)) :=
  Order.expand (d.copies i) (List.map d.mark) 0 xs

def positions (i length : Nat) :=
  Order.expand (d.copies i) id 0 (List.range length)

theorem origin {i length n m : Nat} :
    (d.positions i length)[m]? = some n ↔ n < length ∧ Order.Origin (d.copies i) n m := by
  constructor
  · intro hit
    obtain ⟨j,x,atJ,h,rfl⟩ := Order.origin _ _ hit
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp atJ
    rw [List.getElem_range] at e
    subst x
    exact ⟨by simpa using lt,h⟩
  · rintro ⟨lt,h⟩
    exact Order.index _ id (by simp [lt]) h

theorem trees_expand (k : Counts) (j : Nat) (ws : List Witness) :
    d.trees k j ws = Order.expand k d.tree j ws := by
  induction ws generalizing j with
  | nil => rfl
  | cons w ws ih => rw [trees,Order.expand,ih]

theorem trees_rep (k : Counts) (x : Witness) (xs : List Witness) (j n : Nat) :
    d.trees k j (List.replicate n x ++ xs) =
      List.replicate (Order.span k j n) (d.tree x) ++ d.trees k (j+n) xs := by
  rw [trees_expand,trees_expand,Order.repeated]

mutual
theorem tree_comp : ∀ w, (d.comp e).tree w = e.tree (d.tree w)
  | .rule i bs ws => by
    simp only [tree,comp,Image.comp,Plan.values_comp]
    exact congrArg (Witness.rule _ _)
      (trees_comp (d.copies i) (e.copies (d.image.plan.site i)) 0 ws)
  | .forAll ws => by
    simp only [tree]
    have eq := trees_comp once once 0 ws
    rw [Order.comp_once] at eq
    exact congrArg Witness.forAll eq
  | .base .. => by simp only [tree,comp,Image.comp,Plan.values_comp]
  | .premiseStep w .. => by
    simp only [tree,tree_comp,show (d.comp e).image = d.image.comp e.image from rfl,
      Image.comp,Plan.values_comp]
    rfl

theorem trees_comp : ∀ (k l : Counts) j ws,
    (d.comp e).trees (Order.comp k l) j ws = e.trees l (Order.rank k j) (d.trees k j ws)
  | _,_,_,[] => rfl
  | k,l,j,w :: ws => by
    rw [trees,trees,tree_comp,trees_comp,trees_rep,Order.rank];rfl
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
  exact Order.expand_comp (d.copies i) (e.copies (d.image.plan.site i))
    (List.map d.mark) (List.map e.mark) 0 xs

theorem calls_map (xs : List Mark) :
    calls (xs.map d.mark) = (calls xs).map d.send := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    unfold calls at *
    cases m <;> simp [mark,Image.mark,Mark.step?,ih,List.filterMap_cons]

theorem call_in {i : Nat} {xs : List (List Mark)} {c : Call} :
    c ∈ calls (d.deliver i xs).flatten ↔
      ∃ (n : Nat), ∃ ms, xs[n]? = some ms ∧ 0 < d.copies i n ∧
        ∃ a ∈ calls ms, d.send a = c := by
  rw [calls_flatten,List.mem_flatMap]
  constructor
  · rintro ⟨ys,hit,mem⟩
    obtain ⟨n,ms,atN,yes,rfl⟩ := (Order.mem _ _).mp hit
    rw [calls_map] at mem
    exact ⟨n,ms,atN,yes,List.mem_map.mp mem⟩
  · rintro ⟨n,ms,atN,yes,mem⟩
    exact ⟨_,(Order.mem _ _).mpr ⟨n,ms,atN,yes,rfl⟩,by rw [calls_map];exact List.mem_map.mpr mem⟩

#print axioms origin
#print axioms send_comp
#print axioms deliver_comp

end Phase
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying
