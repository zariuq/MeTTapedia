module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyComposition

/-!
# Conservative embedding of selective schedules

A retained premise is used once, a dropped one zero times. Under this
embedding both checkers have the same acceptance result on all native
proofs. Composition agrees on the nose.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

namespace Phase

variable (d : Layout)

mutual
theorem layout_tree : ∀ w, (fromLayout d).tree w = d.tree w
  | .rule i bs ws => by
    rw [tree,Layout.tree]
    exact congrArg (Witness.rule _ _) (layout_trees (d.keep i) 0 ws)
  | .forAll ws => by
    rw [tree,Layout.tree]
    exact congrArg Witness.forAll (layout_trees (fun _ => true) 0 ws)
  | .base .. => rfl
  | .premiseStep .. => by rw [tree,Layout.tree,layout_tree];rfl

theorem layout_trees : ∀ (k : Nat → Bool) j ws,
    (fromLayout d).trees (Order.count k) j ws = d.trees k j ws
  | _,_,[] => rfl
  | k,j,w :: ws => by
    rw [trees,Layout.trees,layout_trees,layout_tree,Order.count]
    split <;> rfl
end

theorem layout_send (c : Call) : (fromLayout d).send c = d.send c := by
  rw [send,layout_tree];rfl

theorem layout_mark (m : Mark) : (fromLayout d).mark m = d.mark m := by
  cases m <;> try rfl
  rw [mark,layout_send];rfl

theorem layout_deliver (i : Nat) (xs : List (List Mark)) :
    (fromLayout d).deliver i xs = d.deliver i xs := by
  rw [deliver,funext (layout_mark d)]
  exact Order.expand_count _ _ _ _

theorem layout_used (i n : Nat) :
    0 < (fromLayout d).copies i n ↔ d.keep i n := by
  cases h : d.keep i n <;> simp [fromLayout,Order.count,h]

theorem layout_rank (k : Nat → Bool) (n : Nat) :
    Order.rank (Order.count k) n = Layout.rank k n := by
  induction n <;> simp [Order.rank,Layout.rank,Order.count, *]

theorem layout_comp (e : Layout) :
    fromLayout (d.comp e) = (fromLayout d).comp (fromLayout e) := by
  refine congrArg (Phase.mk (d.image.comp e.image)) ?_
  funext i j
  change Order.count (Layout.both (d.keep i) (e.keep (d.image.plan.site i))) j =
    Order.comp (Order.count (d.keep i)) (Order.count (e.keep (d.image.plan.site i))) j
  rw [Order.comp,Order.span,layout_rank (d.keep i) j]
  by_cases h : d.keep i j
  · have one : Order.count (d.keep i) j = 1 := by simp [Order.count,h]
    rw [one,Order.rank]
    simp [Order.count,Layout.both,h]
  · have zero : Order.count (d.keep i) j = 0 := by simp [Order.count,h]
    rw [zero]
    simp [Order.count,Layout.both,h]

end Phase

namespace Interpretation

def ofSchedule (r : Schedule) : Interpretation :=
  ⟨r.term,r.natural,r.phases.map Phase.fromLayout⟩

theorem of_comp (r s : Schedule) :
    ofSchedule (r.comp s) = (ofSchedule r).comp (ofSchedule s) := by
  simp only [ofSchedule,Schedule.comp,Schedule.extend,comp,List.map_flatMap,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro d _
  simp [List.map_map,Function.comp_def,Phase.layout_comp]

theorem of_slot (r : Schedule) (i n : Nat) :
    (ofSchedule r).slot i n = ofSchedule (r.slot i n) := by
  simp [ofSchedule,slot,Schedule.slot,List.filter_map,Function.comp_def,Phase.layout_used]

theorem of_steps (r : Schedule) (a : Call) :
    (ofSchedule r).steps a = r.steps a := by
  simp [ofSchedule,steps,Schedule.steps,List.map_map,Function.comp_def,Phase.layout_send]

theorem of_fits (r : Schedule) (a : Call) :
    (ofSchedule r).Fits a ↔ r.Fits a := by
  rw [Fits,of_steps];rfl

variable {v : View} {E F : RelationEnv} {L K : LanguageDef.Source} {a : Call} {r : Schedule}

theorem of_sends (h : Schedule.Sends v E L F K r a) : Sends v (ofSchedule r) E L F K a := by
  induction h with
  | @node r c i xs seen sent fit total _ ih =>
    refine .node seen ?_ ((of_fits _ _).mpr fit) ?_ ?_
    · intro d part
      obtain ⟨f,mem,rfl⟩ := List.mem_map.mp part
      rw [Phase.layout_send,Phase.layout_deliver]
      exact sent f mem
    · intro n ms atN
      obtain ⟨d,mem,used⟩ := total _ _ atN
      exact ⟨_,List.mem_map_of_mem mem,(Phase.layout_used _ _ _).mpr used⟩
    · intro n ms atN d mem
      rw [of_slot]
      exact ih n ms atN d mem

theorem back {s : Interpretation} (h : Sends v s E L F K a) (eq : s = ofSchedule r) :
    Schedule.Sends v E L F K r a := by
  obtain ⟨path,images⟩ := h
  induction path generalizing r with
  | @node s c i xs seen fit total _ ih =>
    subst s
    refine .node seen ?_ ((of_fits _ _).mp fit) ?_ ?_
    · intro d part
      have moved := (images (Phase.fromLayout d) (List.mem_map_of_mem part)).received seen
      rw [Phase.layout_send,Phase.layout_deliver] at moved
      exact moved
    · intro n ms atN
      obtain ⟨d,part,yes⟩ := total _ _ atN
      obtain ⟨f,mem,rfl⟩ := List.mem_map.mp part
      exact ⟨_,mem,(Phase.layout_used _ _ _).mp yes⟩
    · intro n ms atN d mem
      refine ih n ms atN d mem (of_slot r i n) ?_
      intro f part
      obtain ⟨hf,yes⟩ := mem_slot.mp part
      exact (images _ hf).child seen atN yes mem

theorem of_accepts :
    accepts v (ofSchedule r) E L F K a = Schedule.accepts v r E L F K a := by
  rw [Bool.eq_iff_iff,accepts_iff,Schedule.accepts_iff]
  exact ⟨fun h => back h rfl,of_sends⟩

theorem identity_iff :
    accepts v identity E L E L a ↔ checkStep E L a.start a.proof = some a.finish := by
  change accepts v (ofSchedule (Route.via .identity).schedule) E L E L a ↔ _
  rw [of_accepts,Route.schedule_accepts,Route.accepts_iff,Route.via_iff,← Native.accepts_iff]
  exact Native.identity_iff _ _ _ _

#print axioms of_comp
#print axioms of_accepts
#print axioms identity_iff

end Interpretation
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying
