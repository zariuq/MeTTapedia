module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionGradeKeys
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveWeightedSchedules

/-!
# Snapshot reads for a move between two slotted collections

An addressed move selects one source slot and an insertion gap.
Only the surviving suffixes change coordinates. Copying their
weights reads the entry, not any of the assignment destinations.
The same query works for a bag in its selected representative
and for a sequence. Its bounds and separation come from the
independently selected and authorized physical move.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SlotMoves

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.Machines.ReadOnlyQuery (run bind map run_bind run_map Reads)
open Publication (Address)
open GradeKey (slot)

def copy {Cell K : Type} : List (Cell × Cell) →
    Mettapedia.Machines.ReadOnlyQuery.Program Cell K (Assignments Cell K)
  | [] => .pure []
  | (src,dst)::tail => .read src fun v => map ((dst,v)::·) (copy tail)

private theorem copy_exact {Cell K : Type} (get : Cell → K) (routes : List (Cell × Cell)) :
    run get (copy routes) =
      ⟨routes.map (fun p => (p.2,get p.1)),routes.map (fun p => (p.1,get p.1))⟩ := by
  induction routes with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨src,dst⟩ := a
    simp [copy,run,run_map,ih]

structure Plan where
  src : Address Nat
  dst : Address Nat
  spent : Nat
  gap : Nat
  sourceSize : Nat
  targetSize : Nat

def Plan.down (p : Plan) : List (GradeKey × GradeKey) :=
  (List.range' p.spent (p.sourceSize - (p.spent+1))).map
    (fun j => (slot p.src (j+1),slot p.src j))

def Plan.up (p : Plan) : List (GradeKey × GradeKey) :=
  (List.range' (p.gap+1) (p.targetSize - p.gap)).map
    (fun j => (slot p.dst (j-1),slot p.dst j))

def Plan.sourceWrites {K : Type} [Zero K] (p : Plan) (get : GradeKey → K) : Assignments GradeKey K :=
  (slot p.src (p.sourceSize-1),0) :: p.down.map (fun x => (x.2,get x.1))

def Plan.targetWrites {K : Type} (p : Plan) (get : GradeKey → K) (v : K) : Assignments GradeKey K :=
  (slot p.dst p.gap,v) :: p.up.map (fun x => (x.2,get x.1))

def Plan.writes {K : Type} [Semiring K] (p : Plan) (get : GradeKey → K) (coefficient : K) :
    Assignments GradeKey K :=
  p.sourceWrites get ++ p.targetWrites get (coefficient * get (slot p.src p.spent))

/-- Reindex with an independently known incoming weight. -/
def Plan.withCredit {K : Type} [Zero K] (p : Plan) (credit : K) : Query GradeKey K :=
  bind (copy p.down) fun down =>
    map (fun up => some ((slot p.src (p.sourceSize-1),0) :: down ++
      (slot p.dst p.gap,credit) :: up)) (copy p.up)

def Plan.query {K : Type} [Semiring K] (p : Plan) (coefficient : K) : Query GradeKey K :=
  .read (slot p.src p.spent) fun selected => p.withCredit (coefficient * selected)

def Plan.reads {K : Type} (p : Plan) (get : GradeKey → K) : Reads GradeKey K :=
  (slot p.src p.spent,get (slot p.src p.spent)) ::
    (p.down ++ p.up).map (fun x => (x.1,get x.1))

theorem Plan.withCredit_exact {K : Type} [Zero K] (p : Plan) (get : GradeKey → K) (credit : K) :
    run get (p.withCredit credit) =
      ⟨some (p.sourceWrites get ++ p.targetWrites get credit),
        (p.down ++ p.up).map (fun x => (x.1,get x.1))⟩ := by
  simp [Plan.withCredit,Plan.sourceWrites,Plan.targetWrites,run_bind,run_map,copy_exact]

theorem Plan.query_exact {K : Type} [Semiring K] (p : Plan) (get : GradeKey → K) (coefficient : K) :
    run get (p.query coefficient) = ⟨some (p.writes get coefficient),p.reads get⟩ := by
  simp [Plan.query,Plan.writes,Plan.reads,run,Plan.withCredit_exact]

/-- Number of weight probes, not a bound on hashing, comparisons or work
to publish the physical move. Neither unchanged prefix is scanned. -/
theorem Plan.read_count {K : Type} [Semiring K] (p : Plan) (get : GradeKey → K) (coefficient : K) :
    (run get (p.query coefficient)).reads.length =
      1 + (p.sourceSize - (p.spent+1)) + (p.targetSize - p.gap) := by
  rw [p.query_exact]
  simp [Plan.reads,Plan.down,Plan.up]
  omega

variable {K : Type}

private theorem leftKeys [Zero K] (p : Plan) (get : GradeKey → K) (k : GradeKey)
    (bound : p.spent < p.sourceSize) :
    k ∈ (p.sourceWrites get).map Prod.fst ↔
      ∃ j, k = slot p.src j ∧ p.spent ≤ j ∧ j < p.sourceSize := by
  simp only [Plan.sourceWrites,Plan.down,List.map_cons,List.map_map,Function.comp_def,List.mem_cons,
    List.mem_map,List.mem_range'_1]
  constructor
  · intro member
    rcases member with head | ⟨j,h,e⟩
    · exact ⟨_,head,by omega,by omega⟩
    · exact ⟨j,e.symm,h.1,by omega⟩
  · rintro ⟨j,rfl,lo,hi⟩
    by_cases last : j = p.sourceSize-1
    · exact .inl (congrArg (slot p.src) last)
    · exact .inr ⟨j,⟨lo,by omega⟩,rfl⟩

private theorem rightKeys (p : Plan) (get : GradeKey → K) (v : K) (k : GradeKey)
    (bound : p.gap ≤ p.targetSize) :
    k ∈ (p.targetWrites get v).map Prod.fst ↔
      ∃ j, k = slot p.dst j ∧ p.gap ≤ j ∧ j ≤ p.targetSize := by
  simp only [Plan.targetWrites,Plan.up,List.map_cons,List.map_map,Function.comp_def,List.mem_cons,
    List.mem_map,List.mem_range'_1]
  constructor
  · intro member
    rcases member with head | ⟨j,h,e⟩
    · exact ⟨_,head,Nat.le_refl _,bound⟩
    · exact ⟨j,e.symm,by omega,by omega⟩
  · rintro ⟨j,rfl,lo,hi⟩
    by_cases first : j = p.gap
    · exact .inl (congrArg (slot p.dst) first)
    · exact .inr ⟨j,⟨by omega,by omega⟩,rfl⟩

variable [Semiring K]

private theorem write_keys (p : Plan) (get : GradeKey → K) (c : K)
    (distinct : p.src ≠ p.dst) (srcOK : p.spent < p.sourceSize) (dstOK : p.gap ≤ p.targetSize) :
    ((p.writes get c).map Prod.fst).Nodup := by
  rw [Plan.writes,List.map_append]
  apply List.Nodup.append
  · simp only [Plan.sourceWrites,Plan.down,List.map_cons,List.map_map,Function.comp_def,List.nodup_cons]
    refine ⟨?_,List.Nodup.map (fun _ _ h => (GradeKey.slot_inj.mp h).2) (List.nodup_range' _)⟩
    simp only [List.mem_map,List.mem_range'_1,GradeKey.slot_inj,true_and]
    rintro ⟨j,h,e⟩
    omega
  · simp only [Plan.targetWrites,Plan.up,List.map_cons,List.map_map,Function.comp_def,List.nodup_cons]
    refine ⟨?_,List.Nodup.map (fun _ _ h => (GradeKey.slot_inj.mp h).2) (List.nodup_range' _)⟩
    simp only [List.mem_map,List.mem_range'_1,GradeKey.slot_inj,true_and]
    rintro ⟨j,h,e⟩
    omega
  · intro k l r
    obtain ⟨a,la,_,_⟩ := (leftKeys p get k srcOK).mp l
    obtain ⟨b,rb,_,_⟩ := (rightKeys p get _ k dstOK).mp r
    exact distinct (GradeKey.slot_inj.mp (la.symm.trans rb)).1

variable [DecidableEq K]

def moved (g : Space K GradeKey) (p : Plan) (c : K) : Space K GradeKey :=
  patch g (p.writes g c)

theorem Plan.query_patches (g : Space K GradeKey) (p : Plan) (c : K) :
    (run g (p.query c)).answer.map (patch g) = some (moved g p c) := by
  rw [p.query_exact]
  rfl

theorem Plan.source_value (g : Space K GradeKey) (p : Plan) (c : K)
    (distinct : p.src ≠ p.dst) (srcOK : p.spent < p.sourceSize) (dstOK : p.gap ≤ p.targetSize)
    (j : Nat) :
    moved g p c (slot p.src j) =
      if j < p.spent ∨ p.sourceSize ≤ j then g (slot p.src j)
      else if j+1 = p.sourceSize then 0 else g (slot p.src (j+1)) := by
  by_cases outside : j < p.spent ∨ p.sourceSize ≤ j
  · rw [ite_eq_left outside]
    apply patch_off
    rw [Plan.writes,List.map_append,List.mem_append]
    rintro (l | r)
    · obtain ⟨i,e,lo,hi⟩ := (leftKeys p g _ srcOK).mp l
      obtain rfl := (GradeKey.slot_inj.mp e).2
      omega
    · obtain ⟨_,e,_,_⟩ := (rightKeys p g _ _ dstOK).mp r
      exact distinct (GradeKey.slot_inj.mp e).1
  · rw [ite_eq_right outside]
    by_cases last : j+1 = p.sourceSize
    · rw [ite_eq_left last,show j = p.sourceSize-1 by omega]
      exact patch_hit _ _ (slot p.src (p.sourceSize-1),0) (write_keys p g c distinct srcOK dstOK)
        (List.mem_append_left _ (.head _))
    · rw [ite_eq_right last]
      apply patch_hit _ _ (slot p.src j,g (slot p.src (j+1))) (write_keys p g c distinct srcOK dstOK)
      apply List.mem_append_left
      apply List.mem_cons_of_mem
      simp only [Plan.down,List.map_map,Function.comp_def,List.mem_map,List.mem_range'_1]
      exact ⟨j,⟨by omega,by omega⟩,rfl⟩

theorem Plan.target_value (g : Space K GradeKey) (p : Plan) (c : K)
    (distinct : p.src ≠ p.dst) (srcOK : p.spent < p.sourceSize) (dstOK : p.gap ≤ p.targetSize)
    (j : Nat) :
    moved g p c (slot p.dst j) =
      if j < p.gap ∨ p.targetSize < j then g (slot p.dst j)
      else if j = p.gap then c * g (slot p.src p.spent) else g (slot p.dst (j-1)) := by
  by_cases outside : j < p.gap ∨ p.targetSize < j
  · rw [ite_eq_left outside]
    apply patch_off
    rw [Plan.writes,List.map_append,List.mem_append]
    rintro (l | r)
    · obtain ⟨_,e,_,_⟩ := (leftKeys p g _ srcOK).mp l
      exact distinct (GradeKey.slot_inj.mp e.symm).1
    · obtain ⟨i,e,lo,hi⟩ := (rightKeys p g _ _ dstOK).mp r
      obtain rfl := (GradeKey.slot_inj.mp e).2
      omega
  · rw [ite_eq_right outside]
    by_cases first : j = p.gap
    · rw [ite_eq_left first,first]
      exact patch_hit _ _ (slot p.dst p.gap,c * g (slot p.src p.spent)) (write_keys p g c distinct srcOK dstOK)
        (List.mem_append_right _ (.head _))
    · rw [ite_eq_right first]
      apply patch_hit _ _ (slot p.dst j,g (slot p.dst (j-1))) (write_keys p g c distinct srcOK dstOK)
      apply List.mem_append_right
      apply List.mem_cons_of_mem
      simp only [Plan.up,List.map_map,Function.comp_def,List.mem_map,List.mem_range'_1]
      exact ⟨j,⟨by omega,by omega⟩,rfl⟩

theorem Plan.untouched (g : Space K GradeKey) (p : Plan) (c : K) (k : GradeKey)
    (srcOK : p.spent < p.sourceSize) (dstOK : p.gap ≤ p.targetSize)
    (other : ∀ i, k ≠ slot p.src i ∧ k ≠ slot p.dst i) :
    moved g p c k = g k := by
  apply patch_off
  rw [Plan.writes,List.map_append,List.mem_append]
  rintro (l | r)
  · obtain ⟨i,e,_,_⟩ := (leftKeys p g _ srcOK).mp l
    exact (other i).1 e
  · obtain ⟨i,e,_,_⟩ := (rightKeys p g _ _ dstOK).mp r
    exact (other i).2 e

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SlotMoves
