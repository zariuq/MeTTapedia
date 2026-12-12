module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveWeightedSlotMoves

/-!
# A probe lower bound for positional weight assignments

A query sees only the values requested through its read word. It can
output point assignments, not references to unevaluated old values.
Changing an unread input is invisible to the query. If it changes the
required result at a *different* coordinate, however, leaving the same
assignment program there is incorrect.

This bound concerns the positional interface. It does not apply to a
store that moves a member identifier and its annotation together, or a
patch language with deferred copies.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SlotMoves

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.Machines.ReadOnlyQuery (run run_agrees run_eq_of_agrees)
open GradeKey (slot)

variable {K : Type} [Semiring K] [DecidableEq K]

def Computes (q : Query GradeKey K) (ref : Space K GradeKey → Space K GradeKey) : Prop :=
  ∀ (g : Space K GradeKey), (run g q).answer.map (patch g) = some (ref g)

private theorem must_read {q : Query GradeKey K} {ref : Space K GradeKey → Space K GradeKey}
    (correct : Computes q ref) (g : Space K GradeKey) (input output : GradeKey)
    (different : output ≠ input) (new : K)
    (separates : ref g output ≠ ref (assign g input new) output) :
    input ∈ (run g q).reads.map Prod.fst := by
  by_contra absent
  let replaced := assign g input new
  have stable := run_eq_of_agrees (⇑g) (⇑replaced) q (by
    intro observed listed
    have ne : observed.1 ≠ input := fun e => absent (List.mem_map.mpr ⟨_,listed,e⟩)
    rw [show (replaced observed.1) = g observed.1 by simp [replaced,ne]]
    exact run_agrees (⇑g) q observed listed)
  obtain ⟨xs,answer,original⟩ := Option.map_eq_some_iff.mp (correct g)
  have counter := correct replaced
  rw [stable,answer,Option.map_some] at counter
  have agrees := patch_congr_at xs output g replaced (by simp [replaced,different])
  exact separates (congrArg (fun w : Space K GradeKey => w output) original.symm |>.trans
    (agrees.trans (congrArg (fun w : Space K GradeKey => w output) (Option.some.inj counter))))

private theorem source_required [Nontrivial K] (p : Plan) (c : K) (g : Space K GradeKey)
    (q : Query GradeKey K) (correct : Computes q (fun w => moved w p c))
    (distinct : p.src ≠ p.dst) (srcOK : p.spent < p.sourceSize) (dstOK : p.gap ≤ p.targetSize)
    (j : Nat) (after : p.spent ≤ j) (before : j+1 < p.sourceSize) :
    slot p.src (j+1) ∈ (run g q).reads.map Prod.fst := by
  obtain ⟨v,fresh⟩ := exists_ne (g (slot p.src (j+1)))
  apply must_read correct g _ (slot p.src j) (fun h => by have := (GradeKey.slot_inj.mp h).2; omega) v
  have inside : ¬ (j < p.spent ∨ p.sourceSize ≤ j) := by omega
  have keep : j+1 ≠ p.sourceSize := by omega
  simpa only [Plan.source_value _ _ _ distinct srcOK dstOK,ite_eq_right inside,ite_eq_right keep,assign_at,
    ite_true] using fresh.symm

private theorem target_required [Nontrivial K] (p : Plan) (c : K) (g : Space K GradeKey)
    (q : Query GradeKey K) (correct : Computes q (fun w => moved w p c))
    (distinct : p.src ≠ p.dst) (srcOK : p.spent < p.sourceSize) (dstOK : p.gap ≤ p.targetSize)
    (j : Nat) (after : p.gap ≤ j) (before : j < p.targetSize) :
    slot p.dst j ∈ (run g q).reads.map Prod.fst := by
  obtain ⟨v,fresh⟩ := exists_ne (g (slot p.dst j))
  apply must_read correct g _ (slot p.dst (j+1))
    (fun h => by have := (GradeKey.slot_inj.mp h).2; omega) v
  have inside : ¬ (j+1 < p.gap ∨ p.targetSize < j+1) := by omega
  have keep : j+1 ≠ p.gap := by omega
  simpa only [Plan.target_value _ _ _ distinct srcOK dstOK,ite_eq_right inside,ite_eq_right keep,
    Nat.add_sub_cancel,assign_at,ite_true] using fresh.symm

private theorem selected_required (p : Plan) (c : K) (g : Space K GradeKey)
    (q : Query GradeKey K) (correct : Computes q (fun w => moved w p c))
    (distinct : p.src ≠ p.dst) (srcOK : p.spent < p.sourceSize) (dstOK : p.gap ≤ p.targetSize)
    (varies : ∃ v, c * g (slot p.src p.spent) ≠ c*v) :
    slot p.src p.spent ∈ (run g q).reads.map Prod.fst := by
  obtain ⟨v,fresh⟩ := varies
  apply must_read correct g _ (slot p.dst p.gap) (fun h => distinct (GradeKey.slot_inj.mp h).1.symm) v
  have inside : ¬ (p.gap < p.gap ∨ p.targetSize < p.gap) := by omega
  simpa only [Plan.target_value _ _ _ distinct srcOK dstOK,ite_eq_right inside,
    ite_true,assign_at] using fresh

omit [Semiring K] [DecidableEq K] in
private theorem read_keys (p : Plan) (get : GradeKey → K) (distinct : p.src ≠ p.dst) :
    ((p.reads get).map Prod.fst).Nodup := by
  simp only [Plan.reads,Plan.down,Plan.up,List.map_cons,List.map_append,List.map_map,Function.comp_def,List.nodup_cons]
  refine ⟨?_,?_⟩
  · simp only [List.mem_append,List.mem_map,List.mem_range'_1,GradeKey.slot_inj,true_and]
    rintro (⟨j,h,e⟩ | ⟨j,_,e⟩)
    · omega
    · exact distinct e.1.symm
  · apply List.Nodup.append
    · exact List.Nodup.map (fun _ _ h => Nat.succ.inj (GradeKey.slot_inj.mp h).2) (List.nodup_range' _)
    · apply (List.nodup_range' _).map_on
      intro i hi j hj same
      have e := (GradeKey.slot_inj.mp same).2
      simp only [List.mem_range'_1] at hi hj
      omega
    · intro k l r
      obtain ⟨_,_,a⟩ := List.mem_map.mp l
      obtain ⟨_,_,b⟩ := List.mem_map.mp r
      exact distinct (GradeKey.slot_inj.mp (a.trans b.symm)).1

/-- Among pure snapshot queries that commit point values, this query
makes the minimum number of probes when the coefficient makes the
selected weight observable. A zero multiplier need not read it. -/
theorem Plan.optimal_probes [Nontrivial K] (p : Plan) (c : K) (g : Space K GradeKey)
    (q : Query GradeKey K) (correct : Computes q (fun w => moved w p c))
    (distinct : p.src ≠ p.dst) (srcOK : p.spent < p.sourceSize) (dstOK : p.gap ≤ p.targetSize)
    (varies : ∃ v, c * g (slot p.src p.spent) ≠ c*v) :
    (run g (p.query c)).reads.length ≤ (run g q).reads.length := by
  have subset : (p.reads (⇑g)).map Prod.fst ⊆ (run g q).reads.map Prod.fst := by
    intro k found
    simp only [Plan.reads,Plan.down,Plan.up,List.map_cons,List.map_append,List.map_map,
      Function.comp_def,List.mem_cons,List.mem_append,List.mem_map,List.mem_range'_1] at found
    rcases found with rfl | ⟨j,ranged,rfl⟩ | ⟨j,ranged,rfl⟩
    · exact selected_required p c g q correct distinct srcOK dstOK varies
    · exact source_required p c g q correct distinct srcOK dstOK j ranged.1 (by omega)
    · exact target_required p c g q correct distinct srcOK dstOK (j-1) (by omega) (by omega)
  have count := Finset.card_le_card (by
    intro k hit
    exact List.mem_toFinset.mpr (subset (List.mem_toFinset.mp hit)) :
    ((p.reads (⇑g)).map Prod.fst).toFinset ⊆ ((run g q).reads.map Prod.fst).toFinset)
  rw [List.toFinset_card_of_nodup (read_keys p (⇑g) distinct)] at count
  rw [p.query_exact]
  simpa only [List.length_map] using count.trans (List.toFinset_card_le _)

/-- For coefficient zero the consumed member is still removed, and
a destination slot is still formed. Only its weight is known without
reading the old selected coefficient. This preserves weight values,
not the longer query's read word. -/
theorem Plan.zero_credit_exact (p : Plan) :
    Computes (p.withCredit (0 : K)) (fun w => moved w p 0) := by
  intro g
  rw [Plan.withCredit_exact]
  simp [moved,Plan.writes]

omit [DecidableEq K] in
theorem Plan.zero_saves_one (p : Plan) (g : Space K GradeKey) :
    (run g (p.withCredit (0 : K))).reads.length + 1 = (run g (p.query 0)).reads.length := by
  rw [Plan.withCredit_exact,Plan.query_exact]
  simp [Plan.reads,Nat.add_comm]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SlotMoves
