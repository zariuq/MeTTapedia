module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsCarried

/-!
# Recovering the actual selected visits with the fixed middle sort

No enumeration of intermediate port types is needed for this job.
Once the source proof and each receiver have enough search depth,
the two exact receipts occur among the ordinary typed choices at
the single port list [T].
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef WellSorted
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment)
open Batch.Phase (direct front back)

open Native (Schedule)
open Native.Typed (rootOf)

variable {Γ : List TypeExpr} {σ : Assignment}

theorem target_replay (a : Typed Γ (σ 0)) :
    ∃ k, ∀ n ≥ k, targets Γ σ ∈ Schedule.Chain.recover later question.free Γ n T T
      (chosen.steps (rootOf (sourceVisit Γ σ))) [T] := by
  obtain ⟨first,last⟩ := targets_read a
  let j : ContextualReduction.Judgment := ⟨question.free,Γ,T,T⟩
  let p := earlyVisit Γ σ
  let q := lateVisit Γ σ
  obtain ⟨m,left⟩ := later.supplied j p.before p.proof p.after p ⟨rfl,rfl,rfl,rfl,first⟩
  obtain ⟨k,right⟩ := later.supplied j q.before q.proof q.after q ⟨rfl,rfl,rfl,rfl,last⟩
  refine ⟨max m k,fun n le => ?_⟩
  rw [steps,Schedule.Chain.recover,ite_eq_left (show (rootOf p).depth = 0 from rfl)]
  refine List.mem_flatMap.mpr ⟨p,left n (le_trans (le_max_left ..) le),?_⟩
  rw [Schedule.Chain.recover,ite_eq_left (show (rootOf q).depth = 0 from rfl)]
  exact List.mem_map_of_mem (List.mem_map_of_mem (right n (le_trans (le_max_right ..) le)))

def choices (Γ : List TypeExpr) (σ : Assignment) (n : Nat) :=
  Schedule.choices .rows chosen .id later (sourceVisit Γ σ) [T] n

theorem eventual (a : Typed Γ (σ 0)) (stable : Stable (σ 0)) :
    ∃ k, ∀ n ≥ k, targets Γ σ ∈ choices Γ σ n := by
  obtain ⟨m,left⟩ := (sourceVisit Γ σ).eventually (source_iff.mpr a)
  obtain ⟨k,right⟩ := target_replay a
  have accepted := Schedule.accepts_iff.mpr (related_iff (Γ := Γ) (σ := σ) |>.mpr stable)
  refine ⟨max m k,fun n le => ?_⟩
  rw [choices,Schedule.choices,left n (le_trans (le_max_left ..) le),accepted]
  simp only [Bool.and_self,ite_true,FreeTypeContext.map_id,FormationImages.types_id,
    mapTypeExpr_id]
  exact right n (le_trans (le_max_right ..) le)

theorem choices_iff :
    (∃ n, targets Γ σ ∈ choices Γ σ n) ↔ Typed Γ (σ 0) ∧ Stable (σ 0) := by
  constructor
  · rintro ⟨_,accepted⟩
    exact carried_iff.mp (Schedule.sound accepted)
  · rintro ⟨a,ok⟩
    obtain ⟨n,h⟩ := eventual a ok
    exact ⟨n,h n le_rfl⟩

theorem any_choices :
    (∃ ports n qs, qs ∈ Schedule.choices .rows chosen .id later (sourceVisit Γ σ) ports n) ↔
      ∃ n, targets Γ σ ∈ choices Γ σ n := by
  constructor
  · rintro ⟨_,_,_,hit⟩
    exact choices_iff.mpr (any_chain.mp ⟨_,Schedule.sound hit⟩)
  · rintro ⟨n,h⟩
    exact ⟨[T],n,_,h⟩

def check (Γ : List TypeExpr) (σ : Assignment) (n : Nat) : Bool :=
  Schedule.accepts .rows chosen Batch.source entry.language Batch.target entry.language
    (wrapped.specialize σ) &&
  (OpenTypingSearch.typed entry.language question.free Γ (σ 0) T).run n

theorem checked_iff :
    (∃ n, check Γ σ n) ↔ Schedule.Carried .rows chosen .id (sourceVisit Γ σ) (targets Γ σ) := by
  rw [assignment_iff,VerifiedAssignments.single_checker]
  simp only [check,Bool.and_eq_true,exact_domain]
  exact ⟨fun ⟨n,s,a⟩ => ⟨⟨n,a⟩,s⟩,fun ⟨⟨n,a⟩,s⟩ => ⟨n,s,a⟩⟩

theorem check_to_choices {n : Nat} (h : check Γ σ n) :
    ∃ k, ∀ m ≥ k, targets Γ σ ∈ choices Γ σ m := by
  obtain ⟨a,ok⟩ := carried_iff.mp (checked_iff.mp ⟨n,h⟩)
  exact eventual a ok

#print axioms eventual
#print axioms any_choices
#print axioms check_to_choices

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
