module

public import Mettapedia.GSLT.Compilation.AnswerSearch.AllMatchProjection

/-!
# Maximal snapshot choices for a closed family

The choice vertices index occurrences. The queries are fixed at
the entry snapshot before any row changes it. This differs from
a schedule that rechecks them between successive commits.
Pairs may share reads. Taken slots and new identities cannot be
duplicated. The result requires a complete group with no external
competitor for its private slots and no further joint guards.

For a compatible group there is one maximal choice. The accounting
that charges every nonempty admissible subfamily can still charge
exponentially many units. Computing that charge needs no enumeration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.AllMatches

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open Mettapedia.Machines.Cursor.JointChoices

variable {O R : Type} [DecidableEq O] {label : O → R} {store : Finset O}

def schedule (xs : List (Commit O R)) : Plan (Fin xs.length) where
  fits i j := i ≠ j ∧ ¬Clash (xs.get i) (xs.get j) ∧
    Disjoint (xs.get i).taken (xs.get j).kept ∧ Disjoint (xs.get j).taken (xs.get i).kept
  swap h := ⟨Ne.symm h.1,fun c => h.2.1 c.symm,h.2.2.2,h.2.2.1⟩
  once _ h := h.1 rfl

theorem together {xs : List (Commit O R)} (ok : EveryEnabled label store xs) :
    (schedule xs).Feasible Finset.univ := by
  obtain ⟨_,pairs,separate⟩ := everyEnabled_iff.mp ok
  intro i _ j _ diff
  refine ⟨diff,?_,separate _ (List.get_mem ..) _ (List.get_mem ..),
    separate _ (List.get_mem ..) _ (List.get_mem ..)⟩
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact (List.pairwise_iff_getElem.mp pairs i.val j.val i.isLt j.isLt lt)
  · exact fun clash => List.pairwise_iff_getElem.mp pairs j.val i.val j.isLt i.isLt lt clash.symm

/-- The compatibility test is exact when all candidate guards
have already been evaluated at the same cut. -/
theorem together_iff {xs : List (Commit O R)} (enabled : ∀ c ∈ xs, Enabled label store c) :
    (schedule xs).Feasible Finset.univ ↔ EveryEnabled label store xs := by
  refine ⟨?_,together⟩
  intro fits
  rw [everyEnabled_iff]
  refine ⟨enabled,List.pairwise_iff_getElem.mpr ?_,?_⟩
  · intro i j hi hj lt
    exact (fits ⟨i,hi⟩ (Finset.mem_univ _) ⟨j,hj⟩ (Finset.mem_univ _)
      (ne_of_lt (show (⟨i,hi⟩ : Fin xs.length) < ⟨j,hj⟩ from lt))).2.1
  · intro c hc d hd
    by_cases same : c = d
    · subst d; exact (enabled c hc).apart
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hd
    exact (fits i (Finset.mem_univ _) j (Finset.mem_univ _)
      (fun eq => same (congrArg _ eq))).2.2.1

def Full (xs : List (Commit O R)) : Prop :=
  (∀ t, t ∈ (schedule xs).search Finset.univ ∅ ↔ t = Finset.univ) ∧
    (schedule xs).charge Finset.univ = 2 ^ xs.length - 1

theorem maximal {xs : List (Commit O R)} (ok : EveryEnabled label store xs) :
    Full xs := by
  obtain ⟨size,only⟩ := (schedule xs).independent (together ok)
  refine ⟨fun t => ((schedule xs).search_exact _ _ _).trans (only t),?_⟩
  simp only [Plan.charge,size,Finset.card_univ,Fintype.card_fin]

variable {I : Type} [DecidableEq I]

theorem both_schedules {xs : List I} (once : xs.Nodup) :
    Full (batch xs) ∧ Full (finish xs) :=
  ⟨maximal (batch_enabled once),maximal (finish_enabled once)⟩

theorem charge_both {xs : List I} (once : xs.Nodup) :
    (schedule (batch xs)).charge Finset.univ + (schedule (finish xs)).charge Finset.univ =
      2 * (2 ^ (xs.length + 1) - 1) := by
  obtain ⟨first,second⟩ := both_schedules once
  rw [first.2,second.2,two_mul]
  simp [batch,finish]

end Mettapedia.GSLT.Compilation.AnswerSearch.AllMatches
