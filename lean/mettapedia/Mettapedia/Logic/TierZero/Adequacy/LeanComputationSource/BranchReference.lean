module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchOrder

/-!
# Recovering the dependency order from the reference history

A published graph contributes its own key and no standard keys.
Conversely no standard item can introduce a graph key. The exact
owner lookup after a publication enforces freshness even when a
later graph with the same key has different edges or a different size.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open MixedArticleAgreement (publications questions Question)
open IndependentFamilies (Sequence)
open LeanDeclarations.Revised (Admits)

namespace BranchSchedule

def Known (t : Theory) (past : List Key) :=
  ∀ k, (∃ ci, t.env.lookup (owner k) = some ci) ↔ k ∈ past

def Accepted (t : Theory) (large : Bool) (xs : List Command) :=
  Sequence .standard t (publications (actions large xs)) ∧
  ∀ q ∈ questions t (actions large xs), Question .standard q.1 q.2

variable {t : Theory} {past : List Key} {large : Bool} {e : Entry} {xs : List Command}

theorem empty : Known .empty [] := by
  intro k
  exact iff_of_false (fun ⟨_,bad⟩ => nomatch bad) (by simp)

theorem Known.standard (current : Known t past) : CanonicalSchedule.Known t (standards past) :=
  fun i => (current (.inl i)).trans (present i past).symm

theorem Known.next (current : Known t past) (issue : Admits .standard t (event large e)) :
    Known ((event large e).commit t) (key e :: past) := by
  intro k
  rw [List.mem_cons,← current k]
  constructor
  · rintro ⟨c,hit⟩
    rcases issue.lookup_iff.mp hit with ⟨mem,eq⟩ | prior
    · refine .inl (exclusive ?_)
      rw [← exported large t e]
      exact List.mem_map.mpr ⟨c,mem,eq⟩
    exact .inr ⟨c,prior⟩
  · rintro (rfl | ⟨c,prior⟩)
    · have present := included e
      rw [← exported large t e] at present
      obtain ⟨c,mem,eq⟩ := List.mem_map.mp present
      exact ⟨_,issue.lookup_iff.mpr (.inl ⟨mem,eq⟩)⟩
    · exact ⟨_,issue.lookup_iff.mpr (.inr prior)⟩

theorem Known.free (current : Known t past) (issue : Admits .standard t (event large e)) :
    key e ∉ past := by
  intro before
  obtain ⟨_,hit⟩ := (current _).mpr before
  have seen := included e
  rw [← exported large t e] at seen
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp seen
  rw [← eq,issue.names.1 c mem] at hit
  cases hit

theorem Known.dependencies (current : Known t past) (issue : Admits .standard t (event large e)) :
    available past e = true := by
  cases e with
  | family => rfl
  | standard i =>
    exact current.standard.dependencies (i := i) (large := large)
      (MixedArticleAgreement.question issue)

theorem necessary (current : Known t past) (yes : Accepted t large xs) :
    ordered past xs = true := by
  induction xs generalizing past t with
  | nil => rfl
  | cons cmd rest ih =>
    obtain ⟨issued,asks⟩ := yes
    cases cmd with
    | ask i role =>
      obtain ⟨here,more⟩ := List.forall_mem_cons.mp asks
      exact Bool.and_eq_true_iff.mpr
        ⟨current.standard.dependencies (i := i) (large := large) here,ih current ⟨issued,more⟩⟩
    | publish item =>
      rw [actions,publications] at issued
      cases issued with
      | next declaration others =>
        simp only [ordered,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
        exact ⟨⟨current.free declaration,current.dependencies declaration⟩,
          ih (current.next declaration) ⟨others,asks⟩⟩

theorem projection_tests (large : Bool) (xs : List Command) :
    ProjectionUniverses.checked .empty (publications (actions large xs)) = true := by
  rw [issued,ProjectionUniverses.checked,List.all_eq_true]
  intro e m
  obtain ⟨item,_,rfl⟩ := List.mem_map.mp m
  cases item with
  | family g => exact MutualBranches.projection_check g _
  | standard i => exact CanonicalSchedule.checked_item large i

end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
