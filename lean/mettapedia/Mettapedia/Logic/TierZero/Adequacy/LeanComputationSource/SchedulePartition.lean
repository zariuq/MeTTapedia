module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SchedulePaired
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleTrials
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryRanks

/-!
# Separating natural and equivalence computations from choice

An article using these four topics can place a provisional
choice question anywhere the existential proposition is present.
Only publications affect the final theory. They can be arranged
with equivalence first and naturals last. The middle part retains
the dependency of choice on the existential proposition.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open InertShapeInversion (PropStructTheory)

namespace BranchSchedule

noncomputable section

abbrev existence : List Command := [.publish (.standard .existence)]
abbrev withChoice : List Command := existence ++ [.publish (.standard .choice)]

abbrev fourTopics : List Entry :=
  [.standard .equivalence,.standard .existence,.standard .choice,.standard .natural]

def ChoicePart (xs : List Command) := xs = [] ∨ xs = existence ∨ xs = withChoice

structure Partition (xs left base right : List Command) : Prop where
  proof : left = [] ∨ left = equivalence
  middle : ChoicePart base
  numbers : right = [] ∨ right = natural
  order : (published xs).Perm (published left ++ published base ++ published right)

variable {xs left base right : List Command}

theorem ChoicePart.ranked (middle : ChoicePart base) (large : Bool) :
    PropStructTheory (finalTheory large base) := by
  have good : ordered [] base = true := by rcases middle with rfl | rfl | rfl <;> rfl
  have inactive : Entry.standard .equivalence ∉ published base := by
    rcases middle with rfl | rfl | rfl
    · exact List.not_mem_nil
    · exact fun h => nomatch List.mem_singleton.mp h
    · rintro h
      rcases List.mem_cons.mp h with eq | later
      · cases eq
      · cases List.mem_singleton.mp later
  refine IndependentSignatures.quiet_history (library large good).2.1 rfl
    (projection_free large good inactive) (fun ⦃_ _⦄ hit => no_value large good hit) ?_
  rintro df ⟨o,seen,_⟩
  rcases middle with rfl | rfl | rfl
  · cases seen
  all_goals
    rcases seen with bad | ⟨_,_,hit⟩
    · cases bad
    · cases hit

theorem Partition.orders (parts : Partition xs left base right) :
    ordered [] left = true ∧ ordered [] base = true ∧ ordered [] right = true ∧
      ordered [] (left ++ base) = true ∧ ordered [] (base ++ right) = true := by
  rcases parts with ⟨rfl | rfl,rfl | rfl | rfl,rfl | rfl,_⟩ <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem optional (xs : List Command) (i : CanonicalSchedule.Item) :
    ∃ ys, (ys = [] ∨ ys = [.publish (.standard i)]) ∧
      ∀ e, e ∈ published ys ↔ e = .standard i ∧ e ∈ published xs := by
  by_cases used : Entry.standard i ∈ published xs
  · refine ⟨[.publish (.standard i)],.inr rfl,?_⟩
    intro e
    change e ∈ [Entry.standard i] ↔ _
    rw [List.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨rfl,used⟩,And.left⟩
  · refine ⟨[],.inl rfl,?_⟩
    intro e
    exact ⟨(fun h => nomatch h),by rintro ⟨rfl,h⟩; exact (used h).elim⟩

private theorem choices (good : ordered [] xs = true) :
    ∃ ys, ChoicePart ys ∧ ∀ e, e ∈ published ys ↔
      (e = .standard .existence ∨ e = .standard .choice) ∧ e ∈ published xs := by
  by_cases used : Entry.standard .choice ∈ published xs
  · have prior := required good used (j := .existence) List.mem_cons_self
    refine ⟨withChoice,.inr (.inr rfl),?_⟩
    intro e
    change e ∈ [Entry.standard .existence,Entry.standard .choice] ↔ _
    rw [List.mem_cons,List.mem_singleton]
    exact ⟨fun h => ⟨h,by rcases h with rfl | rfl <;> assumption⟩,And.left⟩
  · obtain ⟨ys,one,entries⟩ := optional xs .existence
    refine ⟨ys,one.imp_right Or.inl,?_⟩
    intro e
    rw [entries]
    exact ⟨fun h => ⟨.inl h.1,h.2⟩,fun h => ⟨h.1.resolve_right (fun eq => used (eq ▸ h.2)),h.2⟩⟩

theorem partition (good : ordered [] xs = true) (support : published xs ⊆ fourTopics) :
    ∃ left base right, Partition xs left base right := by
  obtain ⟨l,first,names⟩ := optional xs .equivalence
  obtain ⟨m,base,roles⟩ := choices good
  obtain ⟨r,last,values⟩ := optional xs .natural
  have orderedAll : ordered [] (l ++ m ++ r) = true := by
    rcases first with rfl | rfl <;> rcases base with rfl | rfl | rfl <;>
      rcases last with rfl | rfl <;> rfl
  have unique := List.Nodup.of_map key (fresh orderedAll).1
  rw [published_append,published_append] at unique
  refine ⟨l,m,r,first,base,last,?_⟩
  apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map key (fresh good).1) unique).mpr
  intro e
  rw [List.mem_append,List.mem_append,names,roles,values]
  have allowed (h : e ∈ published xs) := support h
  simp only [fourTopics,List.mem_cons] at allowed
  tauto

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
