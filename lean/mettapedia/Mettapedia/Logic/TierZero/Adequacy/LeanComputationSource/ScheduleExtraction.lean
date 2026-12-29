module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleJoin

/-!
# Extracting an independent publication

A key which no standard role requires can be removed without
invalidating the remaining commands. This preserves questions,
including those that occur more than once. The removed publication
can be placed at the end of the list of reference events.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace BranchSchedule

noncomputable section

open CanonicalSchedule (dependencies)

def IndependentKey (k : Key) := ∀ i j, j ∈ dependencies i → Sum.inl j ≠ k

def omitKey (k : Key) : List Command → List Command
  | [] => []
  | .publish entry :: rest =>
    if key entry = k then omitKey k rest else .publish entry :: omitKey k rest
  | .ask i role :: rest => .ask i role :: omitKey k rest

variable {xs : List Command} {k : Key} {past : List Key} {e : Entry}

theorem omitted (k : Key) (xs : List Command) :
    published (omitKey k xs) = (published xs).filter (fun entry => decide (key entry ≠ k)) := by
  induction xs with
  | nil => rfl
  | cons cmd rest ih =>
    cases cmd with
    | ask => exact ih
    | publish entry =>
      rw [omitKey,published,List.filter_cons]
      by_cases eq : key entry = k
      · rw [ite_eq_left eq,ite_eq_right (by simp [eq])]
        exact ih
      rw [ite_eq_right eq,ite_eq_left (decide_eq_true eq),published,ih]

theorem retained :
    e ∈ published (omitKey k xs) ↔ e ∈ published xs ∧ key e ≠ k := by
  rw [omitted,List.mem_filter,decide_eq_true_eq]

theorem IndependentKey.available (none : IndependentKey k) (past : List Key) (e : Entry) :
    BranchSchedule.available (past.filter (fun j => decide (j ≠ k))) e =
      BranchSchedule.available past e := by
  cases e with
  | family => rfl
  | standard i =>
    have same (j) (needs : j ∈ dependencies i) :
        (standards (past.filter (fun j => decide (j ≠ k)))).contains j = true ↔
          (standards past).contains j = true := by
      rw [List.contains_iff_mem,List.contains_iff_mem,present,present,List.mem_filter,decide_eq_true_eq]
      exact and_iff_left (none i j needs)
    rw [BranchSchedule.available,BranchSchedule.available,CanonicalSchedule.available,
      CanonicalSchedule.available,Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    exact ⟨fun h j m => (same _ m).mp (h j m),fun h j m => (same _ m).mpr (h j m)⟩

theorem IndependentKey.remove (none : IndependentKey k) (good : ordered past xs = true) :
    ordered (past.filter (fun j => decide (j ≠ k))) (omitKey k xs) = true := by
  induction xs generalizing past with
  | nil => rfl
  | cons cmd rest ih =>
    cases cmd with
    | ask =>
      rw [ordered,Bool.and_eq_true] at good
      rw [omitKey,ordered,Bool.and_eq_true,none.available]
      exact ⟨good.1,ih good.2⟩
    | publish entry =>
      rw [ordered,Bool.and_eq_true,Bool.and_eq_true] at good
      have tail := ih good.2
      rw [omitKey]
      by_cases eq : key entry = k
      · rw [ite_eq_left eq]
        rw [List.filter_cons,ite_eq_right (by simp [eq])] at tail
        exact tail
      rw [ite_eq_right eq,ordered,Bool.and_eq_true,Bool.and_eq_true,none.available]
      rw [List.filter_cons,ite_eq_left (decide_eq_true eq)] at tail
      refine ⟨⟨?_,good.1.2⟩,tail⟩
      have prior := good.1.1
      rw [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at prior ⊢
      exact fun hit => prior (List.mem_filter.mp hit).1

theorem extracted (good : ordered [] xs = true) (used : e ∈ published xs) :
    (published xs).Perm (published (omitKey (key e) xs) ++ [e]) := by
  have unique := (fresh good).1
  have original := List.Nodup.of_map key unique
  have rest : (published (omitKey (key e) xs)).Nodup := by
    rw [omitted]
    exact original.filter _
  have final : (published (omitKey (key e) xs) ++ [e]).Nodup := by
    refine List.nodup_append.mpr ⟨rest,List.nodup_singleton _,?_⟩
    intro i hit j ending same
    obtain rfl := List.mem_singleton.mp ending
    exact (retained.mp hit).2 (congrArg key same)
  apply (List.perm_ext_iff_of_nodup original final).mpr
  intro i
  rw [List.mem_append,List.mem_singleton,retained]
  constructor
  · intro there
    by_cases same : key i = key e
    · exact .inr (List.inj_on_of_nodup_map unique there used same)
    exact .inl ⟨there,same⟩
  · rintro (⟨here,_⟩ | rfl) <;> assumption

theorem natural_independent : IndependentKey (.inl .natural) := by
  intro i j dep same
  cases same
  cases i <;> simp [dependencies] at dep

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
