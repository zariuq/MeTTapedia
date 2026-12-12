module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardBoundaries

/-! # Incremental validation of an observed-count preparation
Only changed values can cross a threshold. The test is exact for the
primitive observation key, sufficient for reusing the specialized rules,
and emphatically not a validity test for yesterday's answers, selections
or write authority. The edit is on endpoint multiplicities; it does not
choose physical occurrences on behalf of a client. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardUpdates
open StableCountGuards (watched residual)
open StableCountRuns (Law Bag)
open CountGuardBoundaries (boundaries floor)
variable {A : Type} [DecidableEq A]

def key (rs : List (Law A)) (s : Bag A) :=
  (watched rs).map fun a => floor (boundaries rs a) (s.count a)

def edit (s : Bag A) (removed added : List A) : Option (Bag A) :=
  if (removed : Bag A) ≤ s then some ((s - (removed : Bag A)) + (added : Bag A)) else none

def afterCount (s : Bag A) (removed added : List A) (a : A) :=
  s.count a - removed.count a + added.count a

theorem counts {s t : Bag A} {removed added : List A} (valid : edit s removed added = some t) (a : A) :
    t.count a = afterCount s removed added a := by
  unfold edit at valid; split at valid
  · cases valid; simp [afterCount,Multiset.count_add]
  · contradiction

/-- Two consecutive counts are in the same interval exactly when neither
direction of the edit crossed a boundary, including the boundary itself
on the higher side. -/
def crosses (x y n : Nat) := decide ((x < n ∧ n ≤ y) ∨ (y < n ∧ n ≤ x))
theorem crosses_exact (x y n : Nat) : crosses x y n = false ↔ (n ≤ x ↔ n ≤ y) := by
  simp only [crosses,decide_eq_false_iff_not]; omega

def reusable (rs : List (Law A)) (s : Bag A) (removed added : List A) :=
  (removed++added).dedup.all (fun a =>
    !decide (a ∈ watched rs) || (boundaries rs a).all (fun n => !(crosses (s.count a) (afterCount s removed added a) n)))

theorem reusable_exact (rs : List (Law A)) {s t : Bag A} {removed added : List A} (ok : edit s removed added = some t) :
    reusable rs s removed added = true ↔ key rs s = key rs t := by
  unfold key; rw [List.map_inj_left]
  simp only [reusable,List.all_eq_true,List.mem_dedup,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro test a live; apply (CountGuardBoundaries.floor_exact ..).mpr
    intro n seen
    by_cases changed : a ∈ removed++added
    · have h := (test a changed).resolve_left (not_not_intro live)
      rw [counts ok a]; exact (crosses_exact ..).mp (h n seen)
    · have none : a ∉ removed ∧ a ∉ added := ⟨fun h => changed (List.mem_append_left _ h),fun h => changed (List.mem_append_right _ h)⟩
      have stable : t.count a = s.count a := by
        rw [counts ok a]; simp [afterCount,List.count_eq_zero.mpr none.1,List.count_eq_zero.mpr none.2]
      rw [stable]
  · intro kept a _
    by_cases live : a ∈ watched rs
    · right; intro n hn
      apply (crosses_exact ..).mpr
      rw [← counts ok a]; exact (CountGuardBoundaries.floor_exact ..).mp (kept a live) n hn
    · exact Or.inl live

theorem prepared_unchanged (rs : List (Law A)) {s t : Bag A} {removed added : List A}
    (ok : edit s removed added = some t) (passes : reusable rs s removed added = true) :
    residual rs s.count = residual rs t.count := by
  apply CountGuardBoundaries.same_program
  have eq := (reusable_exact rs ok).mp passes
  have same := List.map_inj_left.mp eq
  intro a ha n hn; exact (CountGuardBoundaries.floor_exact ..).mp (same a ha) n hn

theorem failed_key_has_observer (rs : List (Law A)) {s t : Bag A} {removed added : List A}
    (ok : edit s removed added = some t) (no : reusable rs s removed added = false) :
    ∃ a ∈ watched rs, ∃ n ∈ boundaries rs a, crosses (s.count a) (t.count a) n = true := by
  by_contra! h
  have eq : key rs s = key rs t := List.map_congr_left fun a ha =>
    (CountGuardBoundaries.floor_exact ..).mpr (fun n hn => (crosses_exact ..).mp (Bool.eq_false_iff.mpr (h a ha n hn)))
  have yes := (reusable_exact rs ok).mpr eq
  rw [yes] at no; cases no

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardUpdates
