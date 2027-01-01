module

public import Mettapedia.Machines.Cursor.JointComponents
public import Mathlib.Data.List.Nodup

/-!
# Maximal choices in include-first order

An open branch has candidates and obligations. Every skipped candidate
still compatible with the choices so far must be blocked by some future
choice. A universally compatible skipped candidate kills the whole
branch. Omitting the sibling of a compulsory choice is the same test
one step earlier.

The list measures multiplicity. There is exactly one leaf per maximal
choice of occurrences. Visits count branches including failed leaves.
Neither measure counts the cost of an individual compatibility test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JointChoices.Plan

variable {α : Type*} [DecidableEq α]

/-- Implementations can choose any ordering of the candidate slots. -/
abbrev Pivot (α : Type*) := ∀ s : Finset α, s.Nonempty → {i // i ∈ s}

structure Schedule (α : Type*) where
  answers : List (Finset α)
  visits : ℕ

variable (p : Plan α) (pick : Pivot α)

def Blocked (s x : Finset α) := ∃ i ∈ x, ∀ j ∈ s, p.fits i j

def Forced (s : Finset α) (i : α) := ∀ j ∈ s.erase i, p.fits i j

open Classical in
noncomputable def schedule (s x : Finset α) : Schedule α :=
  if p.Blocked s x then ⟨[],1⟩
  else if h : s.Nonempty then
    let i := (pick s h).val
    let left := schedule (p.after s i) (p.after x i)
    let right := if p.Forced s i then (⟨[],0⟩ : Schedule α)
                 else schedule (s.erase i) (insert i x)
    ⟨left.answers.map (insert i) ++ right.answers, left.visits + right.visits + 1⟩
  else ⟨[∅],1⟩
termination_by s.card
decreasing_by
  · exact p.shrink (pick s h).property
  · exact Finset.card_erase_lt_of_mem (pick s h).property

theorem no_skip {s x : Finset α} {i : α} (compulsory : p.Forced s i) (t : Finset α) :
    ¬p.Completes (s.erase i) (insert i x) t :=
  p.blocked (Finset.mem_insert_self ..) compulsory t

theorem schedule_correct (s x : Finset α) :
    (p.schedule pick s x).answers.Nodup ∧
    ∀ t, t ∈ (p.schedule pick s x).answers ↔ p.Completes s x t := by
  classical
  rw [schedule]
  split
  · next blocked =>
    obtain ⟨i,hi,all⟩ := blocked
    exact ⟨List.nodup_nil,fun t => iff_of_false List.not_mem_nil (p.blocked hi all t)⟩
  split
  · next _ h =>
    let i := (pick s h).val
    have hi : i ∈ s := (pick s h).property
    let left := (p.schedule pick (p.after s i) (p.after x i)).answers
    let right := (if p.Forced s i then (⟨[],0⟩ : Schedule α)
                  else p.schedule pick (s.erase i) (insert i x)).answers
    have l : left.Nodup ∧ ∀ t, t ∈ left ↔ p.Completes (p.after s i) (p.after x i) t :=
      schedule_correct (p.after s i) (p.after x i)
    have r : right.Nodup ∧ ∀ t, t ∈ right ↔ p.Completes (s.erase i) (insert i x) t := by
      unfold right
      split
      · next forced => exact ⟨List.nodup_nil,fun t =>
          iff_of_false List.not_mem_nil (p.no_skip forced t)⟩
      · exact schedule_correct (s.erase i) (insert i x)
    have early {t} (ht : t ∈ left) : i ∉ t :=
      fun found => p.self_after s i (((l.2 t).mp ht).1 found)
    have later {t} (ht : t ∈ right) : i ∉ t :=
      fun found => Finset.notMem_erase i s (((r.2 t).mp ht).1 found)
    change (left.map (insert i) ++ right).Nodup ∧
      ∀ t, t ∈ left.map (insert i) ++ right ↔ p.Completes s x t
    constructor
    · rw [List.nodup_append']
      refine ⟨l.1.map_on ?_,r.1,?_⟩
      · intro t ht u hu eq
        simpa [Finset.erase_insert (early ht),Finset.erase_insert (early hu)] using
          congrArg (fun q : Finset α => q.erase i) eq
      · intro t ht hu
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
        exact later hu (Finset.mem_insert_self ..)
    · intro t
      rw [List.mem_append,List.mem_map]
      constructor
      · rintro (⟨a,ha,rfl⟩|skipped)
        · exact (p.choose hi (early ha)).mpr ((l.2 a).mp ha)
        · exact (p.skip hi (later skipped)).mpr ((r.2 t).mp skipped)
      · intro answer
        by_cases hit : i ∈ t
        · exact .inl ⟨_,(l.2 _).mpr ((p.choose hi (Finset.notMem_erase i t)).mp
            (by rwa [Finset.insert_erase hit])),Finset.insert_erase hit⟩
        · exact .inr ((r.2 t).mpr ((p.skip hi hit).mp answer))
  · next live empty =>
    have zero := Finset.not_nonempty_iff_eq_empty.mp empty
    have noDebt : x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      live ⟨i,hi,by simp [zero]⟩
    simp [zero,noDebt]
termination_by s.card
decreasing_by
  · exact p.shrink hi
  · exact Finset.card_erase_lt_of_mem hi

theorem receipts (s x : Finset α) :
    (p.schedule pick s x).answers.length = (p.search s x).card := by
  have same : (p.schedule pick s x).answers.toFinset = p.search s x := by
    ext t
    rw [List.mem_toFinset,(p.schedule_correct pick s x).2,p.search_exact]
  rw [← same,List.toFinset_card_of_nodup (p.schedule_correct pick s x).1]

end Mettapedia.Machines.Cursor.JointChoices.Plan
