module

public import Mettapedia.Machines.Cursor.JointSchedule

/-!
# Visits to a local choice tree

Choosing a candidate and skipping it partition the admissible subsets.
A full binary tree would have twice as many nodes as leaves, minus one.
Pruning missed obligations and compulsory siblings cannot increase this
bound. For a conflict-free input the visit count is exactly the number
of candidates plus one, regardless of pivot order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JointChoices.Plan

variable {α : Type*} [DecidableEq α] (p : Plan α) (pick : Pivot α)

theorem visits (s x : Finset α) :
    (p.schedule pick s x).answers.length ≤ (p.schedule pick s x).visits ∧
    (p.schedule pick s x).visits < 2 * (p.family s).card := by
  classical
  have pos := p.family_pos s
  rw [schedule]
  split
  · simp only [List.length_nil]
    omega
  split
  · next _ h =>
    let i := (pick s h).val
    have hi : i ∈ s := (pick s h).property
    obtain ⟨len,upper⟩ := visits (p.after s i) (p.after x i)
    have other := p.family_pos (s.erase i)
    rw [p.count_split hi]
    simp only [List.length_append,List.length_map]
    split
    · simp only [List.length_nil]
      unfold i at len upper other ⊢
      omega
    · obtain ⟨len',upper'⟩ := visits (s.erase i) (insert i x)
      unfold i at len upper len' upper' other ⊢
      omega
  · simp only [List.length_cons,List.length_nil]
    omega
termination_by s.card
decreasing_by
  · exact p.shrink hi
  · exact Finset.card_erase_lt_of_mem hi

theorem visits_free {s : Finset α} (all : p.Feasible s) :
    (p.schedule pick s ∅).visits = s.card + 1 := by
  classical
  rw [schedule]
  split
  · next bad => exact (Finset.notMem_empty bad.choose bad.choose_spec.1).elim
  split
  · next _ h =>
    let i := (pick s h).val
    have hi : i ∈ s := (pick s h).property
    have must : p.Forced s i := fun j hj =>
      all i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
    have yes : p.after s i = s.erase i := by
      ext j
      rw [mem_after,Finset.mem_erase]
      exact ⟨fun h => ⟨fun eq => p.once i (eq ▸ h.2),h.1⟩,
        fun h => ⟨h.2,all i hi j h.2 h.1.symm⟩⟩
    have debt : p.after ∅ i = ∅ := by ext; simp
    have ih := visits_free (p.feasible_down (Finset.erase_subset i s) all)
    have card := Finset.card_erase_add_one hi
    dsimp only
    rw [ite_eq_left must,yes,debt,ih]
    simp only [Nat.add_zero,card]
  · next _ empty =>
    simp [Finset.not_nonempty_iff_eq_empty.mp empty]
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

theorem free_comparison {s : Finset α} (all : p.Feasible s) :
    (p.schedule pick s ∅).visits = s.card + 1 ∧
    (p.schedule pick s ∅).answers = [s] ∧ p.charge s = 2 ^ s.card - 1 := by
  obtain ⟨nd,match_iff⟩ := p.schedule_correct pick s ∅
  obtain ⟨card,only⟩ := p.independent all
  refine ⟨p.visits_free pick all,?_,by rw [charge,card]⟩
  have perm : (p.schedule pick s ∅).answers.Perm [s] :=
    (List.perm_ext_iff_of_nodup nd (List.nodup_singleton _)).mpr fun t =>
      (match_iff t).trans ((only t).trans List.mem_singleton.symm)
  exact List.perm_singleton.mp perm

end Mettapedia.Machines.Cursor.JointChoices.Plan
