module

public import Mettapedia.Machines.DependencyWalk

/-!
# Exact work of the dependency walk

The list returned by the walk is the list of addresses actually read.
It has no repetition and contains exactly the reachable keys. These
are counts of table questions, independent of the cost of looking
up a key or scanning a returned list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependencyWalk

open ReadOnlyQuery (Program run)

variable {α : Type} [DecidableEq α]

def visited (g : α → List α) (u : Finset α) (work : List α) : List α :=
  (run g (visit u work)).answer

theorem exact_reads (g : α → List α) (u : Finset α) (work : List α) :
    (run g (visit u work)).reads.map Prod.fst = visited g u work ∧
    (visited g u work).Nodup ∧ (∀ y, y ∈ visited g u work ↔ Reached g u work y) := by
  cases work with
  | nil =>
    simp [visited, visit, run, no_roots]
  | cons x work =>
    by_cases inside : x ∈ u
    · obtain ⟨observed, distinct, answer⟩ :=
        exact_reads g (u.erase x) ((g x).reverse ++ work)
      have once : x ∉ visited g (u.erase x) ((g x).reverse ++ work) := by
        intro hit
        exact (Finset.mem_erase.mp ((answer x).mp hit).inside).1 rfl
      simp only [visited, inspect g inside, List.map_cons, List.nodup_cons,
        List.mem_cons, take inside]
      exact ⟨congrArg (List.cons x) observed, ⟨once, distinct⟩,
        fun y => or_congr Iff.rfl (answer y)⟩
    · simp only [visited, retired g inside, skip inside]
      exact exact_reads g u work
termination_by (u.card, work.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem inside)
  · exact Prod.Lex.right _ (by simp)

theorem reached_iff {g : α → List α} {u : Finset α} {work : List α} {x : α} :
    x ∈ visited g u work ↔ Reached g u work x :=
  (exact_reads g u work).2.2 x

theorem questions (g : α → List α) (u : Finset α) (work : List α) :
    (run g (visit u work)).reads.length = (visited g u work).toFinset.card := by
  obtain ⟨observed, distinct, _⟩ := exact_reads g u work
  rw [List.toFinset_card_of_nodup distinct, ← observed, List.length_map]

theorem bounded (g : α → List α) (u : Finset α) (work : List α) :
    (run g (visit u work)).reads.length ≤ u.card := by
  rw [questions]
  exact Finset.card_le_card fun _ h => (reached_iff.mp (List.mem_toFinset.mp h)).inside

end Mettapedia.Machines.DependencyWalk
