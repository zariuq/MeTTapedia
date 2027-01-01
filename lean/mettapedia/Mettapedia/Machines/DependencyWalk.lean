module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mathlib.Data.Finset.Card

/-!
# Reading a closure of dependencies once

A table maps each key to a list. A client wants all keys reachable
from its roots inside a finite domain. The lists may repeat keys
and contain cycles. The pending list is a stack. On a first visit,
push the successors in reverse order and retire the key from the
unseen domain. No test on the shape of the graph is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependencyWalk

open ReadOnlyQuery (Program run)

variable {α : Type} {g : α → List α} {u : Finset α} {work : List α} {x y : α}

/-- Reachability inside the domain, starting with any pending root. -/
inductive Reached (g : α → List α) (u : Finset α) (work : List α) : α → Prop
  | root {a} : a ∈ work → a ∈ u → Reached g u work a
  | step {a b} : Reached g u work a → b ∈ g a → b ∈ u → Reached g u work b

theorem Reached.inside (h : Reached g u work x) : x ∈ u := by
  cases h with
  | root _ mem | step _ _ mem => exact mem

theorem Reached.lift {v : Finset α} {more : List α} (small : u ⊆ v)
    (roots : ∀ a ∈ work, a ∈ u → Reached g v more a)
    (p : Reached g u work x) : Reached g v more x := by
  induction p with
  | root atHead inside => exact roots _ atHead inside
  | step _ link inside ih => exact .step ih link (small inside)

theorem no_roots : ¬ Reached g u [] x := by
  intro path
  induction path with
  | root mem _ => contradiction
  | step _ _ _ ih => exact ih

theorem skip (out : x ∉ u) :
    Reached g u (x :: work) y ↔ Reached g u work y := by
  constructor
  · apply Reached.lift (fun _ h => h)
    intro a atHead mem
    exact .root ((List.mem_cons.mp atHead).resolve_left (fun e => out (e ▸ mem))) mem
  · apply Reached.lift (fun _ h => h)
    exact fun _ found inside => .root (List.mem_cons_of_mem _ found) inside

variable [DecidableEq α]

/-- At the first inspection of a key, every future route through it
can start at one of the children placed on the stack. -/
theorem take (inside : x ∈ u) :
    Reached g u (x :: work) y ↔
      y = x ∨ Reached g (u.erase x) ((g x).reverse ++ work) y := by
  constructor
  · intro path
    induction path with
    | @root a head mem =>
      by_cases same : a = x
      · exact .inl same
      exact .inr (.root (List.mem_append_right _ ((List.mem_cons.mp head).resolve_left same))
        (Finset.mem_erase.mpr ⟨same, mem⟩))
    | @step a b _ link mem ih =>
      by_cases same : b = x
      · exact .inl same
      refine .inr ?_
      have rest := Finset.mem_erase.mpr ⟨same, mem⟩
      rcases ih with rfl | earlier
      · exact .root (List.mem_append_left _ (List.mem_reverse.mpr link)) rest
      · exact .step earlier link rest
  · have first : Reached g u (x :: work) x := .root List.mem_cons_self inside
    rintro (rfl | path)
    · exact first
    apply path.lift (Finset.erase_subset _ _)
    intro a found inner
    have mem := (Finset.mem_erase.mp inner).2
    rcases List.mem_append.mp found with child | later
    · exact .step first (List.mem_reverse.mp child) mem
    · exact .root (List.mem_cons_of_mem _ later) mem

/-- Only the branch that removes a fresh key reads its outgoing list.
The answer orders the keys by first discovery. -/
def visit (unseen : Finset α) (pending : List α) : Program α (List α) (List α) :=
  match pending with
  | [] => .pure []
  | a :: rest =>
    if _fresh : a ∈ unseen then
      .read a fun children =>
        ReadOnlyQuery.map (List.cons a) (visit (unseen.erase a) (children.reverse ++ rest))
    else visit unseen rest
termination_by (unseen.card, pending.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem _fresh)
  · exact Prod.Lex.right _ (by simp)

theorem inspect (g : α → List α) (fresh : x ∈ u) :
    run g (visit u (x :: work)) =
      let tail := run g (visit (u.erase x) ((g x).reverse ++ work))
      ⟨x :: tail.answer, (x, g x) :: tail.reads⟩ := by
  rw [visit, dite_eq_left fresh]
  simp only [run, ReadOnlyQuery.run_map]

theorem retired (g : α → List α) (old : x ∉ u) :
    run g (visit u (x :: work)) = run g (visit u work) := by
  rw [visit, dite_eq_right old]

end Mettapedia.Machines.DependencyWalk
