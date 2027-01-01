module

public import Mettapedia.Machines.DependencyWalkReads

/-!
# An exact inspection bound with an unknown edge table

An adaptive solver must report the reachable set for every possible
table on a fixed domain. If one address is still unreachable, changing
any unread reachable row could expose that address. The dependency
walk attains the resulting lower bound. If every address is already
known to be reachable, the bound need not hold.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependencyWalk

open ReadOnlyQuery (Program run run_agrees run_eq_of_agrees)

variable {α : Type} [DecidableEq α] {g : α → List α} {u : Finset α}
    {work : List α} {p : Program α (List α) (List α)} {x z : α}

def Exact (u : Finset α) (work : List α) (p : Program α (List α) (List α)) : Prop :=
  ∀ g x, x ∈ (run g p).answer ↔ Reached g u work x

theorem visit_exact (u : Finset α) (work : List α) : Exact u work (visit u work) :=
  fun _ _ => reached_iff

omit [DecidableEq α] in
theorem Reached.more {f : α → List α} (includeEdge : ∀ a b, b ∈ g a → b ∈ f a)
    (path : Reached g u work x) : Reached f u work x := by
  induction path with
  | root atHead inside => exact .root atHead inside
  | step _ link inside ih => exact .step ih (includeEdge _ _ link) inside

/-- A new edge is invisible to a solver that never asked about
its source, even if later requests depend on earlier responses. -/
theorem must_inspect (correct : Exact u work p)
    (inside : z ∈ u) (outside : ¬ Reached g u work z) (path : Reached g u work x) :
    x ∈ (run g p).reads.map Prod.fst := by
  by_contra missed
  let f := fun a => if a = x then z :: g a else g a
  have reached : Reached f u work x := by
    apply path.more
    intro a b edge
    dsimp [f]
    split
    · exact List.mem_cons_of_mem _ edge
    · exact edge
  have added : Reached f u work z := .step reached (by simp [f]) inside
  have unchanged : run f p = run g p := by
    apply run_eq_of_agrees
    intro pair found
    have ne : pair.1 ≠ x := fun eq => missed (List.mem_map.mpr ⟨pair, found, eq⟩)
    exact (ite_eq_right ne).trans (run_agrees g p pair found)
  have visible := (correct f z).mpr added
  rw [unchanged] at visible
  exact outside ((correct g z).mp visible)

theorem minimum (correct : Exact u work p)
    (inside : z ∈ u) (outside : ¬ Reached g u work z) :
    (run g (visit u work)).reads.length ≤ (run g p).reads.length := by
  rw [questions]
  have cover : (visited g u work).toFinset ⊆ ((run g p).reads.map Prod.fst).toFinset := by
    intro a member
    exact List.mem_toFinset.mpr (must_inspect correct inside outside
      (reached_iff.mp (List.mem_toFinset.mp member)))
  exact (Finset.card_le_card cover).trans
    (by simpa only [List.length_map] using List.toFinset_card_le ((run g p).reads.map Prod.fst))

/-- If the only key is already among the roots, the constant answer
is exact for every table. The spare-address hypothesis matters. -/
theorem saturated (x : α) (g : α → List α) :
    Exact {x} [x] (.pure [x]) ∧ (run g (visit {x} [x])).reads.length = 1 := by
  constructor
  · intro f y
    constructor
    · intro h
      have eq : y = x := List.mem_singleton.mp h
      subst y
      exact .root List.mem_cons_self (Finset.mem_singleton_self _)
    · intro path
      exact List.mem_singleton.mpr (Finset.mem_singleton.mp path.inside)
  · apply Nat.le_antisymm
    · simpa using bounded g {x} [x]
    · rw [inspect g (Finset.mem_singleton_self x)]
      simp

end Mettapedia.Machines.DependencyWalk
