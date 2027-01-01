module

public import Mettapedia.Machines.DependencyFinish

/-!
# Why reverse search starts at the last vertex to finish

At the head of every remaining suffix, a reversed path confined to
that suffix has an ordinary path back. The two paths need not visit
the same vertices. The separation argument uses the closure of a
completed subtree under outgoing edges inside the current domain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependencyWalk

variable {α : Type} {g h : α → List α} {world u : Finset α}
    {a b c : α} {xs ys : List α}

/-- Equality of edge sets, with reversed orientation. Repetitions and
the iteration order of either adjacency list are immaterial. -/
def Transposed (world : Finset α) (g h : α → List α) :=
  ∀ x ∈ world, ∀ y ∈ world, y ∈ h x ↔ x ∈ g y

theorem Transposed.flip (t : Transposed world g h) : Transposed world h g :=
  fun x hx y hy => (t y hy x hx).symm

theorem Reached.source (p : Reached g u [a] b) : a ∈ u := by
  induction p with
  | root atStart hu => rwa [List.mem_singleton.mp atStart] at hu
  | step _ _ _ ih => exact ih

theorem Reached.refl (inside : a ∈ u) : Reached g u [a] a :=
  .root List.mem_cons_self inside

theorem Reached.compose (ab : Reached g u [a] b) (bc : Reached g u [b] c) :
    Reached g u [a] c := by
  apply bc.lift (fun _ x => x)
  intro x first _
  rwa [List.mem_singleton.mp first]

theorem Reached.opposite (p : Reached g world [a] b)
    (t : Transposed world g h) : Reached h world [b] a := by
  induction p with
  | root ha hu =>
    obtain rfl := List.mem_singleton.mp ha
    exact .refl hu
  | step before edge inside ih =>
    exact Reached.compose (.step (.refl inside) ((t _ inside _ before.inside).mpr edge) before.inside) ih

variable [DecidableEq α]

inductive Ranked (world : Finset α) (g h : α → List α) : List α → Prop
  | nil : Ranked world g h []
  | cons {x rest} :
      (∀ y, Reached h (x :: rest).toFinset [x] y → Reached g world [x] y) →
      Ranked world g h rest → Ranked world g h (x :: rest)

/-- The right part cannot be visited through an edge from the left. -/
private theorem confined {x : α}
    (cut : ∀ i ∈ xs, ∀ j ∈ ys, j ∉ h i) (start : x ∈ xs)
    (path : Reached h (xs ++ ys).toFinset [x] a) :
    Reached h xs.toFinset [x] a := by
  induction path with
  | root initial _ =>
    rw [List.mem_singleton.mp initial]
    exact .refl (List.mem_toFinset.mpr start)
  | step _ edge inside ih =>
    have whereTo := List.mem_append.mp (List.mem_toFinset.mp inside)
    exact .step ih edge (List.mem_toFinset.mpr (whereTo.resolve_right
      fun across => cut _ (List.mem_toFinset.mp ih.inside) _ across edge))

theorem Ranked.append (first : Ranked world g h xs) (second : Ranked world g h ys)
    (cut : ∀ i ∈ xs, ∀ j ∈ ys, j ∉ h i) : Ranked world g h (xs ++ ys) := by
  induction first with
  | nil => exact second
  | cons head _ ih =>
    refine .cons (fun y path => head _ (confined cut List.mem_cons_self path)) ?_
    exact ih fun i m => cut i (List.mem_cons_of_mem _ m)

theorem finish_ranked (mirror : Transposed world g h) (u : Finset α) (work : List α)
    (small : u ⊆ world) : Ranked world g h (finish g u work) := by
  cases work with
  | nil => rw [finish]; exact .nil
  | cons x rest =>
    by_cases fresh : x ∈ u
    · let v := u.erase x
      let inside := finish g v (g x).reverse
      let more := v \ inside.toFinset
      have sub : v ⊆ world := (Finset.erase_subset _ _).trans small
      have below : more ⊆ world := Finset.sdiff_subset.trans sub
      have reach : ∀ z ∈ x :: inside, Reached g world [x] z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | child
        · exact .refl (small fresh)
        exact (finished.mp child).lift sub
          fun _ edge active => .step (.refl (small fresh)) (List.mem_reverse.mp edge) (sub active)
      rw [finish, dite_eq_left fresh]
      refine (finish_ranked mirror more rest below).append
        (.cons (fun y path => reach y (List.mem_toFinset.mp path.inside))
          (finish_ranked mirror v (g x).reverse sub)) ?_
      intro i hi j hj edge
      obtain ⟨iv,away⟩ := Finset.mem_sdiff.mp (finished.mp hi).inside
      have forward := (mirror i (sub iv) j (reach j hj).inside).mp edge
      apply away
      apply List.mem_toFinset.mpr
      apply finished.mpr
      rcases List.mem_cons.mp hj with rfl | inner
      · exact .root (List.mem_reverse.mpr forward) iv
      · exact .step (finished.mp inner) forward iv
    · rw [finish, dite_eq_right fresh]
      exact finish_ranked mirror u rest small
termination_by (u.card, work.length)
decreasing_by
  · exact Prod.Lex.left _ _ (lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
      (Finset.card_erase_lt_of_mem fresh))
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem fresh)
  · exact Prod.Lex.right _ (by simp)

end Mettapedia.Machines.DependencyWalk
