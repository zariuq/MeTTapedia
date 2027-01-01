module

public import Mettapedia.Machines.DependencyWalkReads

/-!
# Finishing order for a dependency walk

The active domain is supplied by the caller. A name outside the domain
is never scheduled by this walk. Children are pushed before returning
to the siblings of the current vertex. Reading the result left to
right gives decreasing finish time, independently of sibling order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependencyWalk

variable {α : Type} [DecidableEq α] {g : α → List α} {u : Finset α} {x y : α}

/-- After an initial set of roots, continue in the remaining domain.
A walk that meets the retired region cannot leave it. -/
theorem split_roots {first later : List α} {done : Finset α}
    (exactly : ∀ z, z ∈ done ↔ Reached g u first z) :
    Reached g u (first ++ later) y ↔
      y ∈ done ∨ Reached g (u \ done) later y := by
  constructor
  · intro h
    induction h with
    | @root a initial inside =>
      rcases List.mem_append.mp initial with prior | more
      · exact .inl ((exactly _).mpr (.root prior inside))
      by_cases mem : a ∈ done
      · exact .inl mem
      exact .inr (.root more (Finset.mem_sdiff.mpr ⟨inside,mem⟩))
    | @step a b _ link inside ih =>
      rcases ih with prior | more
      · exact .inl ((exactly _).mpr (.step ((exactly _).mp prior) link inside))
      by_cases mem : b ∈ done
      · exact .inl mem
      exact .inr (.step more link (Finset.mem_sdiff.mpr ⟨inside,mem⟩))
  · rintro (prior|more)
    · exact ((exactly _).mp prior).lift (fun _ m => m)
        fun _ h m => .root (List.mem_append_left _ h) m
    · exact more.lift Finset.sdiff_subset
        fun _ h m => .root (List.mem_append_right _ h) (Finset.mem_sdiff.mp m).1

def finish (g : α → List α) (u : Finset α) (work : List α) : List α :=
  match work with
  | [] => []
  | a :: rest =>
    if _fresh : a ∈ u then
      let inside := finish g (u.erase a) (g a).reverse
      let after := finish g (u.erase a \ inside.toFinset) rest
      after ++ a :: inside
    else finish g u rest
termination_by (u.card, work.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem _fresh)
  · exact Prod.Lex.left _ _ (lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
      (Finset.card_erase_lt_of_mem _fresh))
  · exact Prod.Lex.right _ (by simp)

theorem finish_exact (g : α → List α) (u : Finset α) (work : List α) :
    (finish g u work).Nodup ∧ ∀ z, z ∈ finish g u work ↔ Reached g u work z := by
  cases work with
  | nil => simp [finish, no_roots]
  | cons a rest =>
    by_cases fresh : a ∈ u
    · let v := u.erase a
      let inner := finish g v (g a).reverse
      let more := v \ inner.toFinset
      obtain ⟨nd, seen⟩ := finish_exact g v (g a).reverse
      obtain ⟨nd', seen'⟩ := finish_exact g more rest
      have members : ∀ z, z ∈ inner.toFinset ↔ Reached g v (g a).reverse z :=
        fun z => List.mem_toFinset.trans (seen z)
      rw [finish, dite_eq_left fresh]
      refine ⟨List.nodup_append.mpr ⟨nd', List.nodup_cons.mpr ⟨?_,nd⟩, ?_⟩, ?_⟩
      · intro same
        exact (Finset.mem_erase.mp ((seen _).mp same).inside).1 rfl
      · intro x hx y hy eq
        subst y
        obtain ⟨xv,away⟩ := Finset.mem_sdiff.mp ((seen' _).mp hx).inside
        rcases List.mem_cons.mp hy with same | prior
        · exact (Finset.mem_erase.mp xv).1 same
        · exact away (List.mem_toFinset.mpr prior)
      · intro z
        change z ∈ finish g more rest ++ a :: inner ↔ _
        rw [take fresh, split_roots members, List.mem_append, List.mem_cons,
          List.mem_toFinset, seen']
        tauto
    · rw [finish, dite_eq_right fresh]
      obtain ⟨nd,seen⟩ := finish_exact g u rest
      exact ⟨nd, fun z => (seen z).trans (skip fresh).symm⟩
termination_by (u.card, work.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem fresh)
  · exact Prod.Lex.left _ _ (lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
      (Finset.card_erase_lt_of_mem fresh))
  · exact Prod.Lex.right _ (by simp)

theorem finished {work : List α} : x ∈ finish g u work ↔ Reached g u work x :=
  (finish_exact g u work).2 x

end Mettapedia.Machines.DependencyWalk
