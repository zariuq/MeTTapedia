module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicationPermutation

/-!
# Reordering dependent publications

Take the first publication of one valid order. In the other order,
the declarations before that publication already form an accepted
block. The original first publication can therefore move across
that block. Repeating this argument compares the two final theories
and both lists of stored data. Later declarations may depend on
earlier ones throughout.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event result)
open LeanDeclarations.Revised (Admits Library collect)
open IndependentFamilies (Sequence)
open IndependentArticles (Independent)

namespace PublicationPermutation

variable {t : Theory} {p : AxiomPolicy} {e : Event}
    {xs ys before after : List Event}

theorem first (valid : t.Valid) (ready : Admits p t e)
    (issued : Sequence p t (before ++ e :: after)) :
    Sequence p t (e :: (before ++ after)) ∧
    result t (e :: (before ++ after)) = result t (before ++ e :: after) ∧
    ∀ l, Same (collect t l (e :: (before ++ after))) (collect t l (before ++ e :: after)) := by
  have split : before ++ e :: after = (before ++ [e]) ++ after := by simp
  rw [split] at issued ⊢
  obtain ⟨prior,later⟩ := Sequence.split.mp issued
  have early : Sequence p t [e] := .next ready .empty
  have prefixRun := (Sequence.split.mp prior).1
  have both : Independent p t [before,[e]] := by
    refine ⟨?_,?_⟩
    · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using (prior.distinct valid).1
    · intro block present
      rcases List.mem_cons.mp present with rfl | last
      · exact prefixRun
      obtain rfl := List.mem_singleton.mp last
      exact early
  have swapped : [before,[e]].Perm [[e],before] := List.Perm.swap _ _ _
  have moved := IndependentArticles.run valid (both.permute swapped)
  have change := IndependentArticles.order_invariant valid both swapped
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.singleton_append] at moved change
  rw [change] at later
  change Sequence p t ((e::before) ++ after) ∧
    result t ((e::before) ++ after) = _ ∧ ∀ l, Same (collect t l ((e::before) ++ after)) _
  refine ⟨Sequence.split.mpr ⟨moved,later⟩,?_,?_⟩
  · rw [IndependentArticles.concat,IndependentArticles.concat,change]
  · intro l
    rw [append,append,change]
    exact (pair valid early prefixRun l).continue _ _

theorem reorder (valid : t.Valid) (left : Sequence p t xs) (right : Sequence p t ys) (perm : xs.Perm ys) :
    result t xs = result t ys ∧ ∀ l, Same (collect t l xs) (collect t l ys) := by
  induction left generalizing ys with
  | empty =>
    obtain rfl := List.length_eq_zero_iff.mp perm.length_eq.symm
    exact ⟨rfl,fun _ => .refl _⟩
  | @next t e es here rest ih =>
    obtain ⟨before,after,rfl⟩ := List.append_of_mem (perm.mem_iff.mp List.mem_cons_self)
    obtain ⟨moved,eq,same⟩ := first valid here right
    have remaining : es.Perm (before ++ after) := (perm.trans List.perm_middle).cons_inv
    cases moved with
    | next _ later =>
      obtain ⟨under,lists⟩ := ih (here.step.preserves valid).2 later remaining
      refine ⟨Eq.trans ?_ eq,fun l => Same.trans ?_ (same l)⟩
      · rw [result,result,List.foldl_cons,List.foldl_cons,Event.next_eq]
        exact under
      · rw [collect,collect,Event.next_eq]
        exact lists _

theorem comparisons (valid : t.Valid) (left : Sequence p t xs) (right : Sequence p t ys)
    (perm : xs.Perm ys) {U : Nat} {s : _root_.Lean.DefinitionSafety} {Γ : List LocalDecl} {x y T : Expr} :
    Revision.Derives (result t xs) U s Γ x y T ↔ Revision.Derives (result t ys) U s Γ x y T := by
  rw [(reorder valid left right perm).1]

end PublicationPermutation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
