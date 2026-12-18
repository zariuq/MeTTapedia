module

public import Mettapedia.CategoryTheory.DelayedDiagram
public import Mettapedia.GSLT.Core.PrefixTopology

/-!
# Comparing stage maps under a delayed interpretation

The declared future change can identify two maps that are different
now. If their composites remain distinct even after this change, the
two maps stay distinct in every completion of the listing. Otherwise
a prefix without the event determines only a pending answer.

The classifier needs decisions only for the two indicated pairs.
Its result is exactly the semantic verdict over all continuations
of the input prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DelayedComparison

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.DelayedDiagram (identified identified_iff)
open PrefixVerdicts (Verdict)
open PrefixTopology (answer completes_word yes_iff no_iff)

universe u

variable {C : Type u} [Category.{0} C] {A B D : C}
  (a b : A ⟶ B) (e : B ⟶ D) [Decidable (a = b)] [Decidable (a ≫ e = b ≫ e)]

def classify (events : List Bool) : Verdict :=
  if a = b then .yes
  else if a ≫ e = b ≫ e then
    if events.any id then .yes else .pending
  else .no

theorem classify_exact (x : ℕ → Bool) (n : ℕ) :
    answer {y | identified e a b y} x n =
      some (classify a b e ((List.range n).map x)) := by
  simp only [classify,List.any_eq_true,List.mem_map,List.mem_range]
  by_cases same : a = b
  · rw [ite_eq_left same]
    exact (yes_iff ..).mpr (fun y _ => (identified_iff ..).mpr (.inl same))
  rw [ite_eq_right same]
  by_cases merges : a ≫ e = b ≫ e
  · rw [ite_eq_left merges]
    split
    · rename_i h
      obtain ⟨_,⟨k,inside,rfl⟩,event⟩ := h
      apply (yes_iff ..).mpr
      exact fun y agrees => (identified_iff ..).mpr
        (.inr ⟨merges,k,(agrees k inside).trans event⟩)
    · rename_i none
      apply (PrefixVerdicts.verdict_pending_iff ..).mpr
      refine ⟨⟨fun i => if i = n then true else x i,(completes_word ..).mpr ?_,?_⟩,
        ⟨fun _ => false,(completes_word ..).mpr ?_,?_⟩⟩
      · intro i lt
        simp [Nat.ne_of_lt lt]
      · exact (identified_iff ..).mpr (.inr ⟨merges,n,by simp⟩)
      · intro i lt
        exact (Bool.eq_false_iff.mpr (fun h => none ⟨x i,⟨i,lt,rfl⟩,h⟩)).symm
      · intro hit
        rcases (identified_iff ..).mp hit with h | ⟨_,k,h⟩
        · exact same h
        · exact Bool.false_ne_true h
  · rw [ite_eq_right merges]
    apply (no_iff ..).mpr
    intro y _ h
    exact ((identified_iff ..).mp h).elim same (fun r => merges r.1)

#print axioms classify_exact

end Mettapedia.GSLT.Compilation.Correctness.DelayedComparison
