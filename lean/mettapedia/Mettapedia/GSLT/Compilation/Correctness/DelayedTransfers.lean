module

public import Mettapedia.CategoryTheory.EffectiveComparison
public import Mettapedia.GSLT.Compilation.Correctness.DelayedComparison
public import Mettapedia.GSLT.Compilation.Correctness.DiagramReader

/-!
# Comparing supported interpretations before and after a possible change

All comparisons are made on the actual actions with their respective
supports. A pending verdict at the empty prefix exhibits a pair that
the receiving map identifies. Such a pair witnesses failure of
cancellation and gives an effective sequence for which no complete
negative recognizer exists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.ArrowEquality

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.DelayedDiagram (identified signal not_enumerable)
open PrefixVerdicts (Verdict)
open PrefixTopology (answer)

universe u

variable {C : Type u} [Category.{0} C] (t : ArrowEquality C) {A B D : C}

def decideAt {f g : A ⟶ B} (a : t.Support f) (b : t.Support g) : Decidable (f = g) :=
  decidable_of_iff (t.compare a b) (t.exact a b)

variable (a b : t.Arrow A B) (e : t.Arrow B D)

def delayed (events : List Bool) : Verdict :=
  let _ := t.decideAt a.2 b.2
  let _ := t.decideAt (t.combine a.2 e.2) (t.combine b.2 e.2)
  DelayedComparison.classify a.1 b.1 e.1 events

theorem delayed_exact (x : ℕ → Bool) (n : ℕ) :
    answer {y | identified e.1 a.1 b.1 y} x n =
      some (t.delayed a b e ((List.range n).map x)) := by
  let _ := t.decideAt a.2 b.2
  let _ := t.decideAt (t.combine a.2 e.2) (t.combine b.2 e.2)
  exact DelayedComparison.classify_exact a.1 b.1 e.1 x n

theorem pending_iff : t.delayed a b e [] = .pending ↔ a.1 ≠ b.1 ∧ a.1 ≫ e.1 = b.1 ≫ e.1 := by
  unfold delayed DelayedComparison.classify
  dsimp only
  split
  · rename_i same
    simp [same]
  · rename_i different
    split
    · rename_i equal
      simp [different,equal]
    · rename_i apart
      simp [apart]

theorem obstruction (pending : t.delayed a b e [] = .pending) :
    ¬ Mono e.1 ∧ ¬ REPred (fun c => ¬ identified e.1 a.1 b.1 (signal c)) := by
  obtain ⟨different,merged⟩ := (t.pending_iff a b e).mp pending
  exact ⟨fun mono => different ((cancel_mono e.1).mp merged),not_enumerable _ _ _ different merged⟩

#print axioms delayed_exact
#print axioms obstruction

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.ArrowEquality
