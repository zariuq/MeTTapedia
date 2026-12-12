module

public import Mettapedia.GSLT.Control.FilteredEvaluationSearch
public import Mettapedia.GSLT.Core.OperationalColimitSupportControls

/-! # A reduction first available at the next stage -/

@[expose] public section

namespace Mettapedia.GSLT.Control.FilteredEvaluationSearch.Controls
open IndexedOperational.OperationalColimits
open IndexedOperational.OperationalColimits.Controls (growing growingTheory)

def probe (n fuel : Nat) (x y : Bool) :=
  decide (x = y ∨ 0 < fuel ∧ 0 < n ∧ x = false ∧ y = true)

def test : StageTest growing := fun n x y fuel => probe n fuel x y

private theorem test_exact (n : Nat) (x y : Bool) :
    (growing.obj n).theory.MultiStep x y ↔ ∃ k, test n x y k = true := by
  constructor
  · intro path
    have characterize (a b : Bool) (walk : (growingTheory n).theory.MultiStep a b) :
        a = b ∨ 0 < n ∧ a = false ∧ b = true :=
      Mettapedia.GSLT.GSLT.MultiStep.rec (S := (growingTheory n).theory)
        (motive := fun a b _ => a = b ∨ 0 < n ∧ a = false ∧ b = true)
        (fun _ => Or.inl rfl) (fun edge _ later => by
          obtain ⟨pos,src,dst⟩ := edge
          rcases later with rfl | ⟨_,other,_⟩
          · exact Or.inr ⟨pos,src,dst⟩
          · simp_all) walk
    obtain h | h := characterize x y path
    · exact ⟨0,decide_eq_true (.inl h)⟩
    · exact ⟨1,decide_eq_true (.inr ⟨by decide,h⟩)⟩
  · rintro ⟨k,positive⟩
    obtain rfl | ⟨_,stage,src,dst⟩ := of_decide_eq_true positive
    · exact .refl _
    · exact .step ⟨stage,src,dst⟩ (.refl _)

theorem misses_at_zero : scan test (i := 0) (j := 0) false true 0 = false := by decide_cbv
theorem found_at_one : scan test (i := 0) (j := 0) false true 1 = true := by decide_cbv

theorem limit_path : (theory growing).MultiStep (inject growing 0 false) (inject growing 0 true) := by
  apply (between growing false true).mpr
  exact ⟨1,_root_.CategoryTheory.homOfLE (by decide),_root_.CategoryTheory.homOfLE (by decide),
    .step IndexedOperational.OperationalColimits.Controls.later_step (.refl _)⟩

theorem later_budgets_find_the_path : ∃ n, ∀ b ≥ n, scan test (i := 0) (j := 0) false true b = true :=
  (eventual_scan test test_exact false true).mp limit_path

end Mettapedia.GSLT.Control.FilteredEvaluationSearch.Controls
