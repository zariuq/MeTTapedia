module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains

/-! # The closed-value specialization of addressed rules
Checkable structural comparisons and literal residual rules use this frame.
It is not the frame of a language's general solver. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.ClosedValues
open Interface (Frames)
abbrev T := @Values Unit
abbrev H := fun (_ _ : Unit) => Unit
def ground : Frames T H where
  E := Eq
  equivalence _ := ⟨Eq.refl,@Eq.symm _,@Eq.trans _⟩
  act _ t := t
  id _ := ()
  comp _ _ := ()
  act_id _ := rfl
  act_comp _ _ _ := rfl
  preserves := by intro a b f s t eq; exact eq

abbrev E := Extensions.identity.{0,0,0} ground

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.ClosedValues
