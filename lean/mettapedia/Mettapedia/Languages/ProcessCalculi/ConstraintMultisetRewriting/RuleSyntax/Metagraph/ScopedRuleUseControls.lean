module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUse
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualBindingControls

/-! # Two binder stacks in the same root
The right-hand body is captured, then used under the left-hand pair of
binders with its parameters reversed. This is one local use, not a global
rename or substitution into both copies. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUse.Tests
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open ContextualBinding.Controls
open Mettapedia.OSLF.Binding.PartTransfer

local instance : DecidableEq base.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq extended.Srt := inferInstanceAs (DecidableEq Unit)

def lam {Γ : Ctx base} (t : Term extended (()::Γ) ()) : Term extended Γ () :=
  .op (.inl .lam) (.cons t .nil)

abbrev two : Ctx base := [(),()]
def inner : Term extended two () := pair (.var .zero) (.var (.succ .zero))
def swapped : Term extended two () := pair (.var (.succ .zero)) (.var .zero)
def both : Term extended [] () := pair (lam (lam inner)) (lam (lam inner))
def desired : Term extended [] () := pair (lam (lam swapped)) (lam (lam inner))
def entire : Spine extended two two := .cons (.var .zero) (.cons (.var (.succ .zero)) .nil)
def reverse_ : Spine extended two two := .cons (.var (.succ .zero)) (.cons (.var .zero) .nil)
def repeats : Spine extended two two := .cons (.var .zero) (.cons (.var .zero) .nil)
def compound : Spine extended two two := .cons inner (.cons (.var .zero) .nil)
def firstOnly : Spine extended [()] two := .cons (.var .zero) .nil

theorem swap_across_binders :
    (run? fId both [1,0,0] both [0,0,0] entire reverse_).map Prod.snd = some desired := by rfl

theorem original_and_destination_differ : both ≠ desired := by
  intro h; cases h

theorem use_may_repeat_or_compute :
    move? entire repeats inner = some (pair (.var .zero) (.var .zero)) ∧
    move? entire compound inner = some (pair inner (.var .zero)) := ⟨rfl,rfl⟩

theorem illegal_capture_refused :
    (run? fId both [1,0,0] both [0,0,0] repeats entire).isNone ∧
    (run? fId both [1,0,0] both [0,0,0] compound entire).isNone ∧
    (move? firstOnly firstOnly inner).isNone := ⟨rfl,rfl,rfl⟩

theorem wrong_scope_or_port_refused :
    (run? fId both [1] both [0,0,0] entire reverse_).isNone ∧
    (run? fId both [2] both [0,0,0] entire reverse_).isNone := ⟨rfl,rfl⟩

theorem shared_body_principal :
    (ContextualFamilies.action declaration two ()).Principal
      [(.op (.inr (.mk fId)) entire,inner)] (ContextualBinding.answer fId inner) :=
  principal (S := base) fId entire inner (by rfl)

theorem self_reference_refused : (match? fId entire (generator declaration fId)).isNone := by rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUse.Tests
