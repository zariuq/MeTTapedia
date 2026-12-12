module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredAsks
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursor

/-!
# Specializing at a reached store

The poll uses the current search store, so a later publication can enter
a different partial evaluation. Non-searching configurations use the
ordinary poll. The observable source debit is unchanged.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredAsks

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition)

variable {F T V B : Type} [DecidableEq V] [DecidableEq F] [DecidableEq T] [DecidableEq B]
  (M : Matcher T V B) (A : Answers F T V B) (P : List (RuleWithCondition F T))
  (known : AskKey F T B → Bool)

def pollUsing (prepareAt : Store V → SpecializedAsks M A) : FiringCursor.Poll F T V B := fun fuel current =>
  match current.searching with
  | some (_, store) => FiringCursor.compiled M A P (prepareAt store) fuel current
  | none => FiringCursor.ordinary M A P fuel current

theorem pollUsing_exact (prepareAt : Store V → SpecializedAsks M A) :
    pollUsing M A P prepareAt = FiringCursor.ordinary M A P := by
  funext fuel current
  unfold pollUsing
  split
  · rw [FiringCursor.compiled_eq]
  · rfl

def poll : FiringCursor.Poll F T V B := pollUsing M A P (compilePrefix M A known P)

theorem poll_exact : poll M A P known = FiringCursor.ordinary M A P :=
  pollUsing_exact M A P _

end Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredAsks
