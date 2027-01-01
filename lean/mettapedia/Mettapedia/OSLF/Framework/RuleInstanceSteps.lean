module

public import Mettapedia.OSLF.Framework.CongruenceInstanceSteps

/-!
# Every instance of a plain rule is a step

A step of a language with plain rules is a rule whose left side matches the
source.  Conversely, when both sides of a rule are matched exactly and the
right side mentions no variable that the left side does not, every
instantiation of the left side steps to the same instantiation of the right
side.  A plain rule with match-correct sides is admissible with nothing to
settle, so this is the plain case of firing an admissible rule
(`CongruenceInstances.step_of_admissible_instance`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ContextualStep

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Framework.PredFiniteSufficient
open Mettapedia.OSLF.Framework.CongruenceInstances
open Mettapedia.GSLT.Compilation.Uniform.OrderedMatching (Settled)
open Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances (BagSettled)

/-- **Every instance of a plain rule is a step.** -/
theorem step_of_instance {relEnv : RelationEnv} {lang : LanguageDef.Source} (plain : PlainRules lang)
    {rule : RewriteRule} (member : rule ∈ lang.rewrites)
    (leftExact : isMatchCorrectAux rule.left = true)
    (rightExact : isMatchCorrectAux rule.right = true)
    (bound : ∀ name ∈ freeVars rule.right, name ∈ freeVars rule.left)
    (bindings : Bindings) :
    Step (engineBasePremises relEnv) lang (applyBindings bindings rule.left)
      (applyBindings bindings rule.right) := by
  obtain ⟨noPremises, aligned⟩ := plain rule member
  obtain ⟨leftPlain, leftVectors, leftBags, leftNames⟩ := matchCorrect_shape _ leftExact
  obtain ⟨-, -, -, rightNames⟩ := matchCorrect_shape _ rightExact
  refine step_of_admissible_instance member ?_ ⟨by simp [leftVectors, Settled], by simp [leftBags, BagSettled]⟩
    (by simp [noPremises]) (by simp [noPremises])
  simp only [Admissible, leftPlain, aligned, noPremises, ScopedPremises, leftNames, rightNames, Bool.true_and,
    List.all_eq_true, decide_eq_true_eq]
  exact bound

end Mettapedia.OSLF.MeTTaIL.ContextualStep
