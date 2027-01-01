module

public import Mettapedia.GSLT.LanguageDef.TypedOrderedPremiseExecution

/-!
# Root premise actions in ordered scoped execution

The existing root premise machine supplies freshness, relation-query and
quantified-premise results. Its output typing condition is enough to make either premise an
action on typed contextual assignments. This connects the root adapter to
the same ordered fold used by binder-local step premises. The oracle specification
is indexed by the current assignment: later root premises may consume values
produced by earlier scoped premises.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RestAwareTyping

open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.ScopedPremiseExecution
open Mettapedia.OSLF.MeTTaIL.Engine

/-- The typing condition for root outputs can depend on the assignment
available at this position in an ordered rule. -/
def RootPremiseOutputAction
    (language : LanguageDef.Source) (free : FreeTypeContext)
    (spec : RuleBindingSpec) (ambient : List TypeExpr)
    (relEnv : RelationEnv) (premise : Premise) : Prop :=
  ∀ initial root raw,
    AssignmentHasTypes language free spec ambient initial →
    projectRoot? ambient.length initial = some root →
    raw ∈ premiseStepWithEnv relEnv language root premise →
    RootOutputsHaveTypes language free ambient raw

/-- A freshness premise uses the typed root adapter inside the actual
ordered executor. It cannot silently change the context of a stored value. -/
theorem freshness_typeAction {Evidence : Type}
    (language : LanguageDef.Source) (free : FreeTypeContext)
    (rule : RewriteRule) (spec : RuleBindingSpec)
    (ambient : List TypeExpr) (oracle : StepOracle Evidence)
    (relEnv : RelationEnv) (index : Nat) (condition : FreshnessCondition)
    (outputs : RootPremiseOutputAction language free spec ambient
      relEnv (.freshness condition)) :
    PremiseTypeAction language free rule spec ambient oracle relEnv
      index (.freshness condition) := by
  intro initial final event before selected
  exact rootResults_preserves_types language free spec ambient relEnv
    index (.freshness condition) initial final event before
    (fun root raw projected found =>
      outputs initial root raw before projected found)
    selected

/-- A relation query may introduce or repeat captures. The root adapter
checks repeated values and retains both declared dependency and ambient
contexts, so its action composes with binder-local steps. -/
theorem relationQuery_typeAction {Evidence : Type}
    (language : LanguageDef.Source) (free : FreeTypeContext)
    (rule : RewriteRule) (spec : RuleBindingSpec)
    (ambient : List TypeExpr) (oracle : StepOracle Evidence)
    (relEnv : RelationEnv) (index : Nat) (relation : String)
    (arguments : List Pattern)
    (outputs : RootPremiseOutputAction language free spec ambient
      relEnv (.relationQuery relation arguments)) :
    PremiseTypeAction language free rule spec ambient oracle relEnv
      index (.relationQuery relation arguments) := by
  intro initial final event before selected
  exact rootResults_preserves_types language free spec ambient relEnv
    index (.relationQuery relation arguments) initial final event before
    (fun root raw projected found =>
      outputs initial root raw before projected found)
    selected

/-- A root query may supply values used by a subsequent binder-local step.
The selected history is the executor's history, including both premise
positions and the step evidence. -/
theorem relationQuery_then_scopedStep_preserves_types {Evidence : Type}
    (language : LanguageDef.Source) (free : FreeTypeContext)
    (rule : RewriteRule) (spec : RuleBindingSpec)
    (ambient : List TypeExpr) (oracle : StepOracle Evidence)
    (relEnv : RelationEnv) (index : Nat) (relation : String)
    (arguments : List Pattern) (step : ScopedStepPremise)
    (initial final : Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.Assignment)
    (history : List (PremiseEvent Evidence))
    (outputs : RootPremiseOutputAction language free spec ambient
      relEnv (.relationQuery relation arguments))
    (stepAction : PremiseTypeAction language free rule spec ambient
      oracle relEnv (index + 1) (.scopedStep step))
    (before : AssignmentHasTypes language free spec ambient initial)
    (selected : (final, history) ∈ runPremises oracle relEnv language
      rule spec ambient.length index
      [.relationQuery relation arguments, .scopedStep step] initial) :
    AssignmentHasTypes language free spec ambient final ∧
      history.length = 2 := by
  constructor
  · exact runPremises_preserves_assignment_types language free rule spec
      ambient oracle relEnv index
      [.relationQuery relation arguments, .scopedStep step]
      initial final history
      ⟨relationQuery_typeAction language free rule spec ambient oracle
        relEnv index relation arguments outputs, stepAction, trivial⟩
      before selected
  · simpa using runPremises_history_length oracle relEnv language rule spec
      ambient.length index [.relationQuery relation arguments, .scopedStep step]
      initial final history selected

/-- A quantified premise is read by the root evaluator: at each element of the
collection its body is evaluated with the parameter bound, and its output is
the projected root itself (`mem_forAllStep_iff`).  Under the same output
condition as the other root premises it is an action on typed assignments. -/
theorem forAll_typeAction {Evidence : Type}
    (language : LanguageDef.Source) (free : FreeTypeContext)
    (rule : RewriteRule) (spec : RuleBindingSpec)
    (ambient : List TypeExpr) (oracle : StepOracle Evidence)
    (relEnv : RelationEnv) (index : Nat) (collection parameter : String) (body : Premise)
    (outputs : RootPremiseOutputAction language free spec ambient
      relEnv (.forAll collection parameter body)) :
    PremiseTypeAction language free rule spec ambient oracle relEnv
      index (.forAll collection parameter body) := by
  intro initial final event before selected
  exact rootResults_preserves_types language free spec ambient relEnv
    index (.forAll collection parameter body) initial final event before
    (fun root raw projected found =>
      outputs initial root raw before projected found)
    selected

#print axioms freshness_typeAction
#print axioms relationQuery_typeAction
#print axioms relationQuery_then_scopedStep_preserves_types
#print axioms forAll_typeAction

end Mettapedia.GSLT.LanguageDef.RestAwareTyping
