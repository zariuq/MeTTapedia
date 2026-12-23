module

public import Mettapedia.GSLT.Compilation.Correctness.IdentityPremises
public import Mettapedia.GSLT.Compilation.Correctness.ExtensionControls

/-!
# Controls for identity premises

**An unsolvable rule compiles.** A rule with two explicit substitutions that must agree on one result has
side conditions that are not solvable (`agreement_not_solvable`), so substitution cannot compile it. As two
identity premises it compiles: `Agree(λ.S(#0), Z, λ.#0, S(Z), S(Z))` is derived and answered on the
transform step (`agreed_derived`, `agreed_on_the_step`), and the same judgment with a second argument that
substitutes to `Z` instead of `S(Z)` is refused by the rule and on the step (`disagreed_refused`,
`disagreed_not_on_the_step`).

**No hypothesis.** The rooted beta-eta conversion of LF and the dependent typing canary compile through the
theorem without any side-condition hypothesis (`beta_answered`, `computedApplication_answered`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IdentityPremiseControls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleSchema RuleSideCondition)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar instantiateBVarAt liftBVars)
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open RawPatterns IdentityPremises
open Extensions (Derives derivation_iff_derives)

/-! ## An unsolvable rule -/

def zeroTerm : Pattern := .apply "Z" []

def succTerm (pattern : Pattern) : Pattern := .apply "S" [pattern]

/-- **Two substitutions that must agree on one result.** -/
def agreementRule : RuleSchema :=
  { id := ⟨"agree"⟩
    metavariables := [("first", 1), ("firstArgument", 0), ("second", 1), ("secondArgument", 0), ("result", 0)]
    premises := []
    conclusion := .apply "Agree" [.lambda none (.fvar "first"), .fvar "firstArgument",
      .lambda none (.fvar "second"), .fvar "secondArgument", .fvar "result"]
    sideConditions := [.explicitSubstitution 0 0 1 4, .explicitSubstitution 0 2 3 4] }

/-- **Its side conditions are not solvable**: both solve the result, differently. -/
theorem agreement_not_solvable : ¬ Solvable agreementRule.metavariables agreementRule.sideConditions := by
  intro solvable
  have second := solvable.agree (.explicitSubstitution 0 2 3 4)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ("result", .plug "second" "secondArgument") (by decide)
  revert second
  decide

theorem agreement_readable : ∀ rule ∈ [agreementRule], Readable rule := by
  intro rule member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- `Agree(λ.S(#0), Z, λ.#0, S(Z), S(Z))`: both substitutions give `S(Z)`. -/
def agreed : Pattern :=
  .apply "Agree" [.lambda none (succTerm (.bvar 0)), zeroTerm, .lambda none (.bvar 0), succTerm zeroTerm,
    succTerm zeroTerm]

/-- The second substitution gives `Z`, not `S(Z)`. -/
def disagreed : Pattern :=
  .apply "Agree" [.lambda none (succTerm (.bvar 0)), zeroTerm, .lambda none (.bvar 0), zeroTerm,
    succTerm zeroTerm]

theorem agreed_derived : Derives [agreementRule] agreed := by
  refine Derives.rule ⟨0, by decide⟩ [succTerm (.bvar 0), zeroTerm, .bvar 0, succTerm zeroTerm, succTerm zeroTerm]
    [] _ (by decide) ?_ (.nil 0) ?_ (fun _ member => by cases member)
  · simp [RuleSchema.sideConditionsHold, agreementRule, RuleSideCondition.holds, instantiateBVar,
      instantiateBVarAt, liftBVars, succTerm, zeroTerm]
  · exact .apply (.cons (.lambda (.fvar rfl)) (.cons (.fvar rfl) (.cons (.lambda (.fvar rfl))
      (.cons (.fvar rfl) (.cons (.fvar rfl) (.nil 0))))))

/-- **The transform step answers the agreeing instance.** -/
theorem agreed_on_the_step :
    ∃ judgment, objectJudgment? agreed = some judgment ∧
      ((presentation [agreementRule] agreement_readable).firings label).calls.leastModel (lift judgment) () :=
  (specialization agreement_readable agreed).mp agreed_derived

/-- **The disagreeing instance is refused**: its second substitution gives `Z`. -/
theorem disagreed_refused : ¬ Derives [agreementRule] disagreed := by
  intro derived
  match derived.last with
  | ⟨index, arguments, premises, ⟨valid, sides, _, instantiated⟩, _⟩ =>
      fin_cases index
      change InstantiatesAt agreementRule.metavariables arguments 0 agreementRule.conclusion disagreed
        at instantiated
      change argumentsValidAt agreementRule.metavariables arguments = true at valid
      change RuleSchema.sideConditionsHold agreementRule arguments = true at sides
      have lengths := argumentsValidAt_length valid
      cases instantiated with
      | apply items =>
          cases items with
          | cons _ rest1 =>
          cases rest1 with
          | cons _ rest2 =>
          cases rest2 with
          | cons secondItem rest3 =>
          cases rest3 with
          | cons secondArgumentItem rest4 =>
          cases rest4 with
          | cons resultItem _ =>
          cases secondItem with
          | lambda secondInner =>
          cases secondInner with
          | fvar secondLookup =>
          cases secondArgumentItem with
          | fvar secondArgumentLookup =>
          cases resultItem with
          | fvar resultLookup =>
          have atSecond := (lookup_eq_getElem? (index := 2) (by decide) lengths rfl).symm.trans secondLookup
          have atSecondArgument :=
            (lookup_eq_getElem? (index := 3) (by decide) lengths rfl).symm.trans secondArgumentLookup
          have atResult := (lookup_eq_getElem? (index := 4) (by decide) lengths rfl).symm.trans resultLookup
          simp [RuleSchema.sideConditionsHold, agreementRule, RuleSideCondition.holds, atSecond,
            atSecondArgument, atResult, instantiateBVar, instantiateBVarAt, liftBVars, succTerm,
            zeroTerm] at sides

/-- The transform step does not answer it either. -/
theorem disagreed_not_on_the_step (judgment : Judgment judgmentArity objectFrame)
    (read : objectJudgment? disagreed = some judgment) :
    ¬ ((presentation [agreementRule] agreement_readable).firings label).calls.leastModel (lift judgment) () :=
  fun answered => disagreed_refused ((specialization agreement_readable _).mpr ⟨judgment, read, answered⟩)

/-! ## No hypothesis -/

section NoHypothesis

open Mettapedia.GSLT.LanguageDef.LFRootedBetaEtaConversion (converts betaSource typeTerm)
open Mettapedia.GSLT.LanguageDef.DependentTypingCanary (checked typing context applicationTerm computedResult
  dependent_application_accepts)

/-- **The whole LF conversion calculus compiles with no hypothesis**, and its step answers beta. -/
theorem beta_answered :
    ∃ judgment, objectJudgment? (converts betaSource typeTerm) = some judgment ∧
      ((presentation _ (readable_of_validated ExtensionControls.lfConversion)).firings label).calls.leastModel
        (lift judgment) () :=
  (validated_specialization ExtensionControls.lfConversion _).mp
    ((derivation_iff_derives ExtensionControls.lfConversion _).mpr ExtensionControls.beta_derived)

/-- **The whole canary compiles with no hypothesis**, and its step answers the computed dependent type. -/
theorem computedApplication_answered :
    ∃ judgment, objectJudgment? (typing context applicationTerm computedResult) = some judgment ∧
      ((presentation _ (readable_of_validated checked)).firings label).calls.leastModel (lift judgment) () :=
  (validated_specialization checked _).mp (checkRaw_soundness dependent_application_accepts)

end NoHypothesis

#print axioms agreement_not_solvable
#print axioms agreed_on_the_step
#print axioms disagreed_not_on_the_step
#print axioms beta_answered
#print axioms computedApplication_answered

end Mettapedia.GSLT.Compilation.Correctness.IdentityPremiseControls
