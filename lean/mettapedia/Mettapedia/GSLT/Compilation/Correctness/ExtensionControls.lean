module

public import Mettapedia.GSLT.Compilation.Correctness.Extensions
public import Mettapedia.GSLT.LanguageDef.DependentTypingCanary
public import Mettapedia.GSLT.LanguageDef.LF.RootedBetaEtaConversion
public import Mathlib.Tactic.FinCases

/-!
# Controls for the specialization theorem

**A stage flips a judgment.** A base stage types a sort, a base type and products into types. A second
stage adds one product rule into the sort of types, whose codomain is a formal under the product's binder.
The judgment that the product over `Star` of its own bound variable has type `Box` is refused by the base
stage and derived once the second stage is added, both by the authored rules and by the transform step of
the compiled stages (`flip_authored`, `flip_on_the_step`). The derivation instantiates the codomain formal,
declared at depth one, with the bound variable itself.

**No determinism shortcut.** With two typings of one term, the stage derives both
(`two_typings_derived`); no function of the term yields every derived typing (`no_typing_function`), so an
interpreter that returns one answer per subject answers less than the compiled stage.

**Dependent application, from the existing canary's own rules.** The dependent typing canary's
application rule has a codomain formal declared under the product's binder, and its conclusion types the
application by an explicit substitution node. With the canary's typing facts for `Refl` and `Zero`, the
stage derives that `App(Refl, Zero)` has the type `Eq(Nat, #0, #0)` with `Zero` substituted for the bound
variable, and the transform step of the compiled stage answers it (`appliedRefl_derived`,
`appliedRefl_on_the_step`). A wrong argument is refused: `App(Refl, False)` has no type, since its
application rule needs a typing of `False` and no rule gives one (`falseApplication_refused`), and the
transform step does not answer it either (`falseApplication_not_on_the_step`).

**Side conditions, solved, on the step.** The rooted beta-eta conversion calculus of LF has both kinds of
side condition: beta solves its result as the body plugged by the argument, eta solves its function as the
result weakened. Its side conditions are solvable (`lfConversion_solvable`), so the whole validated calculus
compiles: the transform step answers the beta contraction of the identity applied to `Type` and the eta
contraction of `λx:Type. Type x` (`beta_on_the_step`, `eta_on_the_step`). It refuses a beta contraction with
the wrong result (`wrongBeta_refused`, `wrongBeta_not_on_the_step`) and an eta contraction of a function that
uses the bound variable (`usedBinderEta_refused`, `usedBinderEta_not_on_the_step`).

**The whole canary compiles.** The dependent typing canary's calculus has an explicit-substitution
conversion rule. Its side conditions are solvable (`canary_solvable`), so the transform step of the whole
compiled canary answers the computed dependent type of `App(Refl, Zero)`, `Eq(Nat, Zero, Zero)`, which the
canary's own checked certificate reaches by application and then conversion
(`computedApplication_on_the_step`).

**Scope is refused.** An argument that mentions a variable not bound at its formal's depth is not a valid
argument (`dangling_argument_refused`), and a judgment with an unbound variable has no reading as an object
judgment (`dangling_judgment_unread`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ExtensionControls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleSchema RuleId)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Extensions
open RawPatterns

/-! ## The stages -/

def star : Pattern := .apply "Star" []
def box : Pattern := .apply "Box" []
def nat : Pattern := .apply "Nat" []

/-- A product: a domain and a codomain under one binder. -/
def pi (domain codomain : Pattern) : Pattern := .apply "Pi" [domain, .lambda none codomain]

/-- The typing judgment. -/
def ty (term type : Pattern) : Pattern := .apply "Ty" [term, type]

def axiomRule : RuleSchema := { id := ⟨"ax"⟩, metavariables := [], premises := [], conclusion := ty star box }

def natRule : RuleSchema := { id := ⟨"nat"⟩, metavariables := [], premises := [], conclusion := ty nat star }

/-- Products into the sort of types: the codomain formal lives under the product's binder. -/
def piStarRule : RuleSchema :=
  { id := ⟨"pi-star"⟩, metavariables := [("A", 0), ("B", 1)],
    premises := [ty (.fvar "A") star],
    conclusion := ty (pi (.fvar "A") (.fvar "B")) star }

/-- The added product rule: products into the sort of kinds. -/
def piBoxRule : RuleSchema :=
  { id := ⟨"pi-box"⟩, metavariables := [("A", 0), ("B", 1)],
    premises := [ty (.fvar "A") box],
    conclusion := ty (pi (.fvar "A") (.fvar "B")) box }

def base : List RuleSchema := [axiomRule, natRule, piStarRule]

def extended : List RuleSchema := base ++ [piBoxRule]

/-- The product over `Star` of its own bound variable, typed in the sort of kinds. -/
def flipped : Pattern := ty (pi star (.bvar 0)) box

/-! ## The stages are in the class -/

theorem base_supported : ∀ rule ∈ base, Supported rule := by
  intro rule member
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨by decide, by decide, solved_nil (by decide)⟩

theorem extended_supported : ∀ rule ∈ extended, Supported rule := by
  intro rule member
  simp only [extended, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, solved_nil (by decide)⟩

/-! ## The flip, authored -/

/-- A constant instantiates only to itself. -/
theorem instantiates_constant {formals : List (String × Nat)} {arguments : List Pattern} {depth : Nat}
    {label : String} {result : Pattern}
    (instantiated : InstantiatesAt formals arguments depth (.apply label []) result) : result = .apply label [] := by
  cases instantiated with
  | apply items =>
      cases items
      rfl

/-- The base stage concludes only its three shapes, and none of them is the flipped judgment. -/
theorem flipped_not_base : ¬ Derives base flipped := by
  intro derived
  cases derived with
  | rule index arguments premises conclusion _ _ _ instantiated _ =>
      fin_cases index
      · change InstantiatesAt [] arguments 0 (ty star box) flipped at instantiated
        cases instantiated with
        | apply items =>
            cases items with
            | cons first _ =>
                have clash := instantiates_constant first
                simp [pi, star] at clash
      · change InstantiatesAt [] arguments 0 (ty nat star) flipped at instantiated
        cases instantiated with
        | apply items =>
            cases items with
            | cons first _ =>
                have clash := instantiates_constant first
                simp [pi] at clash
      · change InstantiatesAt [("A", 0), ("B", 1)] arguments 0 (ty (pi (.fvar "A") (.fvar "B")) star) flipped
          at instantiated
        cases instantiated with
        | apply items =>
            cases items with
            | cons _ rest =>
                cases rest with
                | cons second _ =>
                    have clash := instantiates_constant second
                    simp [box] at clash

/-- The added stage derives the flipped judgment: the codomain formal, declared at depth one, is the
product's own bound variable. -/
theorem flipped_extended : Derives extended flipped := by
  have axiomDerived : Derives extended (ty star box) :=
    Derives.rule ⟨0, by decide⟩ [] [] (ty star box) rfl rfl (.nil 0)
      (.apply (.cons (.apply (.nil 0)) (.cons (.apply (.nil 0)) (.nil 0))))
      (fun _ member => by cases member)
  refine Derives.rule ⟨3, by decide⟩ [star, .bvar 0] [ty star box] flipped rfl rfl ?_ ?_ ?_
  · exact .cons (.apply (.cons (.fvar rfl) (.cons (.apply (.nil 0)) (.nil 0)))) (.nil 0)
  · exact .apply (.cons (.apply (.cons (.fvar rfl) (.cons (.lambda (.fvar rfl)) (.nil 0))))
      (.cons (.apply (.nil 0)) (.nil 0)))
  · intro premise member
    simp only [List.mem_singleton] at member
    subst member
    exact axiomDerived

/-- **The flip, authored**: refused by the base stage, derived once the product stage is added. -/
theorem flip_authored : ¬ Derives base flipped ∧ Derives extended flipped :=
  ⟨flipped_not_base, flipped_extended⟩

/-! ## The flip, on the transform step -/

/-- **The flip, on the transform step**: the flipped judgment reads as one object judgment; the transform
step of the compiled base stage does not answer it, and that of the compiled extended stage does. -/
theorem flip_on_the_step :
    ∃ judgment, objectJudgment? flipped = some judgment ∧
      ¬ ((presentation base base_supported).firings label).calls.leastModel judgment () ∧
      ((presentation extended extended_supported).firings label).calls.leastModel judgment () := by
  obtain ⟨judgment, read, answered⟩ := (specialization extended_supported flipped).mp flipped_extended
  refine ⟨judgment, read, fun refused => flipped_not_base ?_, answered⟩
  exact (specialization base_supported flipped).mpr ⟨judgment, read, refused⟩

/-! ## No determinism shortcut -/

def kind : Pattern := .apply "Kind" []

def twoTypings : List RuleSchema :=
  [{ id := ⟨"star-box"⟩, metavariables := [], premises := [], conclusion := ty star box },
   { id := ⟨"star-kind"⟩, metavariables := [], premises := [], conclusion := ty star kind }]

theorem two_typings_derived : Derives twoTypings (ty star box) ∧ Derives twoTypings (ty star kind) :=
  ⟨Derives.rule ⟨0, by decide⟩ [] [] _ rfl rfl (.nil 0)
      (.apply (.cons (.apply (.nil 0)) (.cons (.apply (.nil 0)) (.nil 0)))) (fun _ member => by cases member),
    Derives.rule ⟨1, by decide⟩ [] [] _ rfl rfl (.nil 0)
      (.apply (.cons (.apply (.nil 0)) (.cons (.apply (.nil 0)) (.nil 0)))) (fun _ member => by cases member)⟩

/-- **No function of the term yields every derived typing**: an interpreter that returns one typing per
term misses one of the two. -/
theorem no_typing_function :
    ¬ ∃ typeOf : Pattern → Pattern, ∀ term type, Derives twoTypings (ty term type) → typeOf term = type := by
  rintro ⟨typeOf, every⟩
  have first := every star box two_typings_derived.1
  have second := every star kind two_typings_derived.2
  have same : box = kind := first.symm.trans second
  simp [box, kind] at same

/-! ## Dependent application, from the canary's own rules -/

section DependentApplication

open Mettapedia.GSLT.LanguageDef.DependentTypingCanary (applicationRule zeroRule reflRule typing app context refl
  zero natural equalityBody falseTerm)

/-- The canary's dependent application rule with the two typing facts it uses. -/
def dependentStage : List RuleSchema := [reflRule, zeroRule, applicationRule]

theorem dependentStage_supported : ∀ rule ∈ dependentStage, Supported rule := by
  intro rule member
  simp only [dependentStage, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨by decide, by decide, solved_nil (by decide)⟩

/-- `App(Refl, Zero)`, typed by the explicit substitution of `Zero` into the body of the product. -/
def appliedRefl : Pattern := typing context (app refl zero) (.subst equalityBody zero)

theorem ground_instantiates {pattern : Pattern} (ground : pattern.isGroundAt 0 = true) :
    Instantiates [] [] pattern pattern :=
  instantiateSchemaAt?_eq_some_iff_instantiates.mp (instantiateSchemaAt?_eq_self_of_ground [] [] 0 pattern ground)

/-- **The stage derives the dependent application**: the codomain formal, at depth one, is the body of the
product, and the conclusion keeps the explicit substitution node. -/
theorem appliedRefl_derived : Derives dependentStage appliedRefl := by
  have reflDerived : Derives dependentStage reflRule.conclusion :=
    Derives.rule ⟨0, by decide⟩ [] [] _ rfl rfl (.nil 0) (ground_instantiates (by decide))
      (fun _ member => by cases member)
  have zeroDerived : Derives dependentStage zeroRule.conclusion :=
    Derives.rule ⟨1, by decide⟩ [] [] _ rfl rfl (.nil 0) (ground_instantiates (by decide))
      (fun _ member => by cases member)
  refine Derives.rule ⟨2, by decide⟩ [context, refl, zero, natural, equalityBody]
    [reflRule.conclusion, zeroRule.conclusion] appliedRefl (by decide) rfl ?_ ?_ ?_
  · exact .cons (.apply (.cons (.fvar rfl) (.cons (.fvar rfl)
      (.cons (.apply (.cons (.fvar rfl) (.cons (.lambda (.fvar rfl)) (.nil 0)))) (.nil 0)))))
      (.cons (.apply (.cons (.fvar rfl) (.cons (.fvar rfl) (.cons (.fvar rfl) (.nil 0))))) (.nil 0))
  · exact .apply (.cons (.fvar rfl) (.cons (.apply (.cons (.fvar rfl) (.cons (.fvar rfl) (.nil 0))))
      (.cons (.subst (.fvar rfl) (.fvar rfl)) (.nil 0))))
  · intro premise member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact reflDerived
    · exact zeroDerived

/-- **The transform step of the compiled stage answers the dependent application.** -/
theorem appliedRefl_on_the_step :
    ∃ judgment, objectJudgment? appliedRefl = some judgment ∧
      ((presentation dependentStage dependentStage_supported).firings label).calls.leastModel judgment () :=
  (specialization dependentStage_supported appliedRefl).mp appliedRefl_derived

/-- A schema application with arguments never instantiates to a constant. -/
theorem not_instantiates_constant {formals : List (String × Nat)} {arguments : List Pattern} {depth : Nat}
    {label other : String} {first : Pattern} {rest : List Pattern}
    (instantiated : InstantiatesAt formals arguments depth (.apply label (first :: rest)) (.apply other [])) :
    False := by
  cases instantiated with
  | apply items => cases items

/-- A ground schema instantiates only to itself. -/
theorem instantiates_ground {formals : List (String × Nat)} {arguments : List Pattern} {schema result : Pattern}
    (ground : schema.isGroundAt 0 = true) (instantiated : Instantiates formals arguments schema result) :
    result = schema :=
  InstantiatesAt.functional instantiated
    (instantiateSchemaAt?_eq_some_iff_instantiates.mp (instantiateSchemaAt?_eq_self_of_ground _ _ 0 _ ground))

/-- Two typing judgments that are equal type the same term. -/
theorem typing_middle {first term type first' term' type' : Pattern}
    (same : typing first term type = typing first' term' type') : term = term' := by
  simp only [typing, Pattern.apply.injEq, List.cons.injEq] at same
  exact same.2.2.1

/-- Nothing has a type at `False` in the stage: no rule concludes a typing of `False`. -/
theorem false_untyped (ctx type : Pattern) : ¬ Derives dependentStage (typing ctx falseTerm type) := by
  intro derived
  cases derived with
  | rule index arguments premises conclusion _ _ _ instantiated _ =>
      fin_cases index
      · exact absurd (typing_middle (instantiates_ground (by decide) instantiated)) (by decide)
      · exact absurd (typing_middle (instantiates_ground (by decide) instantiated)) (by decide)
      · change InstantiatesAt applicationRule.metavariables arguments 0 applicationRule.conclusion
          (typing ctx falseTerm type) at instantiated
        cases instantiated with
        | apply items =>
            cases items with
            | cons _ rest =>
                cases rest with
                | cons second _ => exact not_instantiates_constant second

/-- **A wrong argument is refused**: `App(Refl, False)` has no type, since the application rule needs a
typing of `False`. -/
theorem falseApplication_refused (type : Pattern) :
    ¬ Derives dependentStage (typing context (app refl falseTerm) type) := by
  intro derived
  cases derived with
  | rule index arguments premises conclusion _ _ instantiatedPremises instantiated derivedPremises =>
      fin_cases index
      · exact absurd (typing_middle (instantiates_ground (by decide) instantiated)) (by decide)
      · exact absurd (typing_middle (instantiates_ground (by decide) instantiated)) (by decide)
      · change InstantiatesAt applicationRule.metavariables arguments 0 applicationRule.conclusion
          (typing context (app refl falseTerm) type) at instantiated
        change InstantiatesList applicationRule.metavariables arguments applicationRule.premises premises
          at instantiatedPremises
        cases instantiated with
        | apply items =>
            cases items with
            | cons _ rest =>
                cases rest with
                | cons applied _ =>
                    cases applied with
                    | apply appliedItems =>
                        cases appliedItems with
                        | cons _ appliedRest =>
                            cases appliedRest with
                            | cons argumentItem _ =>
                                cases argumentItem with
                                | fvar argumentLookup =>
                                    cases instantiatedPremises with
                                    | cons _ tail =>
                                        cases tail with
                                        | cons secondPremise _ =>
                                            cases secondPremise with
                                            | apply premiseItems =>
                                                cases premiseItems with
                                                | cons _ premiseRest =>
                                                    cases premiseRest with
                                                    | cons premiseArgument premiseTail =>
                                                        cases premiseTail with
                                                        | cons _ premiseEnd =>
                                                            cases premiseEnd
                                                            cases premiseArgument with
                                                            | fvar premiseLookup =>
                                                                rw [argumentLookup, Option.some.injEq] at premiseLookup
                                                                subst premiseLookup
                                                                exact false_untyped _ _ (derivedPremises _
                                                                  (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- The transform step of the compiled stage does not answer the wrongly applied judgment. -/
theorem falseApplication_not_on_the_step (type : Pattern) (judgment : Judgment judgmentArity objectFrame)
    (read : objectJudgment? (typing context (app refl falseTerm) type) = some judgment) :
    ¬ ((presentation dependentStage dependentStage_supported).firings label).calls.leastModel judgment () :=
  fun answered => falseApplication_refused type
    ((specialization dependentStage_supported _).mpr ⟨judgment, read, answered⟩)

end DependentApplication

/-! ## Side conditions, solved, on the step -/

section SideConditionControls

open Mettapedia.GSLT.LanguageDef.LFRootedBetaEtaConversion (betaRule etaRule definition definition_valid app lam
  converts typeTerm kindTerm srt sortType sortKind identity betaSource etaSource)
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar instantiateBVarAt liftBVars dropBVar? dropBVarAt?)

/-- The rooted beta-eta conversion calculus of LF, validated. -/
def lfConversion : Mettapedia.GSLT.LanguageDef.ValidatedCalculusLanguageDef := ⟨definition, definition_valid⟩

/-- **Its side conditions are solvable**: beta solves its result, eta its function, and the congruences have
none. -/
theorem lfConversion_solvable :
    ∀ rule ∈ lfConversion.1.rules, Solvable rule.metavariables rule.sideConditions := by
  intro rule member
  simp only [lfConversion, definition, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- **Beta, authored**: the identity on `Type` applied to `Type` converts to `Type`, the body `#0` with `Type`
plugged in. -/
theorem beta_derived : Derives lfConversion.1.rules (converts betaSource typeTerm) := by
  refine Derives.rule ⟨0, by decide⟩ [typeTerm, .bvar 0, typeTerm, typeTerm] [] _ (by decide) ?_ (.nil 0) ?_
    (fun _ member => by cases member)
  · simp [RuleSchema.sideConditionsHold, lfConversion, definition, betaRule, RuleSideCondition.holds,
      instantiateBVar, instantiateBVarAt, liftBVars, typeTerm, srt, sortType]
  · exact .apply (.cons (.apply (.cons (.apply (.cons (.fvar rfl) (.cons (.lambda (.fvar rfl)) (.nil 0))))
      (.cons (.fvar rfl) (.nil 0)))) (.cons (.fvar rfl) (.nil 0)))

/-- **Eta, authored**: `λx:Type. Type x` converts to `Type`, whose weakening is the function. -/
theorem eta_derived : Derives lfConversion.1.rules (converts etaSource typeTerm) := by
  refine Derives.rule ⟨1, by decide⟩ [typeTerm, typeTerm, typeTerm] [] _ (by decide) ?_ (.nil 0) ?_
    (fun _ member => by cases member)
  · simp [RuleSchema.sideConditionsHold, lfConversion, definition, etaRule, RuleSideCondition.holds, dropBVar?,
      dropBVarAt?, typeTerm, srt, sortType]
  · exact .apply (.cons (.apply (.cons (.fvar rfl) (.cons (.lambda (.apply (.cons (.fvar rfl)
      (.cons (.bvar 1 0) (.nil 1))))) (.nil 0)))) (.cons (.fvar rfl) (.nil 0)))

/-- **The transform step of the compiled calculus answers the beta contraction**, with no side condition
evaluated. -/
theorem beta_on_the_step :
    ∃ judgment, objectJudgment? (converts betaSource typeTerm) = some judgment ∧
      ((presentation _ (supported_of_validated lfConversion lfConversion_solvable)).firings
        label).calls.leastModel judgment () :=
  (validated_specialization lfConversion lfConversion_solvable _).mp
    ((derivation_iff_derives lfConversion _).mpr beta_derived)

/-- **The transform step of the compiled calculus answers the eta contraction.** -/
theorem eta_on_the_step :
    ∃ judgment, objectJudgment? (converts etaSource typeTerm) = some judgment ∧
      ((presentation _ (supported_of_validated lfConversion lfConversion_solvable)).firings
        label).calls.leastModel judgment () :=
  (validated_specialization lfConversion lfConversion_solvable _).mp
    ((derivation_iff_derives lfConversion _).mpr eta_derived)

theorem betaStage_supported : ∀ rule ∈ [betaRule], Supported rule := by
  intro rule member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  exact ⟨by decide, by decide, ⟨⟨by decide, by decide⟩, by decide, by decide⟩⟩

theorem etaStage_supported : ∀ rule ∈ [etaRule], Supported rule := by
  intro rule member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  exact ⟨by decide, by decide, ⟨⟨by decide, by decide⟩, by decide, by decide⟩⟩

/-- **A beta contraction with the wrong result is refused**: the result must be the body plugged by the
argument, here `Type`, not `Kind`. -/
theorem wrongBeta_refused : ¬ Derives [betaRule] (converts betaSource kindTerm) := by
  intro derived
  cases derived with
  | rule index arguments premises conclusion valid sides _ instantiated _ =>
      fin_cases index
      change InstantiatesAt betaRule.metavariables arguments 0 betaRule.conclusion
        (converts betaSource kindTerm) at instantiated
      change argumentsValidAt betaRule.metavariables arguments = true at valid
      change RuleSchema.sideConditionsHold betaRule arguments = true at sides
      have lengths := argumentsValidAt_length valid
      cases instantiated with
      | apply items =>
          cases items with
          | cons redex rest =>
              cases rest with
              | cons result _ =>
                  cases result with
                  | fvar resultLookup =>
                      cases redex with
                      | apply redexItems =>
                          cases redexItems with
                          | cons abstraction redexRest =>
                              cases redexRest with
                              | cons argument _ =>
                                  cases argument with
                                  | fvar argumentLookup =>
                                      cases abstraction with
                                      | apply abstractionItems =>
                                          cases abstractionItems with
                                          | cons _ abstractionRest =>
                                              cases abstractionRest with
                                              | cons body _ =>
                                                  cases body with
                                                  | lambda bodyInner =>
                                                      cases bodyInner with
                                                      | fvar bodyLookup =>
                                                          have atBody := (lookup_eq_getElem? (index := 1)
                                                            (by decide) lengths rfl).symm.trans bodyLookup
                                                          have atArgument := (lookup_eq_getElem? (index := 2)
                                                            (by decide) lengths rfl).symm.trans argumentLookup
                                                          have atResult := (lookup_eq_getElem? (index := 3)
                                                            (by decide) lengths rfl).symm.trans resultLookup
                                                          simp [RuleSchema.sideConditionsHold, betaRule,
                                                            RuleSideCondition.holds, atBody, atArgument, atResult,
                                                            instantiateBVar, instantiateBVarAt, liftBVars, typeTerm,
                                                            kindTerm, srt, sortType, sortKind] at sides

/-- The transform step of the compiled beta stage does not answer the wrong result. -/
theorem wrongBeta_not_on_the_step (judgment : Judgment judgmentArity objectFrame)
    (read : objectJudgment? (converts betaSource kindTerm) = some judgment) :
    ¬ ((presentation [betaRule] betaStage_supported).firings label).calls.leastModel judgment () :=
  fun answered => wrongBeta_refused ((specialization betaStage_supported _).mpr ⟨judgment, read, answered⟩)

/-- **An eta contraction of a function that uses the bound variable is refused**, whatever the result: the
function `#0` is no weakening. -/
theorem usedBinderEta_refused (result : Pattern) :
    ¬ Derives [etaRule] (converts (lam typeTerm (app (.bvar 0) (.bvar 0))) result) := by
  intro derived
  cases derived with
  | rule index arguments premises conclusion valid sides _ instantiated _ =>
      fin_cases index
      change InstantiatesAt etaRule.metavariables arguments 0 etaRule.conclusion
        (converts (lam typeTerm (app (.bvar 0) (.bvar 0))) result) at instantiated
      change argumentsValidAt etaRule.metavariables arguments = true at valid
      change RuleSchema.sideConditionsHold etaRule arguments = true at sides
      have lengths := argumentsValidAt_length valid
      cases instantiated with
      | apply items =>
          cases items with
          | cons abstraction rest =>
              cases rest with
              | cons resultItem _ =>
                  cases resultItem with
                  | fvar resultLookup =>
                      cases abstraction with
                      | apply abstractionItems =>
                          cases abstractionItems with
                          | cons _ abstractionRest =>
                              cases abstractionRest with
                              | cons body _ =>
                                  cases body with
                                  | lambda bodyInner =>
                                      cases bodyInner with
                                      | apply applicationItems =>
                                          cases applicationItems with
                                          | cons function _ =>
                                              cases function with
                                              | fvar functionLookup =>
                                                  have atFunction := (lookup_eq_getElem? (index := 1)
                                                    (by decide) lengths rfl).symm.trans functionLookup
                                                  have atResult := (lookup_eq_getElem? (index := 2)
                                                    (by decide) lengths rfl).symm.trans resultLookup
                                                  simp [RuleSchema.sideConditionsHold, etaRule,
                                                    RuleSideCondition.holds, atFunction, atResult, dropBVar?,
                                                    dropBVarAt?] at sides

/-- The transform step of the compiled eta stage does not answer it either. -/
theorem usedBinderEta_not_on_the_step (result : Pattern) (judgment : Judgment judgmentArity objectFrame)
    (read : objectJudgment? (converts (lam typeTerm (app (.bvar 0) (.bvar 0))) result) = some judgment) :
    ¬ ((presentation [etaRule] etaStage_supported).firings label).calls.leastModel judgment () :=
  fun answered => usedBinderEta_refused result
    ((specialization etaStage_supported _).mpr ⟨judgment, read, answered⟩)

end SideConditionControls

/-! ## The whole canary -/

section WholeCanary

open Mettapedia.GSLT.LanguageDef.DependentTypingCanary (checked typing context applicationTerm computedResult
  dependent_application_accepts)

/-- **The canary's side conditions are solvable**: its explicit-substitution rule solves its result, and its
other rules have none. -/
theorem canary_solvable : ∀ rule ∈ checked.1.rules, Solvable rule.metavariables rule.sideConditions := by
  intro rule member
  simp only [checked, Mettapedia.GSLT.LanguageDef.DependentTypingCanary.definition, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- **The transform step of the whole compiled canary answers the computed dependent type** of
`App(Refl, Zero)`, from the canary's own checked certificate. -/
theorem computedApplication_on_the_step :
    ∃ judgment, objectJudgment? (typing context applicationTerm computedResult) = some judgment ∧
      ((presentation _ (supported_of_validated checked canary_solvable)).firings label).calls.leastModel
        judgment () :=
  (validated_specialization checked canary_solvable _).mp (checkRaw_soundness dependent_application_accepts)

end WholeCanary

/-! ## Scope is refused -/

/-- An argument that mentions a variable not bound at its formal's depth is not valid. -/
theorem dangling_argument_refused : argumentsValidAt [("A", 0)] [.bvar 0] = false := rfl

/-- The same argument is valid one binder down. -/
theorem bound_argument_valid : argumentsValidAt [("B", 1)] [.bvar 0] = true := rfl

/-- A judgment with an unbound variable has no reading as an object judgment. -/
theorem dangling_judgment_unread : objectJudgment? (ty (.bvar 0) box) = none := by decide

#print axioms flip_authored
#print axioms flip_on_the_step
#print axioms no_typing_function
#print axioms appliedRefl_on_the_step
#print axioms falseApplication_not_on_the_step
#print axioms beta_on_the_step
#print axioms eta_on_the_step
#print axioms wrongBeta_not_on_the_step
#print axioms usedBinderEta_not_on_the_step
#print axioms computedApplication_on_the_step

end Mettapedia.GSLT.Compilation.Correctness.ExtensionControls
