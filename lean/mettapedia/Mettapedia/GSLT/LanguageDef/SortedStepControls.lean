module

public import Mettapedia.GSLT.LanguageDef.SortedStep
public import Mettapedia.GSLT.LanguageDef.OpenSortedEquationInstance
public import Mettapedia.GSLT.LanguageDef.WellSortedFillInversion
public import Mettapedia.GSLT.LanguageDef.WellSortedOccurrenceReplacement
public import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseSemantics
public import Mettapedia.OSLF.MeTTaIL.GeneralRuleBindingInference

/-!
# Controls for sorted rewriting

Positive and negative controls for `SortedRewriting`, all kernel-checked:

* a rule that splices a bag rest into a vector has no schema typing; the raw
  step takes an object term to a pattern with an open tail, which then steps on,
  and no sorted step reaches it; its well-typed sibling has a sorted step;
* a rule that moves a variable under a further binder: the scope-correct
  applier lifts the captured value, the depth-blind applier does not, and the
  sorted step reaches only the lifted term; the closed discipline accepts no
  instance of the rule at all;
* the reflective-calculus communication rule with its rest declared: the
  received body is an open body, typed in the scope of the input binder;
* a rule shaped like CHR's RestoreCons, whose rest is bound by a step premise
  and spliced: a sorted step when the premise yields a bag, none when it yields
  a vector;
* in an open free context, a free atom of collection type at a rest is sorted
  but not spliceable;
* a rule whose left side is a bare collection steps from a source of collection
  type at the constructor's sort, so a step's sort is its index;
* `x = Box(x)`, sorted at the root, placed in a bag-typed argument: the
  permissive closure leaves the carrier, no typed path does, and the same
  equation at the argument of sort `P` is a typed-place step;
* an authored unit law and the derived unit law inside a lambda body, with the
  value of the variable the bound variable, which the closed discipline
  rejects;
* the singleton law at the algebra's category but not at the raw bag sort, and
  the empty bag as the unit only at the category.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SortedRewritingControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedBindings BinderScope)
open Mettapedia.GSLT.LanguageDef.SortedRewriting

/-- The empty relation environment's base evaluator. -/
abbrev base : BasePremiseEvaluator := engineBasePremises RelationEnv.empty

/-! ## A bag rest spliced into a vector -/

def elementSort : TypeExpr := .base "P"

def bagType : TypeExpr := .collection .hashBag elementSort

/-- `f({x | r}) ~> g([x | r])`: the bag rest `r` used as a vector rest. -/
def junkRule : RewriteRule where
  name := "Junk"
  typeContext := [("x", elementSort), ("r", bagType)]
  premises := []
  left := .apply "f" [.collection .hashBag [.fvar "x"] (some "r")]
  right := .apply "g" [.collection .vec [.fvar "x"] (some "r")]

/-- `g([y]) ~> h(y)`. -/
def collapseRule : RewriteRule where
  name := "Collapse"
  typeContext := [("y", elementSort)]
  premises := []
  left := .apply "g" [.collection .vec [.fvar "y"] none]
  right := .apply "h" [.fvar "y"]

/-- `f({x | r}) ~> k({x | r})`: the same rest at its own kind. -/
def keepRule : RewriteRule where
  name := "Keep"
  typeContext := [("x", elementSort), ("r", bagType)]
  premises := []
  left := .apply "f" [.collection .hashBag [.fvar "x"] (some "r")]
  right := .apply "k" [.collection .hashBag [.fvar "x"] (some "r")]

def junkLanguage : LanguageDef.Source where
  name := "SortedRewritingJunk"
  types := [{ name := "P" }]
  terms := [
    { label := "a", category := "P", params := [], syntaxPattern := [.terminal "a"] },
    { label := "b", category := "P", params := [], syntaxPattern := [.terminal "b"] },
    { label := "f", category := "P", params := [.simple "xs" bagType],
      syntaxPattern := [.terminal "f", .nonTerminal "xs"],
      collectionRepresentation := .wrapped },
    { label := "g", category := "P", params := [.simple "ys" (.collection .vec elementSort)],
      syntaxPattern := [.terminal "g", .nonTerminal "ys"],
      collectionRepresentation := .wrapped },
    { label := "h", category := "P", params := [.simple "y" elementSort],
      syntaxPattern := [.terminal "h", .nonTerminal "y"] },
    { label := "k", category := "P", params := [.simple "xs" bagType],
      syntaxPattern := [.terminal "k", .nonTerminal "xs"],
      collectionRepresentation := .wrapped }]
  equations := []
  rewrites := [junkRule, collapseRule, keepRule]

theorem junkLanguage_valid : junkLanguage.validate = [] := by decide_cbv

def atomA : Pattern := .apply "a" []

def atomB : Pattern := .apply "b" []

/-- `f({a, b})`. -/
def bagSource : Pattern := .apply "f" [.collection .hashBag [atomA, atomB] none]

/-- `g([a | r])`: the rule's own rest name left in an open tail. -/
def openVector : Pattern := .apply "g" [.collection .vec [atomA] (some "r")]

def junkBindings : Bindings := [("r", .collection .hashBag [atomB] none), ("x", atomA)]

theorem bagSource_object : OpenPatternWellSorted junkLanguage FreeTypeContext.empty []
    elementSort bagSource := by
  have typed := (RestAwareTyping.checkSchemaHasType_sound
    (language := junkLanguage) (free := FreeTypeContext.empty) (bound := [])
    (pattern := bagSource) (expected := elementSort) (by decide +kernel)).forget
  exact ⟨typed, by decide +kernel, by decide +kernel, typed.isWellScopedAt⟩

/-- **Negative.**  The rule has no schema typing: its rest is declared a bag and
used at a vector. -/
theorem junkRule_untyped : ¬ RestAwareTyping.RewriteHasType junkLanguage junkRule := by
  rintro ⟨type, _, rightTyped⟩
  change RestAwareTyping.HasType junkLanguage (FreeTypeContext.ofList junkRule.typeContext) []
    (.apply "g" [.collection .vec [.fvar "x"] (some "r")]) type at rightTyped
  generalize shape : (Pattern.apply "g" [.collection .vec [.fvar "x"] (some "r")]) = pattern
    at rightTyped
  cases rightTyped with
  | @constructor _ rule arguments _ _ argumentsTyped =>
      injection shape with _ argumentsEq
      subst argumentsEq
      generalize rule.params = parameters at argumentsTyped
      cases argumentsTyped with
      | cons _ _ argumentTyped _ =>
          obtain ⟨_, declared⟩ := argumentTyped.restDeclared
          simp [junkRule, bagType, FreeTypeContext.ofList] at declared
  | bvar => cases shape
  | fvar => cases shape
  | lambda => cases shape
  | multiLambda => cases shape
  | subst => cases shape
  | collection => cases shape
  | collectionConstructor => cases shape

theorem junkRule_fails_check : RestAwareTyping.checkRewriteHasType junkLanguage junkRule = false := by
  decide +kernel

/-- **Negative.**  The raw step takes the object term `f({a, b})` to `g([a | r])`. -/
theorem raw_step_to_openVector : Step base junkLanguage bagSource openVector :=
  ⟨1, .rule (rule := junkRule) (initialBindings := junkBindings) (finalBindings := junkBindings)
    (by simp [junkLanguage]) (by decide +kernel) (.nil _) (by decide +kernel)⟩

theorem openVector_not_object : isObjectPattern openVector = false := by decide +kernel

/-- **Negative.**  The non-term steps on: `g([a | r]) ~> h(a)`. -/
theorem raw_step_from_openVector : Step base junkLanguage openVector (.apply "h" [atomA]) :=
  ⟨1, .rule (rule := collapseRule) (initialBindings := [("y", atomA)])
    (finalBindings := [("y", atomA)]) (by simp [junkLanguage]) (by decide +kernel) (.nil _)
    (by decide +kernel)⟩

/-- **Negative.**  No sorted step, at any context, type, or depth, reaches it. -/
theorem no_sortedStep_to_openVector (free : FreeTypeContext) (bound : List TypeExpr)
    (type : TypeExpr) (source : Pattern) :
    ¬ SortedStep base junkLanguage free bound type source openVector := by
  intro step
  have object := (sortedStep_preserves step).2.2.1
  rw [openVector_not_object] at object
  cases object

/-- `k({a, b})`. -/
def keptBag : Pattern := .apply "k" [.collection .hashBag [atomA, atomB] none]

/-- **Positive.**  The well-typed sibling fires sortedly. -/
theorem sortedStep_keep : SortedStep base junkLanguage FreeTypeContext.empty [] elementSort
    bagSource keptBag :=
  ⟨1, .rule (rule := keepRule) (scope := BinderScope.empty) (initialBindings := junkBindings)
    (finalBindings := junkBindings) (by simp [junkLanguage]) (by decide +kernel) (.nil _)
    (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

theorem keptBag_object : OpenPatternWellSorted junkLanguage FreeTypeContext.empty [] elementSort
    keptBag :=
  sortedStep_preserves sortedStep_keep

/-! ## A variable moved under a further binder -/

def binderSort : TypeExpr := .base "T"

/-- `L1(^x. X) ~> L2(^x. ^y. X)`: the captured body moves under one more binder. -/
def deepenRule : RewriteRule where
  name := "Deepen"
  typeContext := [("X", binderSort)]
  premises := []
  left := .apply "L1" [.lambda none (.fvar "X")]
  right := .apply "L2" [.lambda none (.lambda none (.fvar "X"))]

def binderLanguage : LanguageDef.Source where
  name := "SortedRewritingBinders"
  types := [{ name := "T" }]
  terms := [
    { label := "c", category := "T", params := [], syntaxPattern := [.terminal "c"] },
    { label := "L1", category := "T",
      params := [.abstraction "body" (.arrow binderSort binderSort)],
      syntaxPattern := [.terminal "L1", .nonTerminal "body"] },
    { label := "L2", category := "T",
      params := [.abstraction "body" (.arrow binderSort (.arrow binderSort binderSort))],
      syntaxPattern := [.terminal "L2", .nonTerminal "body"] }]
  equations := []
  rewrites := [deepenRule]

theorem binderLanguage_valid : binderLanguage.validate = [] := by decide_cbv

/-- `L1(^x. x)`. -/
def identitySource : Pattern := .apply "L1" [.lambda none (.bvar 0)]

/-- `L2(^x. ^y. x)`: the body still names the binder it was matched against. -/
def liftedTarget : Pattern := .apply "L2" [.lambda none (.lambda none (.bvar 1))]

/-- `L2(^x. ^y. y)`: the depth-blind reading. -/
def depthBlindTarget : Pattern := .apply "L2" [.lambda none (.lambda none (.bvar 0))]

def deepenScope : BinderScope := fun name => if name = "X" then [binderSort] else []

def deepenBindings : Bindings := [("X", .bvar 0)]

theorem deepen_matches : matchPatternForRule binderLanguage deepenRule identitySource =
    [deepenBindings] := by decide +kernel

/-- The depth-blind applier builds the other term. -/
theorem depthBlind_application :
    applyBindings? deepenBindings deepenRule.right = some depthBlindTarget := by decide +kernel

theorem scopeCorrect_application :
    applyBindingsForRule binderLanguage deepenRule deepenBindings = liftedTarget := by
  decide +kernel

/-- Both readings are object terms of the same type: typing alone cannot tell them
apart. -/
theorem both_targets_typed :
    OpenPatternWellSorted binderLanguage FreeTypeContext.empty [] binderSort liftedTarget ∧
      OpenPatternWellSorted binderLanguage FreeTypeContext.empty [] binderSort depthBlindTarget := by
  have lifted := (RestAwareTyping.checkSchemaHasType_sound
    (language := binderLanguage) (free := FreeTypeContext.empty) (bound := [])
    (pattern := liftedTarget) (expected := binderSort) (by decide +kernel)).forget
  have blind := (RestAwareTyping.checkSchemaHasType_sound
    (language := binderLanguage) (free := FreeTypeContext.empty) (bound := [])
    (pattern := depthBlindTarget) (expected := binderSort) (by decide +kernel)).forget
  exact ⟨⟨lifted, by decide +kernel, by decide +kernel, lifted.isWellScopedAt⟩,
    ⟨blind, by decide +kernel, by decide +kernel, blind.isWellScopedAt⟩⟩

/-- **Positive.**  The sorted step, with the body typed in the scope of its input
binder, reaches the lifted term. -/
theorem sortedStep_deepen : SortedStep base binderLanguage FreeTypeContext.empty [] binderSort
    identitySource liftedTarget :=
  ⟨1, .rule (rule := deepenRule) (scope := deepenScope) (initialBindings := deepenBindings)
    (finalBindings := deepenBindings) (by simp [binderLanguage]) (by decide +kernel) (.nil _)
    (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) scopeCorrect_application⟩

/-- **Negative.**  No sorted step reaches the depth-blind term. -/
theorem no_sortedStep_to_depthBlind (free : FreeTypeContext) (bound : List TypeExpr)
    (type : TypeExpr) : ¬ SortedStep base binderLanguage free bound type identitySource
      depthBlindTarget := by
  rintro ⟨fuel, step⟩
  cases step with
  | @rule _ _ _ _ _ rule _ initial final member matched premises _ _ _ applied =>
      have ruleEq : rule = deepenRule := by
        simpa [binderLanguage] using member
      subst ruleEq
      rw [deepen_matches, List.mem_singleton] at matched
      subst matched
      cases premises
      rw [scopeCorrect_application] at applied
      exact absurd applied (by decide +kernel)

/-- **Negative.**  The closed discipline accepts no instance of the rule: the
matched body refers to the input binder. -/
theorem closed_discipline_rejects_deepen :
    ¬ SortedBindings binderLanguage FreeTypeContext.empty [] BinderScope.empty
      deepenRule.typeContext deepenBindings := by
  intro sorted
  have typed := (sorted "X" binderSort (by simp [deepenRule])).1
  exact bvar_not_typed_in_empty (by simpa [deepenBindings, applyBindings] using typed)

/-- The boundary pair of `Match.binderDepth_conservative_boundary`, read as a
rule at the root: `^x. X ~> ^x. ^y. X`. -/
def bareDeepenRule : RewriteRule where
  name := "BareDeepen"
  typeContext := [("x", binderSort)]
  premises := []
  left := .lambda none (.fvar "x")
  right := .lambda none (.lambda none (.fvar "x"))

def bareDeepenLanguage : LanguageDef.Source := { binderLanguage with rewrites := [bareDeepenRule] }

/-- **Negative.**  As a rule the pair changes the type of the term (`A → B` to
`A → C → B`), so it has no typing, and the depth-blind reduct `^x. ^y. y` of
`^x. x` is not a sorted step: no sorted step of the rule exists at all. -/
theorem bareDeepen_no_sortedStep (free : FreeTypeContext) (bound : List TypeExpr)
    (type : TypeExpr) (source target : Pattern) :
    ¬ SortedStep base bareDeepenLanguage free bound type source target := by
  rintro ⟨_, step⟩
  obtain ⟨rule, member, ⟨common, leftTyped, rightTyped⟩, _⟩ :=
    sortedStepAt_rule_rewriteHasType step
  have ruleEq : rule = bareDeepenRule := by simpa [bareDeepenLanguage] using member
  subst ruleEq
  change RestAwareTyping.HasType _ _ [] (.lambda none (.fvar "x")) common at leftTyped
  change RestAwareTyping.HasType _ _ [] (.lambda none (.lambda none (.fvar "x"))) common
    at rightTyped
  cases leftTyped with
  | @lambda _ _ _ domain codomain leftBody =>
      cases rightTyped with
      | lambda rightBody =>
          cases rightBody with
          | lambda innerBody =>
              cases leftBody with
              | fvar leftLookup =>
                  cases innerBody with
                  | fvar innerLookup =>
                      rw [leftLookup] at innerLookup
                      have sizes := congrArg sizeOf (Option.some.inj innerLookup)
                      simp at sizes

/-- `CA(^x:A. X) ~> CB(^x:B. X)`: a body moved under a binder of another sort. -/
def rebindRule : RewriteRule where
  name := "Rebind"
  typeContext := [("X", .base "Z")]
  premises := []
  left := .apply "CA" [.lambda none (.fvar "X")]
  right := .apply "CB" [.lambda none (.fvar "X")]

def rebindLanguage : LanguageDef.Source where
  name := "SortedRewritingRebind"
  types := [{ name := "A" }, { name := "B" }, { name := "Z" }]
  terms := [
    { label := "f", category := "Z", params := [.simple "x" (.base "A")],
      syntaxPattern := [.terminal "f", .nonTerminal "x"] },
    { label := "CA", category := "Z", params := [.abstraction "body" (.arrow (.base "A") (.base "Z"))],
      syntaxPattern := [.terminal "CA", .nonTerminal "body"] },
    { label := "CB", category := "Z", params := [.abstraction "body" (.arrow (.base "B") (.base "Z"))],
      syntaxPattern := [.terminal "CB", .nonTerminal "body"] }]
  equations := []
  rewrites := [rebindRule]

theorem rebindLanguage_valid : rebindLanguage.validate = [] := by decide_cbv

def rebindSource : Pattern := .apply "CA" [.lambda none (.apply "f" [.bvar 0])]

def rebindTarget : Pattern := .apply "CB" [.lambda none (.apply "f" [.bvar 0])]

/-- Under the binder of sort `B`, the body's variable has sort `B`, which `f`
does not accept, in every context. -/
theorem rebindTarget_untyped (free : FreeTypeContext) (bound : List TypeExpr) (type : TypeExpr) :
    ¬ HasType rebindLanguage free bound rebindTarget type := by
  intro typed
  obtain ⟨rule, member, label, _, _, arguments⟩ := hasType_apply_inversion typed
  simp only [rebindLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> simp at label
  generalize ruleParams : List.cons _ [] = parameters at arguments
  cases arguments with
  | cons _ expected bodyTyped _ =>
      cases ruleParams
      simp only [parameterType?, Option.some.injEq] at expected
      subst expected
      cases bodyTyped with
      | lambda innerTyped =>
          obtain ⟨innerRule, innerMember, innerLabel, _, _, innerArguments⟩ :=
            hasType_apply_inversion innerTyped
          simp only [rebindLanguage, List.mem_cons, List.not_mem_nil, or_false] at innerMember
          rcases innerMember with rfl | rfl | rfl <;> simp at innerLabel
          generalize innerParams : List.cons _ [] = innerParameters at innerArguments
          cases innerArguments with
          | cons _ innerExpected variableTyped _ =>
              cases innerParams
              simp only [parameterType?, Option.some.injEq] at innerExpected
              subst innerExpected
              cases variableTyped with
              | bvar lookup => simp at lookup

/-- **Negative: the static check alone does not preserve sorts.**  The rule passes
`RewriteHasType` in a validated presentation, and the raw step takes an object
term of `Z` to a pattern that is no term at all: the body's bound variable has
sort `A`, the new binder sort `B`.  The sorted step reaches no such pattern. -/
theorem rewriteHasType_does_not_preserve :
    RestAwareTyping.RewriteHasType rebindLanguage rebindRule ∧
      OpenPatternWellSorted rebindLanguage FreeTypeContext.empty [] (.base "Z") rebindSource ∧
      Step base rebindLanguage rebindSource rebindTarget ∧
      (∀ free bound type, ¬ HasType rebindLanguage free bound rebindTarget type) ∧
      ∀ free bound type, ¬ SortedStep base rebindLanguage free bound type rebindSource
        rebindTarget := by
  have sourceTyped := (RestAwareTyping.checkSchemaHasType_sound (language := rebindLanguage)
    (free := FreeTypeContext.empty) (bound := []) (pattern := rebindSource)
    (expected := .base "Z") (by decide +kernel)).forget
  refine ⟨RestAwareTyping.checkRewriteHasType_sound (by decide +kernel),
    ⟨sourceTyped, by decide +kernel, by decide +kernel, sourceTyped.isWellScopedAt⟩,
    ⟨1, .rule (rule := rebindRule) (initialBindings := [("X", .apply "f" [.bvar 0])])
      (finalBindings := [("X", .apply "f" [.bvar 0])]) (by simp [rebindLanguage])
      (by decide +kernel) (.nil _) (by decide +kernel)⟩, rebindTarget_untyped, ?_⟩
  intro free bound type step
  exact rebindTarget_untyped free bound type (sortedStep_preserves step).1

/-! ## The communication rule of the reflective calculus -/

/-- Communication with its rest declared at the parallel collection type. -/
def commTyped : RewriteRule :=
  { rhoCommRewrite with
    typeContext := rhoCommRewrite.typeContext ++ [("rest", .collection .hashBag TypeExpr.proc)] }

def rhoTyped : LanguageDef.Source := { rhoCalc with rewrites := [commTyped] }

def commScope : BinderScope := fun name => if name = "p" then [TypeExpr.name] else []

def quotedZero : Pattern := .apply "NQuote" [.apply "PZero" []]

/-- `{ for(@0){ *x } | @0!(0) }`. -/
def commSource : Pattern := .collection .hashBag [
  .apply "PInput" [quotedZero, .lambda none (.apply "PDrop" [.bvar 0])],
  .apply "POutput" [quotedZero, .apply "PZero" []]] none

/-- `{ *@0 }`. -/
def commTarget : Pattern := .collection .hashBag [.apply "PDrop" [quotedZero]] none

def commBindings : Bindings := [
  ("q", .apply "PZero" []), ("rest", .collection .hashBag [] none),
  ("p", .apply "PDrop" [.bvar 0]), ("n", quotedZero)]

/-- **Positive.**  The received body is an open body typed in the scope of the
input binder, and communication fires sortedly. -/
theorem sortedStep_comm : SortedStep base rhoTyped FreeTypeContext.empty [] TypeExpr.proc
    commSource commTarget :=
  ⟨1, .rule (rule := commTyped) (scope := commScope) (initialBindings := commBindings)
    (finalBindings := commBindings) (by simp [rhoTyped]) (by decide +kernel) (.nil _)
    (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

section ScopedCommunication

open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.GeneralPremise (Context Environment MatchingInterpretation Event)

private def commAtName : ScopedStepPremise := .root TypeExpr.name commSource commTarget

private def commAtProc : ScopedStepPremise := .root TypeExpr.proc commSource commTarget

/-- The communication judgment can discharge a premise at sort `Proc`. -/
private theorem commAtProc_holds :
    ∃ depth, SortedPremiseAt base rhoTyped FreeTypeContext.empty depth []
      (.scopedStep commAtProc) [] := by
  obtain ⟨depth, child⟩ := sortedStep_comm
  refine ⟨depth, .scopedRoot (bound := []) (candidate := commTarget) (premiseBindings := [])
    rfl (checkOpenPatternWellSorted_sound (by decide +kernel)) ?_ ?_ ?_⟩
  · have source : applyBindings [] commAtProc.source = commSource := by decide +kernel
    rw [source]
    exact child
  · decide +kernel
  · decide +kernel

private theorem commSource_not_name (bound : List TypeExpr) :
    ¬ OpenPatternWellSorted rhoTyped FreeTypeContext.empty bound TypeExpr.name commSource := by
  intro formed
  have typed := formed.1
  generalize same : TypeExpr.name = sort at typed
  unfold commSource at typed
  cases typed with
  | collection => cases same
  | collectionConstructor member shape _ =>
      have category := TypeExpr.base.inj same.symm
      have nameParameters : ∀ rule ∈ rhoTyped.terms, rule.category = "Name" →
          rule.bareParams = [.simple "p" TypeExpr.proc] := by
        decide +kernel
      rw [nameParameters _ member category] at shape
      cases shape

/-- A process communication cannot discharge a premise at sort `Name`. -/
private theorem commAtName_refused (depth : Nat) :
    ¬ SortedPremiseAt base rhoTyped FreeTypeContext.empty depth [] (.scopedStep commAtName) [] := by
  intro evidence
  cases evidence with
  | scopedRoot _ formed _ _ _ =>
      have source : applyBindings [] commAtName.source = commSource := by decide +kernel
      exact commSource_not_name _ (source ▸ formed)

private def commContext : Context :=
  let rule := { commTyped with premises := [.scopedStep commAtName] }
  ⟨0, rule, Mettapedia.OSLF.MeTTaIL.GeneralRuleBindingInference.inferredSpec rule, [], 0, 0⟩

private def commEnvironment : Environment where
  language := rhoTyped
  free := FreeTypeContext.empty
  provider := ⟨[], [], []⟩
  specifications := []

/-- The scoped premise judgment requires the actual source to have the written
result sort, independently of the chosen matching interpretation. -/
private theorem commAtName_scoped_refused {Choice : Type} (meaning : MatchingInterpretation Choice)
    (final : Assignment) (event : Event Choice) :
    ¬ Mettapedia.OSLF.MeTTaIL.GeneralPremise.Interpreted.PremiseHolds meaning commEnvironment commContext
        (.scopedStep commAtName) [] final event := by
  intro held
  have formation :
      ∃ actual, instantiateAt? commContext.rule commContext.spec commContext.bound.length
        (commContext.site 0) [] commAtName.binders.length [] commAtName.source = some actual ∧
        OpenPatternWellSorted rhoTyped FreeTypeContext.empty (commAtName.binders ++ commContext.bound)
          commAtName.resultType actual := by
    cases held with
    | scopedStep input child _ _ =>
      cases child with
      | fire _ _ _ typed _ _ _ _ _ => exact ⟨_, input, typed⟩
  obtain ⟨actual, read, formed⟩ := formation
  have source : instantiateAt? commContext.rule commContext.spec commContext.bound.length
      (commContext.site 0) [] commAtName.binders.length [] commAtName.source = some commSource := by
    decide +kernel
  have same := Option.some.inj (read.symm.trans source)
  subst actual
  exact commSource_not_name [] formed

#print axioms commAtProc_holds
#print axioms commAtName_refused
#print axioms commAtName_scoped_refused

end ScopedCommunication

/-- **Negative.**  The closed discipline rejects the same instance. -/
theorem closed_discipline_rejects_comm :
    ¬ SortedBindings rhoTyped FreeTypeContext.empty [] BinderScope.empty
      commTyped.typeContext commBindings := by
  intro sorted
  have typed := (sorted "p" TypeExpr.proc (by simp [commTyped, rhoCommRewrite])).1
  have body : HasType rhoTyped FreeTypeContext.empty [] (.apply "PDrop" [.bvar 0])
      TypeExpr.proc := by
    simpa [commBindings, applyBindings] using typed
  obtain ⟨rule, _, _, _, _, arguments⟩ := hasType_apply_inversion body
  generalize rule.params = parameters at arguments
  cases arguments with
  | cons _ _ argumentTyped _ => exact bvar_not_typed_in_empty argumentTyped

/-- **Negative.**  The shipped rule, whose rest is undeclared, has no typing. -/
theorem shipped_comm_untyped (scope : BinderScope) (type : TypeExpr) :
    ¬ RuleTyping rhoCalc rhoCommRewrite scope type := by
  intro typed
  obtain ⟨_, declared⟩ := (typed.left.forget captureContext_sound).restDeclared
  have declared := instanceContext_sound declared
  simp [rhoCommRewrite, FreeTypeContext.ofList] at declared

/-! ## A rest bound by a step premise -/

/-- `Cons(head, tail) ~> {head | result}` when `tail ~> result`. -/
def restoreConsRule : RewriteRule where
  name := "RestoreCons"
  typeContext := [("head", elementSort), ("tail", bagType), ("result", bagType)]
  premises := [.congruence (.fvar "tail") (.fvar "result")]
  left := .apply "Cons" [.fvar "head", .fvar "tail"]
  right := .collection .hashBag [.fvar "head"] (some "result")

/-- `{a | r} ~> {b | r}`, a bag step. -/
def swapRule : RewriteRule where
  name := "Swap"
  typeContext := [("r", bagType)]
  premises := []
  left := .collection .hashBag [atomA] (some "r")
  right := .collection .hashBag [atomB] (some "r")

/-- `{a | r} ~> [b]`, a step from a bag to a vector. -/
def toVectorRule : RewriteRule where
  name := "ToVector"
  typeContext := [("r", bagType)]
  premises := []
  left := .collection .hashBag [atomA] (some "r")
  right := .collection .vec [atomB] none

/-- `{x | r} ~> Box(x)`, a bare collection read at its constructor's sort. -/
def boxRule : RewriteRule where
  name := "Box"
  typeContext := [("x", elementSort), ("r", bagType)]
  premises := []
  left := .collection .hashBag [.fvar "x"] (some "r")
  right := .apply "Box" [.fvar "x"]

def restoreLanguage : LanguageDef.Source where
  name := "SortedRewritingRestore"
  types := [{ name := "P" }]
  terms := [
    { label := "a", category := "P", params := [], syntaxPattern := [.terminal "a"] },
    { label := "b", category := "P", params := [], syntaxPattern := [.terminal "b"] },
    { label := "Bag", category := "P", params := [.simple "ps" bagType],
      syntaxPattern := [.terminal "{", .nonTerminal "ps", .terminal "}"] },
    { label := "Cons", category := "P", params := [.simple "h" elementSort, .simple "t" bagType],
      syntaxPattern := [.terminal "Cons", .nonTerminal "h", .nonTerminal "t"] },
    { label := "Box", category := "P", params := [.simple "p" elementSort],
      syntaxPattern := [.terminal "Box", .nonTerminal "p"] }]
  equations := []
  rewrites := [restoreConsRule, swapRule, toVectorRule, boxRule]

theorem restoreLanguage_valid : restoreLanguage.validate = [] := by decide_cbv

/-- `Cons(a, {a})`. -/
def consSource : Pattern := .apply "Cons" [atomA, .collection .hashBag [atomA] none]

def consInitial : Bindings := [("tail", .collection .hashBag [atomA] none), ("head", atomA)]

def swapBindings : Bindings := [("r", .collection .hashBag [] none)]

def consFinal : Bindings := ("result", .collection .hashBag [atomB] none) :: consInitial

/-- **Positive.**  The premise yields a bag, and the bag is spliced:
`Cons(a, {a}) ~> {a, b}`. -/
theorem sortedStep_restoreCons : SortedStep base restoreLanguage FreeTypeContext.empty []
    elementSort consSource (.collection .hashBag [atomA, atomB] none) := by
  have inner : SortedStepAt base restoreLanguage FreeTypeContext.empty 1 [] bagType
      (.collection .hashBag [atomA] none) (.collection .hashBag [atomB] none) :=
    .rule (rule := swapRule) (scope := BinderScope.empty) (initialBindings := swapBindings)
      (finalBindings := swapBindings) (by simp [restoreLanguage]) (by decide +kernel) (.nil _)
      (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
      (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)
  have tailValue : applyBindings consInitial (.fvar "tail") =
      .collection .hashBag [atomA] none := by decide +kernel
  have premise : SortedPremiseAt base restoreLanguage FreeTypeContext.empty 1 consInitial
      (.congruence (.fvar "tail") (.fvar "result")) consFinal :=
    .congruence (premiseBindings := [("result", .collection .hashBag [atomB] none)])
      (tailValue ▸ inner) (by decide +kernel) (by decide +kernel)
  exact ⟨2, .rule (rule := restoreConsRule) (scope := BinderScope.empty)
    (initialBindings := consInitial) (finalBindings := consFinal) (by simp [restoreLanguage])
    (by decide +kernel) (.cons premise (.nil _)) (ruleTyping_of_check (by decide +kernel))
    (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
    (by decide +kernel)⟩

/-- `{a | result}`: a vector answer cannot be spliced into the bag. -/
def openBag : Pattern := .collection .hashBag [atomA] (some "result")

/-- **Negative.**  The raw step, through the premise that yields a vector, takes
`Cons(a, {a})` to a pattern with an open tail. -/
theorem raw_restoreCons_to_openBag : Step base restoreLanguage consSource openBag := by
  have inner : StepAt base restoreLanguage 1 (.collection .hashBag [atomA] none)
      (.collection .vec [atomB] none) :=
    .rule (rule := toVectorRule) (initialBindings := swapBindings)
      (finalBindings := swapBindings) (by simp [restoreLanguage]) (by decide +kernel) (.nil _)
      (by decide +kernel)
  have tailValue : applyBindings consInitial (.fvar "tail") =
      .collection .hashBag [atomA] none := by decide +kernel
  exact ⟨2, .rule (rule := restoreConsRule) (initialBindings := consInitial)
    (finalBindings := ("result", .collection .vec [atomB] none) :: consInitial)
    (by simp [restoreLanguage]) (by decide +kernel)
    (.cons (.congruence (premiseBindings := [("result", .collection .vec [atomB] none)])
      (tailValue ▸ inner) (by decide +kernel) (by decide +kernel)) (.nil _)) (by decide +kernel)⟩

theorem no_sortedStep_to_openBag (free : FreeTypeContext) (bound : List TypeExpr)
    (type : TypeExpr) (source : Pattern) :
    ¬ SortedStep base restoreLanguage free bound type source openBag := by
  intro step
  have object := (sortedStep_preserves step).2.2.1
  exact absurd object (by decide +kernel)

/-- **Negative.**  The bindings with a vector answer are not sorted: there is no
sorted instance of the rule with them. -/
theorem vector_answer_not_sorted (free : FreeTypeContext) (bound : List TypeExpr)
    (scope : BinderScope) :
    ¬ SortedBindings restoreLanguage free bound scope restoreConsRule.typeContext
      (("result", .collection .vec [atomB] none) :: consInitial) := by
  intro sorted
  have typed := (sorted "result" bagType (by simp [restoreConsRule])).1
  have vector : HasType restoreLanguage free (scope "result" ++ bound)
      (.collection .vec [atomB] none) bagType := by
    simpa [applyBindings] using typed
  cases vector

/-! ## Open free contexts -/

/-- A free atom `s` of bag type. -/
def bagAtomContext : FreeTypeContext := fun name => if name = "s" then some bagType else none

def atomRestBindings : Bindings := [("r", .fvar "s"), ("x", atomA)]

/-- **Negative.**  In an open context the bindings are sorted, yet the rest is a
free atom and the reduct keeps an open tail: splicing needs a collection value. -/
theorem open_atom_rest_sorted_not_spliced :
    SortedBindings junkLanguage bagAtomContext [] BinderScope.empty keepRule.typeContext
        atomRestBindings ∧
      ¬ RestsSpliced keepRule.right atomRestBindings ∧
      isObjectPattern (applyBindingsForRule junkLanguage keepRule atomRestBindings) = false := by
  refine ⟨sortedBindings_of_check (by decide +kernel), ?_, by decide +kernel⟩
  intro spliced
  obtain ⟨kind, elements, valueEq⟩ := spliced "r" (by decide +kernel)
  simp [atomRestBindings, applyBindings] at valueEq

/-! ## The sort of a step is its index -/

/-- **Control for the sort equality.**  `{a}` has the bag type, and steps sortedly
at the constructor's sort `P` to `Box(a)`, which has no bag type.  The step's
index, not every type of its source, is what a step preserves. -/
theorem bare_collection_changes_sort :
    HasType restoreLanguage FreeTypeContext.empty [] (.collection .hashBag [atomA] none) bagType ∧
      SortedStep base restoreLanguage FreeTypeContext.empty [] elementSort
        (.collection .hashBag [atomA] none) (.apply "Box" [atomA]) ∧
      ¬ HasType restoreLanguage FreeTypeContext.empty [] (.apply "Box" [atomA]) bagType := by
  refine ⟨(RestAwareTyping.checkSchemaHasType_sound
      (language := restoreLanguage) (free := FreeTypeContext.empty) (bound := [])
      (pattern := .collection .hashBag [atomA] none) (expected := bagType)
      (by decide +kernel)).forget, ?_, ?_⟩
  · exact ⟨1, .rule (rule := boxRule) (scope := BinderScope.empty)
      (initialBindings := [("r", .collection .hashBag [] none), ("x", atomA)])
      (finalBindings := [("r", .collection .hashBag [] none), ("x", atomA)])
      (by simp [restoreLanguage]) (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
      (by decide +kernel)⟩
  · intro typed
    obtain ⟨_, _, _, sortEq⟩ := declared_constructor_of_hasType_apply typed
    cases sortEq

/-- **Positive control for the sort equality.**  Every rule of the junk language is
constructor-headed, so its sorted steps keep the sort of their source. -/
theorem keep_preserves_source_sort :
    OpenPatternWellSorted junkLanguage FreeTypeContext.empty [] elementSort keptBag := by
  obtain ⟨_, step⟩ := sortedStep_keep
  exact sortedStepAt_preserves_source_type junkLanguage_valid
    (by
      intro rule member
      simp only [junkLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩)
    step bagSource_object.1

/-! ## Equations read at the sort of their place -/

open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open EquationSemantics (SortedEquationInstance SortedDerivedInstance SortedEquationContextStep
  SortedEquationEquiv OpenSortedEquationInstance)

/-- `x = Box(x)` for a term `x` of sort `P`. -/
def boxEquation : Equation where
  name := "BoxIntro"
  typeContext := [("x", elementSort)]
  premises := []
  left := .fvar "x"
  right := .apply "Box" [.fvar "x"]

/-- `Hold` takes a bag and a term of `P`. -/
def holdRule : GrammarRule :=
  { label := "Hold", category := "Q", params := [.simple "ps" bagType, .simple "n" elementSort],
    syntaxPattern := [.terminal "Hold", .nonTerminal "ps", .nonTerminal "n"] }

/-- `Bag` is the bare constructor of `P` from bags. -/
def holdLanguage : LanguageDef.Source where
  name := "SortedRewritingHold"
  types := [{ name := "P" }, { name := "Q" }]
  terms := [
    { label := "a", category := "P", params := [], syntaxPattern := [.terminal "a"] },
    { label := "Bag", category := "P", params := [.simple "ps" bagType],
      syntaxPattern := [.terminal "{", .nonTerminal "ps", .terminal "}"] },
    { label := "Box", category := "P", params := [.simple "p" elementSort],
      syntaxPattern := [.terminal "Box", .nonTerminal "p"] },
    holdRule]
  equations := [boxEquation]
  rewrites := []

theorem holdLanguage_valid : holdLanguage.validate = [] := by decide_cbv

def emptyBag : Pattern := .collection .hashBag [] none

/-- The place of the first argument of `Hold`: a bag. -/
def holdContext : OneHoleContext := .apply "Hold" [] .hole [atomA]

/-- The place of the second argument of `Hold`: a term of `P`. -/
def holdSecondContext : OneHoleContext := .apply "Hold" [emptyBag] .hole []

private theorem hold_object {bound : List TypeExpr} {type : TypeExpr} (pattern : Pattern)
    (checked : RestAwareTyping.checkSchemaHasType holdLanguage FreeTypeContext.empty bound
      pattern type = true)
    (canonical : pattern.hasCanonicalBinderMetadata = true)
    (object : isObjectPattern pattern = true) :
    OpenPatternWellSorted holdLanguage FreeTypeContext.empty bound type pattern :=
  have typed := (RestAwareTyping.checkSchemaHasType_sound checked).forget
  ⟨typed, canonical, object, typed.isWellScopedAt⟩

/-- **The root discipline.**  The instance `{} = Box({})` reads `{}` at `P`, and
its binding is sorted under no binder. -/
theorem box_root_instance : OpenSortedEquationInstance FreeTypeContext.empty base holdLanguage
    emptyBag (.apply "Box" [emptyBag]) :=
  ⟨0, .forward (equation := boxEquation) (initialBindings := [("x", emptyBag)])
    (finalBindings := [("x", emptyBag)]) (List.Mem.head _) rfl (by decide +kernel)
    (.nil _) (sortedBindings_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **Negative: the permissive closure does not read the sort of the hole.**  In
`Hold({}, a)` the hole has the bag type; the generator, sorted at the root,
reads `{}` at `P`; the generated theory relates an object term of `Q` to a
pattern that is no object term of `Q`. -/
theorem equation_context_leaves_carrier :
    OpenPatternWellSorted holdLanguage FreeTypeContext.empty [] (.base "Q")
        (holdContext.fill emptyBag) ∧
      EquationSemantics.EquationEquiv base holdLanguage (holdContext.fill emptyBag)
        (holdContext.fill (.apply "Box" [emptyBag])) ∧
      ¬ OpenPatternWellSorted holdLanguage FreeTypeContext.empty [] (.base "Q")
        (holdContext.fill (.apply "Box" [emptyBag])) := by
  refine ⟨hold_object _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    Relation.EqvGen.rel _ _ (.inContext holdContext
      (Or.inl (EquationSemantics.equationInstance_of_openSortedEquationInstance
        box_root_instance))), ?_⟩
  rintro ⟨typed, _⟩
  change HasType holdLanguage FreeTypeContext.empty []
    (.apply "Hold" [.apply "Box" [emptyBag], atomA]) (.base "Q") at typed
  obtain ⟨rule, member, label, _, _, arguments⟩ := hasType_apply_inversion typed
  simp only [holdLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp [holdRule] at label
  cases arguments with
  | cons _ expected boxTyped _ =>
      simp only [parameterType?, Option.some.injEq] at expected
      subst expected
      obtain ⟨_, _, _, sortEq⟩ := declared_constructor_of_hasType_apply boxTyped
      cases sortEq

/-- **Negative: the typed-place closure keeps the carrier.**  No path of typed
steps at `Q` joins the two terms, since a typed path from an object term of `Q`
stays among object terms of `Q`. -/
theorem typed_closure_keeps_carrier :
    ¬ Relation.EqvGen (SortedEquationContextStep base holdLanguage [] (.base "Q"))
      (holdContext.fill emptyBag) (holdContext.fill (.apply "Box" [emptyBag])) := fun path =>
  equation_context_leaves_carrier.2.2
    ((sortedPath_carrier_iff path).mp equation_context_leaves_carrier.1)

/-- The second argument of `Hold` is a place of sort `P`. -/
theorem holdSecond_typedAt :
    TypedAt holdLanguage FreeTypeContext.empty atomA holdSecondContext [] (.base "Q") []
      elementSort :=
  .application (rule := holdRule) (beforeParams := [.simple "ps" bagType])
    (parameter := .simple "n" elementSort) (afterParams := [])
    (by simp [holdLanguage])
    (by rintro ⟨_, _, _, shape⟩; simp [holdRule, GrammarRule.bareParams] at shape)
    (.cons trivial rfl (.collection (.nil _ _))
      (.cons trivial rfl (hold_object atomA (by decide +kernel) rfl rfl).1 .nil))
    rfl rfl rfl (.here (hold_object atomA (by decide +kernel) rfl rfl).1)

/-- **Positive.**  The instance `a = Box(a)` at the place `[] ⊢ P`. -/
theorem box_at_P : SortedEquationInstance base holdLanguage [] elementSort atomA
    (.apply "Box" [atomA]) :=
  ⟨0, .oriented (equation := boxEquation) (orientation := .forward) (scope := BinderScope.empty)
    (initialBindings := [("x", atomA)]) (finalBindings := [("x", atomA)])
    (List.Mem.head _) rfl (hold_object atomA (by decide +kernel) rfl rfl) (by decide +kernel)
    (.nil _) (ruleTyping_of_check (by decide +kernel))
    (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
    (by decide +kernel)⟩

/-- **Positive: a typed-place step.**  `Hold({}, a) = Hold({}, Box(a))` at `Q`,
through the second argument of `Hold`, whose sort is the equation's. -/
theorem hold_second_step : SortedEquationContextStep base holdLanguage [] (.base "Q")
    (holdSecondContext.fill atomA) (holdSecondContext.fill (.apply "Box" [atomA])) :=
  .inContext holdSecondContext holdSecond_typedAt (representationCompatible_apply _ _ _ _)
    (Or.inl box_at_P)

theorem holdSecond_object : OpenPatternWellSorted holdLanguage FreeTypeContext.empty []
    (.base "Q") (holdSecondContext.fill atomA) :=
  hold_object _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Existence for the carrier theorems.**  The step's target is a carrier term
by `sortedEquationContextStep_carrier_iff`, and the step is a path of the
carrier's theory. -/
theorem objectEquations_hold :
    (objectEquations base holdLanguage [] (.base "Q")).r ⟨_, holdSecond_object⟩
      ⟨_, (sortedEquationContextStep_carrier_iff hold_second_step).mp holdSecond_object⟩ :=
  Relation.EqvGen.rel _ _ hold_second_step

/-- The same path in the disciplined theory of closed terms. -/
theorem hold_second_sortedEquivalent : SortedEquationEquiv base holdLanguage
    (holdSecondContext.fill atomA) (holdSecondContext.fill (.apply "Box" [atomA])) :=
  sortedEquationEquiv_of_objectEquations objectEquations_hold

/-! ## The sorted GSLT -/

/-- **Positive.**  The sorted step of the junk language's well-typed rule is a
rewrite of the sorted GSLT at `P`. -/
theorem objectGSLT_keep :
    (objectGSLT base junkLanguage [] elementSort).Step ⟨bagSource, bagSource_object⟩
      ⟨keptBag, keptBag_object⟩ :=
  objectGSLT_step_of_sortedStep ⟨bagSource, bagSource_object⟩ sortedStep_keep

/-- The preservation theorem for equation instances, applied. -/
theorem box_at_P_produces : OpenPatternWellSorted holdLanguage FreeTypeContext.empty []
    elementSort (.apply "Box" [atomA]) :=
  sortedEquationInstance_produces box_at_P

/-! ## Equations under a binder -/

/-- `Par(x, Zero) = x` for a term `x` of sort `P`. -/
def parUnitEquation : Equation where
  name := "ParUnit"
  typeContext := [("x", elementSort)]
  premises := []
  left := .apply "Par" [.fvar "x", .apply "Zero" []]
  right := .fvar "x"

def zeroRule : GrammarRule :=
  { label := "Zero", category := "P", params := [], syntaxPattern := [.terminal "0"] }

/-- The bags of `P`, a declared collection algebra with unit `Zero`. -/
def unitBagRule : GrammarRule :=
  { label := "PBag", category := "P", params := [.simple "ps" bagType],
    syntaxPattern := [.terminal "{", .nonTerminal "ps", .terminal "}"],
    algebra? := some { flatten := true, unit := some "Zero" } }

/-- `Lam` binds a term of `P` in a body of `P`. -/
def lamRule : GrammarRule :=
  { label := "Lam", category := "Q",
    params := [.abstraction "body" (.arrow elementSort elementSort)],
    syntaxPattern := [.terminal "Lam", .nonTerminal "body"] }

def bodyLanguage : LanguageDef.Source where
  name := "SortedRewritingBody"
  types := [{ name := "P" }, { name := "Q" }]
  terms := [
    zeroRule,
    { label := "Par", category := "P", params := [.simple "p" elementSort, .simple "q" elementSort],
      syntaxPattern := [.terminal "Par", .nonTerminal "p", .nonTerminal "q"] },
    unitBagRule,
    lamRule]
  equations := [parUnitEquation]
  rewrites := []

theorem bodyLanguage_valid : bodyLanguage.validate = [] := by decide_cbv

/-- The body of `Lam`, under one binder of sort `P`. -/
def lamBody : OneHoleContext := .apply "Lam" [] (.lambda none .hole) []

/-- `Par(#0, Zero)`: the bound variable in parallel with the unit. -/
def parUnitRedex : Pattern := .apply "Par" [.bvar 0, .apply "Zero" []]

private theorem body_typed {bound : List TypeExpr} {type : TypeExpr} (pattern : Pattern)
    (checked : RestAwareTyping.checkSchemaHasType bodyLanguage FreeTypeContext.empty bound
      pattern type = true) :
    HasType bodyLanguage FreeTypeContext.empty bound pattern type :=
  (RestAwareTyping.checkSchemaHasType_sound checked).forget

/-- The body of `Lam` is a place of sort `P` under one binder of sort `P`. -/
theorem lamBody_typedAt {redex : Pattern}
    (typed : HasType bodyLanguage FreeTypeContext.empty [elementSort] redex elementSort) :
    TypedAt bodyLanguage FreeTypeContext.empty redex lamBody [] (.base "Q") [elementSort]
      elementSort :=
  .application (rule := lamRule) (beforeParams := [])
    (parameter := .abstraction "body" (.arrow elementSort elementSort)) (afterParams := [])
    (by simp [bodyLanguage])
    (by rintro ⟨_, _, _, shape⟩; simp [lamRule, GrammarRule.bareParams] at shape)
    (.cons trivial rfl (.lambda typed) .nil) rfl rfl rfl (.lambda (.here typed))

/-- **Positive: an authored unit law inside a lambda body.**  The value of `x`
is the bound variable, typed at the hole's binder context. -/
theorem parUnit_under_binder : SortedEquationInstance base bodyLanguage [elementSort]
    elementSort parUnitRedex (.bvar 0) :=
  ⟨0, .oriented (equation := parUnitEquation) (orientation := .forward) (scope := BinderScope.empty)
    (initialBindings := [("x", .bvar 0)]) (finalBindings := [("x", .bvar 0)])
    (List.Mem.head _) rfl
    ⟨body_typed _ (by decide +kernel), by decide +kernel, by decide +kernel,
      (body_typed (bound := [elementSort]) (type := elementSort) parUnitRedex
        (by decide +kernel)).isWellScopedAt⟩
    (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
    (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
    (by decide +kernel)⟩

/-- The step that applies it, in the body of `Lam`. -/
theorem parUnit_body_step : SortedEquationContextStep base bodyLanguage [] (.base "Q")
    (lamBody.fill parUnitRedex) (lamBody.fill (.bvar 0)) :=
  .inContext lamBody (lamBody_typedAt (body_typed _ (by decide +kernel)))
    (EquationSemantics.representationCompatible_of_not_binder _
      (fun _ _ shape => Pattern.noConfusion shape)
      (fun _ _ _ shape => Pattern.noConfusion shape))
    (Or.inl parUnit_under_binder)

/-- `Lam(λ. Par(#0, Zero)) = Lam(λ. #0)` in the disciplined theory of closed
terms. -/
theorem parUnit_body_equivalent : SortedEquationEquiv base bodyLanguage
    (lamBody.fill parUnitRedex) (lamBody.fill (.bvar 0)) :=
  Relation.EqvGen.rel _ _ ⟨_, parUnit_body_step⟩

/-- **Negative: a value closed under binders cannot be the bound variable.**  The
closed discipline rejects the substitution the body needs. -/
theorem closed_discipline_rejects_body_value :
    ¬ SortedBindings bodyLanguage FreeTypeContext.empty [] BinderScope.empty
      parUnitEquation.typeContext [("x", .bvar 0)] := by
  intro sorted
  have typed := (sorted "x" elementSort (by simp [parUnitEquation])).1
  simp only [applyBindings, List.find?, BinderScope.empty_apply, List.append_nil] at typed
  cases typed with
  | bvar lookup => simp at lookup

/-- **Negative: the instance has no place outside the binder**: its source is
not a term under no binders. -/
theorem parUnit_not_at_root :
    ¬ SortedEquationInstance base bodyLanguage [] elementSort parUnitRedex (.bvar 0) := by
  intro sorted
  have scopeSafe : parUnitRedex.isWellScopedAt 0 = true := sorted.source_object.2.2.2
  exact absurd scopeSafe (by decide)

/-! ## Derived laws at the sort of their place -/

theorem unitBagRule_isAlgebra :
    EquationSemantics.AlgebraRule bodyLanguage unitBagRule .hashBag { flatten := true, unit := some "Zero" } where
  authored := by simp [bodyLanguage]
  declared := rfl
  selfSorted := ⟨"ps", rfl⟩
  unitAuthored := by
    intro unit unitEq
    obtain rfl := Option.some.inj unitEq
    exact ⟨zeroRule, by simp [bodyLanguage], rfl, rfl, rfl⟩

theorem bodyLanguage_deterministic : CollectionChoiceDeterministic bodyLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

/-- `{#0, Zero}`. -/
def unitBagRedex : Pattern := .collection .hashBag [.bvar 0, .apply "Zero" []] none

/-- **Positive: the derived unit law inside a lambda body**, at the algebra's
category, by deterministic collection choice. -/
theorem unit_law_under_binder : SortedDerivedInstance bodyLanguage [elementSort] elementSort
    unitBagRedex (.collection .hashBag [.bvar 0] none) :=
  SortedDerivedInstance.unitElim_of_hasType (rule := unitBagRule) (kind := .hashBag)
    bodyLanguage_valid bodyLanguage_deterministic unitBagRule_isAlgebra rfl (pre := [.bvar 0]) (post := [])
    (body_typed (bound := [elementSort]) (type := elementSort) unitBagRedex (by decide +kernel))

theorem unit_body_equivalent : SortedEquationEquiv base bodyLanguage
    (lamBody.fill unitBagRedex) (lamBody.fill (.collection .hashBag [.bvar 0] none)) :=
  Relation.EqvGen.rel _ _ ⟨_, .inContext lamBody
    (lamBody_typedAt (body_typed _ (by decide +kernel)))
    unit_law_under_binder.representationCompatible (Or.inr unit_law_under_binder)⟩

/-- **Positive: the singleton law at the algebra's category.**  `{{}}` is a bag
of `P` whose element is the empty bag of `P`; at `P` the algebra collapses the
singleton. -/
theorem singleton_at_category : SortedDerivedInstance bodyLanguage [] elementSort
    (.collection .hashBag [emptyBag] none) emptyBag :=
  SortedDerivedInstance.singleton_of_hasType (rule := unitBagRule) (kind := .hashBag)
    bodyLanguage_valid bodyLanguage_deterministic unitBagRule_isAlgebra rfl
    (body_typed (bound := []) (type := elementSort) (.collection .hashBag [emptyBag] none)
      (by decide +kernel))

/-- **Negative: the singleton law is no law of the raw bag sort.**  At the type
of bags of `P` the same two terms are `{∅}` and `∅`, and no derived law at that
sort relates them, though the permissive theory derives the singleton law for
them. -/
theorem singleton_not_at_bag_sort :
    EquationSemantics.DerivedInstance bodyLanguage (.collection .hashBag [emptyBag] none)
        emptyBag ∧
      HasType bodyLanguage FreeTypeContext.empty [] (.collection .hashBag [emptyBag] none)
        bagType ∧
      ¬ SortedDerivedInstance bodyLanguage [] bagType (.collection .hashBag [emptyBag] none)
        emptyBag := by
  refine ⟨EquationSemantics.derivedInstance_of_sorted singleton_at_category,
    body_typed _ (by decide +kernel), ?_⟩
  intro derived
  cases derived with
  | bagPerm _ _ permutation => exact absurd permutation.length_eq (by simp)

/-- **Negative: the empty bag is the unit only at the algebra's category.** -/
theorem emptyUnit_not_at_bag_sort :
    ¬ SortedDerivedInstance bodyLanguage [] bagType emptyBag (.apply "Zero" []) := by
  intro derived
  cases derived

end Mettapedia.GSLT.LanguageDef.SortedRewritingControls
