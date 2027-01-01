module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution
public meta import Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
public import Mettapedia.OSLF.MeTTaIL.ContextualStep
public meta import Mettapedia.OSLF.MeTTaIL.ContextualStep
public import Mettapedia.OSLF.MeTTaIL.Engine
public meta import Mettapedia.OSLF.MeTTaIL.Engine
public import Mettapedia.OSLF.MeTTaIL.ReferenceStep
public meta import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-!
# Controls: the reference step relation

- **In place.** `Lam (λ. x) ~> Lam (λ. y) if x ~> y` steps a body as an open term: `λx. (λy. y) x`
  steps to `λx. x`, as in the least contextual relation.
- **Explicit binders.** The same rule with the body under a premise-local binder also steps in the
  reference relation. The least contextual relation refuses premises with binders.
- **Quantified premises.** `AllOk {xs…} ~> Ok if ∀ x ∈ xs, ok x` fires on a bag of `A`s and `B`s, and
  not on a bag holding `Bad`. The least contextual relation and the root executor read the quantified
  premise alike, and the rule is aligned, so the two relations agree on it.
- **Compound sources.** `Lam (λ. G x) ~> Lam (λ. y) if G x ~> y` steps a term holding `x` at depth zero,
  shallower than `x`'s capture. The reference relation lowers `x`'s value to the source's depth: `λx. G c`
  steps to `λx. H c`, and `λx. G x` takes no step, its value naming the binder it would leave. The least
  contextual relation copies the value and steps `λx. G x` to `λx. H x`: the relations differ, and the rule is
  not aligned.
- **Scopes.** `Lam (λ. x) ~> Lam (λ. Lam (λ. y)) if x ~> y` places the stepped body one binder deeper.
  The reference relation lifts it, so the body's variable still names the outer binder; the least
  contextual relation leaves it unshifted, and the inner binder captures it.
- **Equations under binders.** `Shift x = Lam (λ. x)` moves its metavariable under a binder. Its
  instance at `Shift #0` is `Lam (λ. #1)` in the reference relation; the canonical plain instantiation
  gives `Lam (λ. #0)`, captured. The equation is not aligned.
- **Quantified parameters under binders.** `Lam (λ. {...xs}) ~> Ok if ∀ x ∈ xs, x ~> y` under two
  premise-local binders: the element `#0` of a bag captured under one binder is stepped as `#1`, so
  it still names the binder above the bag. A collection captured at the root and read in place is not
  shifted; an empty collection satisfies the premise; a collection with a rest variable has no
  elements to quantify over, and the rule does not fire.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStepControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep

def termSort : TypeExpr := .base "Term"

def lam (body : Pattern) : Pattern := .apply "Lam" [.lambda none body]
def app (function argument : Pattern) : Pattern := .apply "App" [function, argument]
def ok : Pattern := .apply "Ok" []

def beta : RewriteRule :=
  { name := "Beta", typeContext := [], premises := [],
    left := app (lam (.fvar "body")) (.fvar "argument"),
    right := .subst (.fvar "body") (.fvar "argument") }

/-- A body steps where it is: a congruence premise whose source was captured under the binder. -/
def lamBody : RewriteRule :=
  { name := "LamBody", typeContext := [], premises := [.congruence (.fvar "x") (.fvar "y")],
    left := lam (.fvar "x"), right := lam (.fvar "y") }

/-- A body step under one premise-local binder. -/
def bodyStep : ScopedStepPremise where
  binders := [termSort]
  resultType := termSort
  source := .fvar "x"
  target := .fvar "y"

/-- The same rule with the body under a premise-local binder. -/
def lamScoped : RewriteRule :=
  { name := "LamScoped", typeContext := [], premises := [.scopedStep bodyStep],
    left := lam (.fvar "x"), right := lam (.fvar "y") }

/-- A stepped body placed one binder deeper. -/
def lamDeeper : RewriteRule :=
  { name := "LamDeeper", typeContext := [], premises := [.congruence (.fvar "x") (.fvar "y")],
    left := lam (.fvar "x"), right := lam (lam (.fvar "y")) }

def lambdaWith (rule : RewriteRule) : LanguageDef.Source :=
  { name := "Lambda", types := ["Term"], terms := [], equations := [], rewrites := [beta, rule] }

/-- `λx. (λy. y) x`. -/
def underBinder : Pattern := lam (app (lam (.bvar 0)) (.bvar 0))

/-- A listed target is a step. -/
theorem step_of_mem_targets {relEnv : RelationEnv} {language : LanguageDef.Source} {fuel : ℕ} {source target : Pattern}
    (listed : target ∈ (stepsAt relEnv language fuel source).map (·.2)) : Fixed.Step relEnv language source target := by
  obtain ⟨⟨witness, _⟩, member, rfl⟩ := List.mem_map.mp listed
  exact ⟨witness, stepValid_of_mem_stepsAt relEnv language member⟩

/-! ## In place -/

#guard (stepsAt RelationEnv.empty (lambdaWith lamBody) 2 underBinder).map (·.2) == [lam (.bvar 0)]
#guard ContextualStep.reducts (lambdaWith lamBody) 2 underBinder == [lam (.bvar 0)]

/-- **A body steps in place**: `λx. (λy. y) x` steps to `λx. x`. -/
theorem body_steps_in_place : Fixed.Step RelationEnv.empty (lambdaWith lamBody) underBinder (lam (.bvar 0)) :=
  step_of_mem_targets (fuel := 2) (by decide +kernel)

/-- `LamBody` is aligned, so on this language the reference relation is the least contextual one. -/
theorem lamBody_profile : ReferenceProfile (lambdaWith lamBody) := by
  intro rule member
  simp only [lambdaWith, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide +kernel

/-! ## Explicit binders -/

#guard (stepsAt RelationEnv.empty (lambdaWith lamScoped) 2 underBinder).map (·.2) == [lam (.bvar 0)]
#guard ContextualStep.reducts (lambdaWith lamScoped) 2 underBinder == []

/-- **A body under a premise-local binder steps.** -/
theorem body_steps_under_binder : Fixed.Step RelationEnv.empty (lambdaWith lamScoped) underBinder (lam (.bvar 0)) :=
  step_of_mem_targets (fuel := 2) (by decide +kernel)

/-- The least contextual relation has no steps from `λx. (λy. y) x` when the body step has a binder:
`Beta` does not match, and the premise with a binder yields nothing. -/
theorem contextual_binder_scope_empty (fuel : ℕ) :
    ContextualStep.rewriteAt (ContextualStep.engineBasePremises RelationEnv.empty) (lambdaWith lamScoped) fuel
      underBinder = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have betaUnmatched : Match.matchPattern beta.left underBinder = [] := by decide +kernel
    have scopedRefused : ∀ (language : LanguageDef.Source) (recursive : Pattern → List Pattern) (bindings : Match.Bindings),
        ContextualStep.premisesUsing (ContextualStep.engineBasePremises RelationEnv.empty) language recursive
          lamScoped.premises bindings = [] := by
      intro language recursive bindings
      simp [lamScoped, bodyStep, ContextualStep.premisesUsing, ContextualStep.premiseStepUsing]
    simp [ContextualStep.rewriteAt, lambdaWith, ContextualStep.applyRuleUsing, betaUnmatched, scopedRefused]

/-- **The least contextual relation refuses it.** -/
theorem contextual_refuses_binder_scope :
    ¬ ContextualStep.Step (ContextualStep.engineBasePremises RelationEnv.empty) (lambdaWith lamScoped) underBinder
      (lam (.bvar 0)) := by
  rintro ⟨fuel, step⟩
  have listed := ContextualStep.mem_rewriteAt_iff_stepAt.mpr step
  rw [contextual_binder_scope_empty fuel] at listed
  cases listed

/-! ## Quantified premises -/

/-- `AllOk {xs…} ~> Ok` when every element is ok. -/
def allOk : RewriteRule :=
  { name := "AllOk", typeContext := [],
    premises := [.forAll "xs" "x" (.relationQuery "ok" [.fvar "x"])],
    left := .apply "AllOk" [.collection .hashBag [] (some "xs")], right := ok }

def okLanguage : LanguageDef.Source :=
  { name := "Ok", types := ["Term"], terms := [], equations := [], rewrites := [allOk] }

/-- `A` and `B` are ok; nothing else is. -/
def okRelation : RelationEnv where
  tuples relation arguments :=
    if relation = "ok" ∧ (arguments = [.apply "A" []] ∨ arguments = [.apply "B" []]) then [arguments] else []

def allOkOf (elements : List Pattern) : Pattern := .apply "AllOk" [.collection .hashBag elements none]

def letterA : Pattern := .apply "A" []
def letterB : Pattern := .apply "B" []
def bad : Pattern := .apply "Bad" []

#guard (stepsAt okRelation okLanguage 1 (allOkOf [letterA, letterB, letterA])).map (·.2) == [ok]
#guard (stepsAt okRelation okLanguage 1 (allOkOf [letterA, bad])).isEmpty
#guard ContextualStep.reductsUsing okRelation okLanguage 1 (allOkOf [letterA, letterB]) == [ok]
#guard ContextualStep.reductsUsing okRelation okLanguage 1 (allOkOf [letterA, bad]) == []
#guard Engine.rewriteStepWithPremisesUsing okRelation okLanguage (allOkOf [letterA, letterB]) == [ok]

/-- **Every element is ok, so the bag steps.** -/
theorem all_ok_steps : Fixed.Step okRelation okLanguage (allOkOf [letterA, letterB, letterA]) ok :=
  step_of_mem_targets (fuel := 1) (by decide +kernel)

/-- The quantified premise's body is a relation query, so `AllOk` is aligned. -/
theorem okLanguage_profile : ReferenceProfile okLanguage := by
  intro rule member
  simp only [okLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  decide +kernel

/-- The quantified premise's body reads a relation, so the premise is non-contextual. -/
theorem okLanguage_noncontextual :
    ∀ rule ∈ okLanguage.rewrites, ContextualStep.NoncontextualPremises rule.premises := by
  intro rule member
  simp only [okLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  exact .forAll (.relationQuery .nil) .nil

/-- **The least contextual relation takes the same step.** -/
theorem all_ok_contextual :
    ContextualStep.Step (ContextualStep.engineBasePremises okRelation) okLanguage
      (allOkOf [letterA, letterB, letterA]) ok :=
  (contextualStep_iff_step okRelation okLanguage okLanguage_profile).mpr all_ok_steps

/-- **A bag holding `Bad` takes no step**: `Bad` is not ok, so the body fails at one element. -/
theorem bad_no_contextual_step (target : Pattern) :
    ¬ ContextualStep.Step (ContextualStep.engineBasePremises okRelation) okLanguage
      (allOkOf [letterA, bad]) target := by
  intro stepped
  obtain ⟨rule, member, initial, matched, final, premises, _⟩ :=
    (ContextualStep.step_iff_rootStep_of_noncontextualRules okLanguage_noncontextual).mp stepped
  have refused : ∀ rule ∈ okLanguage.rewrites,
      ∀ initial ∈ ReflectiveCanonical.matchPatternForRule okLanguage rule (allOkOf [letterA, bad]),
        Engine.applyPremisesWithEnv okRelation okLanguage rule.premises initial = [] := by
    decide +kernel
  rw [refused rule member initial matched] at premises
  cases premises

/-- **The reference relation agrees on the negative.** -/
theorem bad_no_step (target : Pattern) : ¬ Fixed.Step okRelation okLanguage (allOkOf [letterA, bad]) target :=
  fun stepped => bad_no_contextual_step target
    ((contextualStep_iff_step okRelation okLanguage okLanguage_profile).mpr stepped)

/-! ## Compound sources -/

/-- `Lam (λ. G x) ~> Lam (λ. y) if G x ~> y`: the source is a term holding `x`, stepped at depth zero, shallower than
`x`'s capture under the binder. -/
def lamUnderG : RewriteRule :=
  { name := "LamUnderG", typeContext := [], premises := [.congruence (.apply "G" [.fvar "x"]) (.fvar "y")],
    left := lam (.apply "G" [.fvar "x"]), right := lam (.fvar "y") }

/-- `G x ~> H x`. -/
def gToH : RewriteRule :=
  { name := "GToH", typeContext := [], premises := [], left := .apply "G" [.fvar "x"],
    right := .apply "H" [.fvar "x"] }

def compoundLanguage : LanguageDef.Source :=
  { name := "Compound", types := ["Term"], terms := [], equations := [], rewrites := [lamUnderG, gToH] }

/-- `λx. G c`: the source's value is closed. -/
def closedUnder : Pattern := lam (.apply "G" [.apply "c" []])

/-- `λx. G x`: the source's value names the binder. -/
def boundUnder : Pattern := lam (.apply "G" [.bvar 0])

/-- `LamUnderG` uses its source shallower than `x`'s capture, so it is not aligned. -/
theorem lamUnderG_not_aligned : ruleAligned lamUnderG = false := by decide +kernel

/-- **Positive control.** A closed value is lowered to the source's depth unchanged: `λx. G c` steps to
`λx. H c`. -/
theorem closed_under_steps : Fixed.Step RelationEnv.empty compoundLanguage closedUnder (lam (.apply "H" [.apply "c" []])) :=
  step_of_mem_targets (fuel := 2) (by decide +kernel)

/-- **Negative control.** A value naming the binder would leave it: the source has no instance, and the reference
relation takes no step from `λx. G x`. -/
theorem bound_under_no_step (target : Pattern) : ¬ Fixed.Step RelationEnv.empty compoundLanguage boundUnder target := by
  rw [step_iff_mem_of_enough (fuel := 1) (by decide +kernel)]
  have empty : (stepsAt RelationEnv.empty compoundLanguage 1 boundUnder).map (·.2) = [] := by decide +kernel
  rw [empty]
  exact List.not_mem_nil

/-- **The least contextual relation steps it**: it copies the value into the source, so `λx. G x` steps to
`λx. H x`. The relations differ on `LamUnderG`, so alignment asks that a compound source be used exactly at its
capture, not only no deeper. -/
theorem bound_under_contextual :
    ContextualStep.Step (ContextualStep.engineBasePremises RelationEnv.empty) compoundLanguage boundUnder
      (lam (.apply "H" [.bvar 0])) :=
  ⟨2, ContextualStep.mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩

/-- **The relations differ on `compoundLanguage`**: no alignment condition admitting `LamUnderG` gives the agreement
of the two relations. -/
theorem compound_relations_differ :
    ¬ ∀ source target,
      ContextualStep.Step (ContextualStep.engineBasePremises RelationEnv.empty) compoundLanguage source target ↔
        Fixed.Step RelationEnv.empty compoundLanguage source target :=
  fun agree => bound_under_no_step _ ((agree _ _).mp bound_under_contextual)

/-! ## Scopes -/

#guard (stepsAt RelationEnv.empty (lambdaWith lamDeeper) 2 underBinder).map (·.2) == [lam (lam (.bvar 1))]
#guard ContextualStep.reducts (lambdaWith lamDeeper) 2 underBinder == [lam (lam (.bvar 0))]

/-- **The stepped body keeps naming the outer binder.** -/
theorem deeper_body_lifted : Fixed.Step RelationEnv.empty (lambdaWith lamDeeper) underBinder (lam (lam (.bvar 1))) :=
  step_of_mem_targets (fuel := 2) (by decide +kernel)

/-- `LamDeeper` uses a premise-bound name deeper than the premise bound it, so it is not aligned. -/
theorem lamDeeper_not_aligned : ruleAligned lamDeeper = false := by decide +kernel

/-! ## Equations under binders -/

/-- `Shift x = Lam (λ. x)`: an equation that moves its metavariable under a binder. -/
def shiftEquation : Equation :=
  { name := "Shift", typeContext := [], premises := [], left := .apply "Shift" [.fvar "x"],
    right := lam (.fvar "x") }

def shiftLanguage : LanguageDef.Source :=
  { name := "Shift", types := ["Term"], terms := [], equations := [shiftEquation], rewrites := [] }

#guard Match.applyBindingsScoped (captureSitesOf shiftEquation.left []) [("x", .bvar 0)] 0 shiftEquation.right ==
  lam (.bvar 1)
#guard Match.applyBindings [("x", .bvar 0)] shiftEquation.right == lam (.bvar 0)

/-- **The instance keeps the variable's binder.** -/
theorem shift_instance :
    AuthoredEquation RelationEnv.empty shiftLanguage (.apply "Shift" [.bvar 0]) (lam (.bvar 1)) := by
  have instance' := AuthoredEquation.forward (relEnv := RelationEnv.empty) (language := shiftLanguage)
    (equation := shiftEquation) (source := .apply "Shift" [.bvar 0]) (initial := [("x", .bvar 0)])
    (final := [("x", .bvar 0)]) (witnesses := [])
    (by simp [shiftLanguage]) rfl (by decide +kernel) (.nil _)
  have target : Match.applyBindingsScoped (captureSitesOf shiftEquation.left shiftEquation.premises) [("x", .bvar 0)] 0
      shiftEquation.right = lam (.bvar 1) := by decide +kernel
  rw [target] at instance'
  exact instance'

/-- `Shift` moves its metavariable deeper than it captured it, so it is not aligned. -/
theorem shift_not_aligned : equationAligned shiftEquation = false := by decide +kernel

/-! ## Quantified parameters under binders

A quantified parameter is an element of its collection, captured where the collection was. -/

/-- A step of a quantified parameter under two premise-local binders. -/
def parameterStep : ScopedStepPremise where
  binders := [termSort, termSort]
  resultType := termSort
  source := .fvar "x"
  target := .fvar "y"

/-- `Lam (λ. {...xs}) ~> Ok` when every element of `xs` steps under two binders. -/
def underTwo : RewriteRule :=
  { name := "UnderTwo", typeContext := [], premises := [.forAll "xs" "x" (.scopedStep parameterStep)],
    left := lam (.collection .hashBag [] (some "xs")), right := ok }

/-- `#1 ~> Hit`: the index of the outer binder of a two-binder context steps. -/
def outerHit : RewriteRule :=
  { name := "OuterHit", typeContext := [], premises := [], left := .bvar 1, right := .apply "Hit" [] }

def parameterLanguage (rule : RewriteRule) : LanguageDef.Source :=
  { name := "Parameters", types := ["Term"], terms := [], equations := [], rewrites := [rule, outerHit] }

/-- `λ. {#0}`: a bag whose element names the binder above it. -/
def boundBag : Pattern := lam (.collection .hashBag [.bvar 0] none)

/-- The parameter is captured at the depth of its collection, one binder. -/
theorem parameter_captured_with_collection :
    Match.captureDepth "x" 0 (bodySites (captureSites underTwo) "xs" "x") = some 1 := by decide

/-- **Positive control.** Under the two binders of the step the element `#0`, captured under one binder,
is lifted by one, so it still names the binder above the bag. -/
theorem element_lifted :
    applyBindingsMoved? (bodySites (captureSites underTwo) "xs" "x")
      (bindParameter [("xs", .collection .hashBag [.bvar 0] none)] "x" (.bvar 0))
      (stepDepth (bodySites (captureSites underTwo) "xs" "x") (.scopedStep parameterStep)) (.fvar "x") =
      some (.bvar 1) := by decide

#guard (stepsAt RelationEnv.empty (parameterLanguage underTwo) 2 boundBag).map (·.2) == [ok]

/-- The lifted element `#1` steps, so the rule fires. -/
theorem underTwo_steps : Fixed.Step RelationEnv.empty (parameterLanguage underTwo) boundBag ok :=
  step_of_mem_targets (fuel := 2) (by decide +kernel)

/-- `Top {...xs} ~> Ok` when every element of `xs` steps in place. -/
def inPlace : RewriteRule :=
  { name := "InPlace", typeContext := [], premises := [.forAll "xs" "x" (.congruence (.fvar "x") (.fvar "y"))],
    left := .apply "Top" [.collection .hashBag [] (some "xs")], right := ok }

/-- **Negative control.** A collection captured at the root, read by a premise that steps in place: the
element is not shifted. -/
theorem element_at_root_unshifted :
    applyBindingsMoved? (bodySites (captureSites inPlace) "xs" "x")
      (bindParameter [("xs", .collection .hashBag [.bvar 1] none)] "x" (.bvar 1))
      (stepDepth (bodySites (captureSites inPlace) "xs" "x") (.congruence (.fvar "x") (.fvar "y"))) (.fvar "x") =
      some (.bvar 1) := by decide

#guard (stepsAt RelationEnv.empty (parameterLanguage inPlace) 2
  (.apply "Top" [.collection .hashBag [.bvar 1] none])).map (·.2) == [ok]
#guard (stepsAt RelationEnv.empty (parameterLanguage inPlace) 2
  (.apply "Top" [.collection .hashBag [.bvar 0] none])).isEmpty

/-- **An empty collection**: the quantified premise holds vacuously. -/
theorem empty_collection_steps :
    Fixed.Step RelationEnv.empty (parameterLanguage underTwo) (lam (.collection .hashBag [] none)) ok :=
  step_of_mem_targets (fuel := 1) (by decide +kernel)

/-- `Wrap xs ~> Ok` when every element of the collection `xs` steps under two binders. -/
def wrapped : RewriteRule :=
  { name := "Wrapped", typeContext := [], premises := [.forAll "xs" "x" (.scopedStep parameterStep)],
    left := .apply "Wrap" [.fvar "xs"], right := ok }

/-- **An open collection**: a collection with a rest variable is no collection of elements, so the
quantified premise has no instance and the rule does not fire. -/
theorem open_collection_no_steps :
    stepsAt RelationEnv.empty (parameterLanguage wrapped) 3
      (.apply "Wrap" [.collection .hashBag [.bvar 1] (some "rest")]) = [] := by decide +kernel

end Mettapedia.OSLF.MeTTaIL.ReferenceStepControls
