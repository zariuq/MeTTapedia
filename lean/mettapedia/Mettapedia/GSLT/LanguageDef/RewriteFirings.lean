module

public import Mettapedia.GSLT.LanguageDef.TotalGSLT
public import Mettapedia.GSLT.Causality.ResourceLayers

/-!
# What fires in a step of a language definition, and what it costs

A step of a language definition is the firing of one of its rewrites. A rewrite can have steps of the language among its
conditions, as those do that let a part of a term go on. Then other rewrites have fired within the step. The step
relation of a definition says only that there is such a step. `StepFires` keeps what has fired as data (`Firing`): a
rewrite, its bindings, and the firings in its conditions. Without them it is the step relation (`StepFires.holds`,
`exists_stepFires`).

So each definition has a presentation of the occurrences of its steps (`firings`, `firings_complete`), and what
`Causality.ResourceLayers` says of layers holds for it:

* **Costs can be taken off again** (`costs_come_off`). A price is given for each rewrite and what it has matched, and
  all that has fired in a step pays (`Firing.total`), also what has fired inside (`Controls.inside_fires`).
* **The first rewrite in the written order that can fire** is one way to choose (`first_rewrite`): every run of this
  choice is a run of the language, and it is stuck only where the language is.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RewriteFirings

open Mettapedia.GSLT
open Mettapedia.GSLT.Core.InteractionEvent
open Mettapedia.GSLT.Causality.OccurrenceHistory
open Mettapedia.GSLT.Causality.ResourceLayers
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.TotalGSLT

/-! ## Firings -/

/-- **What has fired in a step**: a rewrite, the bindings with which it has fired, and what has fired in those of its
conditions that are steps themselves, in their order. -/
inductive Firing where
  | of (rewrite : RewriteRule) (bindings : Bindings) (within : List Firing)

mutual
  /-- A condition holds, and `within` has fired for it. -/
  inductive ConditionFires (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
      ℕ → Bindings → Premise → Bindings → List Firing → Prop where
    | freshness {depth : ℕ} {bindings result : Bindings} {fresh : FreshnessCondition} :
        result ∈ base language bindings (.freshness fresh) →
        ConditionFires base language depth bindings (.freshness fresh) result []
    | relationQuery {depth : ℕ} {bindings result : Bindings} {relation : String} {arguments : List Pattern} :
        result ∈ base language bindings (.relationQuery relation arguments) →
        ConditionFires base language depth bindings (.relationQuery relation arguments) result []
    | forAll {depth : ℕ} {bindings : Bindings} {collection parameter : String} {body : Premise} {kind : CollType}
        {elements : List Pattern} {within : List Firing} :
        bindings.lookup collection = some (.collection kind elements none) →
        ForAllFires base language depth bindings parameter body elements within →
        ConditionFires base language depth bindings (.forAll collection parameter body) bindings within
    | congruence {depth : ℕ} {bindings matched result : Bindings} {source target candidate : Pattern}
        {inner : Firing} :
        StepFires base language depth (applyBindings bindings source) candidate inner →
        matched ∈ matchPattern target candidate →
        mergeBindings bindings matched = some result →
        ConditionFires base language depth bindings (.congruence source target) result [inner]
    | scopedRoot {depth : ℕ} {bindings matched result : Bindings} {step : ScopedStepPremise} {candidate : Pattern}
        {inner : Firing} :
        step.binders = [] →
        StepFires base language depth (applyBindings bindings step.source) candidate inner →
        matched ∈ matchPattern step.target candidate →
        mergeBindings bindings matched = some result →
        ConditionFires base language depth bindings (.scopedStep step) result [inner]

  /-- A condition holds for each element of a collection. -/
  inductive ForAllFires (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
      ℕ → Bindings → String → Premise → List Pattern → List Firing → Prop where
    | nil {depth : ℕ} {bindings : Bindings} {parameter : String} {body : Premise} :
        ForAllFires base language depth bindings parameter body [] []
    | cons {depth : ℕ} {bindings result : Bindings} {parameter : String} {body : Premise} {element : Pattern}
        {elements : List Pattern} {first later : List Firing} :
        ConditionFires base language depth
          (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bindParameter bindings parameter element) body result first →
        ForAllFires base language depth bindings parameter body elements later →
        ForAllFires base language depth bindings parameter body (element :: elements) (first ++ later)

  /-- Conditions hold one after the other. -/
  inductive ConditionsFire (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
      ℕ → Bindings → List Premise → Bindings → List Firing → Prop where
    | nil {depth : ℕ} (bindings : Bindings) : ConditionsFire base language depth bindings [] bindings []
    | cons {depth : ℕ} {initial middle final : Bindings} {condition : Premise} {conditions : List Premise}
        {first later : List Firing} :
        ConditionFires base language depth initial condition middle first →
        ConditionsFire base language depth middle conditions final later →
        ConditionsFire base language depth initial (condition :: conditions) final (first ++ later)

  /-- **A step from `source` to `target` in which this has fired.** -/
  inductive StepFires (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
      ℕ → Pattern → Pattern → Firing → Prop where
    | rewrite {depth : ℕ} {source target : Pattern} {rewrite : RewriteRule} {matched bindings : Bindings}
        {within : List Firing} :
        rewrite ∈ language.rewrites →
        matched ∈ matchPatternForRule language rewrite source →
        ConditionsFire base language depth matched rewrite.premises bindings within →
        applyBindingsForRule language rewrite bindings = target →
        StepFires base language (depth + 1) source target (.of rewrite bindings within)
end

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source}

mutual
  theorem ConditionFires.holds {depth : ℕ} {bindings result : Bindings} {condition : Premise} {within : List Firing} :
      ConditionFires base language depth bindings condition result within →
        PremiseAt base language depth bindings condition result
    | .freshness found => .freshness found
    | .relationQuery found => .relationQuery found
    | .forAll found each => .forAll found each.holds
    | .congruence step matched merged => .congruence step.holds matched merged
    | .scopedRoot empty step matched merged => .scopedRoot empty step.holds matched merged

  theorem ForAllFires.holds {depth : ℕ} {bindings : Bindings} {parameter : String} {body : Premise}
      {elements : List Pattern} {within : List Firing} :
      ForAllFires base language depth bindings parameter body elements within →
        ForAllAt base language depth bindings parameter body elements
    | .nil => .nil
    | .cons first later => .cons first.holds later.holds

  theorem ConditionsFire.holds {depth : ℕ} {initial final : Bindings} {conditions : List Premise}
      {within : List Firing} :
      ConditionsFire base language depth initial conditions final within →
        PremisesAt base language depth initial conditions final
    | .nil bindings => .nil bindings
    | .cons first later => .cons first.holds later.holds

  /-- Without what has fired it is a step of the language. -/
  theorem StepFires.holds {depth : ℕ} {source target : Pattern} {firing : Firing} :
      StepFires base language depth source target firing → StepAt base language depth source target
    | .rewrite listed matched conditions result => .rule listed matched conditions.holds result
end

mutual
  theorem exists_conditionFires {depth : ℕ} {bindings result : Bindings} {condition : Premise} :
      PremiseAt base language depth bindings condition result →
        ∃ within, ConditionFires base language depth bindings condition result within
    | .freshness found => ⟨_, .freshness found⟩
    | .relationQuery found => ⟨_, .relationQuery found⟩
    | .forAll found each => let ⟨_, fires⟩ := exists_forAllFires each; ⟨_, .forAll found fires⟩
    | .congruence step matched merged =>
        let ⟨_, fires⟩ := exists_stepFires step; ⟨_, .congruence fires matched merged⟩
    | .scopedRoot empty step matched merged =>
        let ⟨_, fires⟩ := exists_stepFires step; ⟨_, .scopedRoot empty fires matched merged⟩

  theorem exists_forAllFires {depth : ℕ} {bindings : Bindings} {parameter : String} {body : Premise}
      {elements : List Pattern} : ForAllAt base language depth bindings parameter body elements →
        ∃ within, ForAllFires base language depth bindings parameter body elements within
    | .nil => ⟨_, .nil⟩
    | .cons first later =>
        let ⟨_, fires⟩ := exists_conditionFires first; let ⟨_, more⟩ := exists_forAllFires later; ⟨_, .cons fires more⟩

  theorem exists_conditionsFire {depth : ℕ} {initial final : Bindings} {conditions : List Premise} :
      PremisesAt base language depth initial conditions final →
        ∃ within, ConditionsFire base language depth initial conditions final within
    | .nil bindings => ⟨_, .nil bindings⟩
    | .cons first later =>
        let ⟨_, fires⟩ := exists_conditionFires first
        let ⟨_, more⟩ := exists_conditionsFire later
        ⟨_, .cons fires more⟩

  /-- In each step of the language something has fired. -/
  theorem exists_stepFires {depth : ℕ} {source target : Pattern} :
      StepAt base language depth source target → ∃ firing, StepFires base language depth source target firing
    | .rule listed matched conditions result =>
        let ⟨_, fires⟩ := exists_conditionsFire conditions; ⟨_, .rewrite listed matched fires result⟩
end

/-! ## The occurrences of the steps of a language -/

/-- The rewrite that has fired at the root of a step. -/
def Firing.rewrite : Firing → RewriteRule
  | .of rewrite _ _ => rewrite

variable (base language)

/-- **The occurrences of the steps of a language definition**, up to its equations: the rewrite that fires, and all that
has fired with it. -/
def firings : InteractionPresentation (gsltModuloEquations base language) where
  Site := {rewrite : RewriteRule // rewrite ∈ language.rewrites}
  Event site x y := {firing : Firing // firing.rewrite = site.1 ∧ ∃ (depth : ℕ) (source target : Pattern),
    EquationEquiv base language x source ∧ StepFires base language depth source target firing ∧
      EquationEquiv base language target y}
  sound := by
    rintro site x y ⟨firing, _, depth, source, target, starts, fires, ends⟩
    exact ⟨source, target, starts, ⟨depth, fires.holds⟩, ends⟩

instance : DecidableEq (firings base language).Site :=
  inferInstanceAs (DecidableEq {rewrite : RewriteRule // rewrite ∈ language.rewrites})

/-- Each step has one. -/
theorem firings_complete : (firings base language).Complete := by
  rintro x y ⟨source, target, starts, ⟨depth, step⟩, ends⟩
  obtain ⟨firing, fires⟩ := exists_stepFires step
  cases fires with
  | rewrite listed matched conditions result =>
    exact ⟨⟨⟨_, listed⟩, ⟨_, rfl, _, source, target, starts, .rewrite listed matched conditions result, ends⟩⟩⟩

/-! ## Layers -/

section Prices

variable {M : Type*} [AddCommMonoid M]

mutual
  /-- **All that has fired pays**: the rewrite at the root, and what has fired in its conditions. -/
  def Firing.total (price : RewriteRule → Bindings → M) : Firing → M
    | .of rewrite bindings within => price rewrite bindings + Firing.totals price within

  /-- What several firings pay together. -/
  def Firing.totals (price : RewriteRule → Bindings → M) : List Firing → M
    | [] => 0
    | firing :: others => firing.total price + Firing.totals price others
end

/-- The price of a step, from a price for each rewrite and what it has matched. -/
def stepPrice (price : RewriteRule → Bindings → M) : OccurrenceValuation (firings base language) M :=
  ⟨fun o => o.evidence.1.total price⟩

/-- **Costs can be taken off again.** Whatever the rewrites cost: a step that is paid for is a step of the language, and
with a purse that never gets empty the steps are the same. -/
theorem costs_come_off (price : RewriteRule → Bindings → M) :
    (∀ x y, (purse (stepPrice base language price)).language.Step x y →
        (gsltModuloEquations base language).Step x.1 y.1) ∧
      ∀ x y : Pattern, (purse (stepPrice base language price)).language.Step (x, ⊤) (y, ⊤) ↔
        (gsltModuloEquations base language).Step x y :=
  ⟨fun _ _ step => (purse _).erase_step step, fun _ _ =>
    ((purse _).endless_step_iff (purse_endless _) (firings_complete base language)).trans (and_iff_left rfl)⟩

end Prices

/-- **The first rewrite in the written order that can fire.** Every run of this choice is a run of the language, and it
is stuck only where the language is. -/
theorem first_rewrite :
    (∀ {x y : Pattern}, ((gsltModuloEquations base language).restrict
        (firstWritten (P := firings base language) language.rewrites.attach)).MultiStep x y →
          (gsltModuloEquations base language).MultiStep x y) ∧
      ∀ x : Pattern, ((gsltModuloEquations base language).restrict
        (firstWritten (P := firings base language) language.rewrites.attach)).IsNormalForm x ↔
          (gsltModuloEquations base language).IsNormalForm x :=
  firstWritten_refines _ (firings_complete base language)

/-! ## Example -/

namespace Controls

/-- `a` becomes `b`. -/
def go : RewriteRule :=
  { name := "go", typeContext := [], premises := [], left := .apply "a" [], right := .apply "b" [] }

/-- What is wrapped can go on. -/
def inside : RewriteRule :=
  { name := "inside", typeContext := [("p", .base "T"), ("q", .base "T")],
    premises := [.congruence (.fvar "p") (.fvar "q")],
    left := .apply "wrap" [.fvar "p"], right := .apply "wrap" [.fvar "q"] }

def wrapping : LanguageDef.Source :=
  { name := "wrapping", types := [], terms := [], equations := [], rewrites := [go, inside] }

/-- The rewrite `go` costs one, and to go on inside costs nothing. -/
def fee (rewrite : RewriteRule) (_ : Bindings) : ℕ := if rewrite.name = "go" then 1 else 0

theorem go_fires : StepFires (engineBasePremises RelationEnv.empty) wrapping 1 (.apply "a" []) (.apply "b" [])
    (.of go [] []) :=
  .rewrite (matched := []) (by decide +kernel) (by decide +kernel) (.nil _) (by decide +kernel)

/-- **What fires inside is paid for.** The rewrite at the root costs nothing, but `go` has fired within the step. -/
theorem inside_fires : ∃ firing : Firing, firing.rewrite = inside ∧ firing.total fee = 1 ∧
    StepFires (engineBasePremises RelationEnv.empty) wrapping 2 (.apply "wrap" [.apply "a" []])
      (.apply "wrap" [.apply "b" []]) firing := by
  have source : applyBindings [("p", .apply "a" [])] (.fvar "p") = .apply "a" [] := by decide +kernel
  refine ⟨.of inside [("q", .apply "b" []), ("p", .apply "a" [])] [.of go [] []], rfl, by decide, ?_⟩
  exact .rewrite (matched := [("p", .apply "a" [])]) (by decide +kernel) (by decide +kernel)
    (.cons (.congruence (candidate := .apply "b" []) (matched := [("q", .apply "b" [])])
      (by rw [source]; exact go_fires) (by decide +kernel) (by decide +kernel)) (.nil _)) (by decide +kernel)

end Controls

end Mettapedia.GSLT.LanguageDef.RewriteFirings
