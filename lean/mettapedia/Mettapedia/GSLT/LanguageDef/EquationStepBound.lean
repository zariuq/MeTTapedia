module

public import Mettapedia.GSLT.LanguageDef.SortedEquationInstance

/-!
# A decidable bound on the sorted equation steps

A sorted equation step replaces the term at one place by a term that a generator relates it to there
(`EquationSemantics.SortedEquationContextStep`): an instance of an orientation of an equation, or a law of a
collection. Read without the typings a generator asks, a generator relates two terms that `rootBound` relates: the
matched side of an orientation of an equation matches the first with bindings whose instance is the second, by the
capture convention's applier for an equation the ordinary matcher reads and under its declaration otherwise, or the
equation has premises; or the two terms have the shapes of a law of a collection (`lawBound`). A sorted equation step
relates two terms that agree except at one place, where `rootBound` relates them (`oneReplacement`,
`stepBound_of_contextStep`). So two terms `stepBound` does not relate are related by no sorted equation step, at any
binder context and sort (`no_contextStep`). When the equations have no premises, every sorted instance from a term is
one of its reducts, the instances of the matches of the orientations against it (`instanceReducts`,
`reduct_mem_of_instance`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.EquationStepBound

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings matchPattern)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ruleReduct?)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw SortedEquationInstanceAt SortedEquationInstance
  SortedDerivedInstance SortedEquationGenerator SortedEquationContextStep)

/-! ## One replacement -/

mutual
  /-- **One replacement**: two terms that agree except at one place, where `related` relates them. -/
  def oneReplacement (related : Pattern → Pattern → Bool) : Pattern → Pattern → Bool
    | .bvar index, target => related (.bvar index) target
    | .fvar name, target => related (.fvar name) target
    | .apply label arguments, target => related (.apply label arguments) target ||
        match target with
        | .apply label' arguments' => decide (label = label') && oneReplacementList related arguments arguments'
        | _ => false
    | .lambda binder body, target => related (.lambda binder body) target ||
        match target with
        | .lambda binder' body' => decide (binder = binder') && oneReplacement related body body'
        | _ => false
    | .multiLambda arity binders body, target => related (.multiLambda arity binders body) target ||
        match target with
        | .multiLambda arity' binders' body' =>
            decide (arity = arity') && decide (binders = binders') && oneReplacement related body body'
        | _ => false
    | .subst body replacement, target => related (.subst body replacement) target ||
        match target with
        | .subst body' replacement' =>
            (decide (replacement = replacement') && oneReplacement related body body') ||
              (decide (body = body') && oneReplacement related replacement replacement')
        | _ => false
    | .collection kind elements rest, target => related (.collection kind elements rest) target ||
        match target with
        | .collection kind' elements' rest' =>
            decide (kind = kind') && decide (rest = rest') && oneReplacementList related elements elements'
        | _ => false

  /-- **One replacement in a list**: the lists agree except at one position, where the terms are one replacement
  apart. -/
  def oneReplacementList (related : Pattern → Pattern → Bool) : List Pattern → List Pattern → Bool
    | [], _ => false
    | first :: rest, target =>
        match target with
        | first' :: rest' =>
            (decide (rest = rest') && oneReplacement related first first') ||
              (decide (first = first') && oneReplacementList related rest rest')
        | [] => false
end

/-- Related terms are one replacement apart, at the root. -/
theorem oneReplacement_of_related {related : Pattern → Pattern → Bool} {source target : Pattern}
    (root : related source target = true) : oneReplacement related source target = true := by
  cases source <;> simp [oneReplacement, root]

theorem oneReplacementList_middle {related : Pattern → Pattern → Bool} {first second : Pattern}
    (replaced : oneReplacement related first second = true) :
    ∀ before after : List Pattern,
      oneReplacementList related (before ++ first :: after) (before ++ second :: after) = true
  | [], _ => by simp [oneReplacementList, replaced]
  | _ :: before, after => by simp [oneReplacementList, oneReplacementList_middle replaced before after]

/-- **A replacement at a place is one replacement**: a context filled with related terms gives terms one replacement
apart. -/
theorem oneReplacement_fill {related : Pattern → Pattern → Bool} {redex contractum : Pattern}
    (root : related redex contractum = true) :
    ∀ context : OneHoleContext, oneReplacement related (context.fill redex) (context.fill contractum) = true
  | .hole => oneReplacement_of_related root
  | .apply _ before inner after => by
      simp [OneHoleContext.fill, oneReplacement,
        oneReplacementList_middle (oneReplacement_fill root inner) before after]
  | .lambda _ inner => by simp [OneHoleContext.fill, oneReplacement, oneReplacement_fill root inner]
  | .multiLambda _ _ inner => by simp [OneHoleContext.fill, oneReplacement, oneReplacement_fill root inner]
  | .substBody inner _ => by simp [OneHoleContext.fill, oneReplacement, oneReplacement_fill root inner]
  | .substReplacement _ inner => by simp [OneHoleContext.fill, oneReplacement, oneReplacement_fill root inner]
  | .collection _ before inner after _ => by
      simp [OneHoleContext.fill, oneReplacement,
        oneReplacementList_middle (oneReplacement_fill root inner) before after]

/-! ## The laws of collections -/

/-- A duplicate dropped: `e :: e :: es` to `e :: es`. -/
def dropsDuplicate : List Pattern → List Pattern → Bool
  | first :: second :: rest, target => decide (first = second) && decide (target = first :: rest)
  | _, _ => false

/-- An inner collection of the kind spliced: `pre ++ {inner} :: post` to `pre ++ inner ++ post`. -/
def splicesInner (kind : CollType) : List Pattern → List Pattern → Bool
  | [], _ => false
  | element :: rest, target =>
      (match element with
        | .collection kind' inner none => decide (kind' = kind) && decide (target = inner ++ rest)
        | _ => false) ||
        match target with
        | first :: target' => decide (first = element) && splicesInner kind rest target'
        | [] => false

/-- A nullary constructor dropped: `pre ++ c :: post` to `pre ++ post`. -/
def dropsNullary : List Pattern → List Pattern → Bool
  | [], _ => false
  | element :: rest, target =>
      (match element with
        | .apply _ [] => decide (target = rest)
        | _ => false) ||
        match target with
        | first :: target' => decide (first = element) && dropsNullary rest target'
        | [] => false

/-- **The laws between two collections of one kind**: a permutation, a duplicate dropped, an inner collection
spliced, or a nullary constructor dropped. -/
def sameKindLaw (kind : CollType) (elements : List Pattern) : Pattern → Bool
  | .collection kind' elements' none =>
      decide (kind = kind') && (decide (elements.Perm elements') || dropsDuplicate elements elements' ||
        splicesInner kind elements elements' || dropsNullary elements elements')
  | _ => false

/-- **A collection read as an element**: a singleton as its element, the empty collection as a nullary
constructor. -/
def readsElement : List Pattern → Pattern → Bool
  | [element], target => decide (element = target)
  | [], .apply _ [] => true
  | _, _ => false

/-- **The laws of collections, by their shapes.** -/
def lawBound : Pattern → Pattern → Bool
  | .collection kind elements none, target => sameKindLaw kind elements target || readsElement elements target
  | _, _ => false

theorem splicesInner_middle (kind : CollType) (inner post : List Pattern) :
    ∀ pre : List Pattern,
      splicesInner kind (pre ++ .collection kind inner none :: post) (pre ++ (inner ++ post)) = true
  | [] => by simp [splicesInner]
  | _ :: pre => by simp [splicesInner, splicesInner_middle kind inner post pre]

theorem dropsNullary_middle (label : String) (post : List Pattern) :
    ∀ pre : List Pattern, dropsNullary (pre ++ .apply label [] :: post) (pre ++ post) = true
  | [] => by simp [dropsNullary]
  | _ :: pre => by simp [dropsNullary, dropsNullary_middle label post pre]

/-- **Every law of a collection is within the bound.** -/
theorem lawBound_of_derived {language : LanguageDef} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} (derived : SortedDerivedInstance language bound type source target) :
    lawBound source target = true := by
  cases derived with
  | bagPerm _ _ permutation => simp [lawBound, sameKindLaw, permutation]
  | setPerm _ _ permutation => simp [lawBound, sameKindLaw, permutation]
  | setDedup _ _ => simp [lawBound, sameKindLaw, dropsDuplicate]
  | flatten _ _ _ _ => simp [lawBound, sameKindLaw, splicesInner_middle]
  | singleton _ _ _ _ => simp [lawBound, readsElement]
  | unitElim _ _ _ _ => simp [lawBound, sameKindLaw, dropsNullary_middle]
  | emptyUnit _ _ _ => simp [lawBound, readsElement]

/-! ## The generators -/

/-- **What an orientation of an equation gives a match**: its instance, by the capture convention's applier for an
equation the ordinary matcher reads, and under its declaration otherwise. -/
def orientationReduct (language : LanguageDef) (equation : Equation) (orientation : Orientation)
    (bindings : Bindings) : Option Pattern :=
  if readsRaw equation then some (applyBindingsForRule language (orientedRule equation orientation) bindings)
  else ruleReduct? (orientedRule equation orientation) bindings

/-- **The matches of an orientation of an equation**: by the ordinary matcher for an equation it reads, and by the
orientation's reading under its declaration otherwise (`ReferenceStep.matchRule`). -/
def orientationMatches (equation : Equation) (orientation : Orientation) (source : Pattern) : List Bindings :=
  if readsRaw equation then matchPattern (orientedRule equation orientation).left source
  else Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule (orientedRule equation orientation) source

/-- **What an orientation of an equation relates, read without typings**: its matched side matches the source with
bindings whose instance is the target; any match, for an equation with premises. -/
def orientationBound (language : LanguageDef) (equation : Equation) (orientation : Orientation)
    (source target : Pattern) : Bool :=
  (orientationMatches equation orientation source).any fun bindings =>
    !equation.premises.isEmpty || decide (orientationReduct language equation orientation bindings = some target)

/-- **The bound on the generators**: an orientation of an equation relates the terms, or a law of a collection
does. -/
def rootBound (language : LanguageDef) (source target : Pattern) : Bool :=
  language.equations.any (fun equation =>
      orientationBound language equation .forward source target ||
        orientationBound language equation .reverse source target) ||
    lawBound source target

/-- **An instance of an equation is the reduct of a match of one of its orientations**, when the equation has no
premises. -/
theorem reduct_of_instanceAt {base : BasePremiseEvaluator} {language : LanguageDef} {bound : List TypeExpr}
    {type : TypeExpr} {fuel : ℕ} {source target : Pattern}
    (instance' : SortedEquationInstanceAt base language bound type fuel source target) :
    ∃ equation ∈ language.equations, ∃ orientation,
      ∃ bindings ∈ orientationMatches equation orientation source,
        equation.premises = [] → orientationReduct language equation orientation bindings = some target := by
  cases instance' with
  | oriented member raw _object matched premises _typed _sortedBindings _spliced applied =>
      rename_i equation orientation _scope initial _final
      refine ⟨equation, member, orientation, initial, by simpa [orientationMatches, raw] using matched,
        fun premiseFree => ?_⟩
      rw [premiseFree] at premises
      cases premises
      rw [← applied]
      simp [orientationReduct, raw]
  | declared member notRaw _premiseFree _declared _object matched _typed _sortedBindings _spliced reduct =>
      rename_i equation orientation _scope _spec bindings
      exact ⟨equation, member, orientation, bindings, by simpa [orientationMatches, notRaw] using matched,
        fun _ => by simp [orientationReduct, notRaw, reduct]⟩

/-- **Every instance of an equation is within the bound of an orientation of it.** -/
theorem orientationBound_of_instanceAt {base : BasePremiseEvaluator} {language : LanguageDef}
    {bound : List TypeExpr} {type : TypeExpr} {fuel : ℕ} {source target : Pattern}
    (instance' : SortedEquationInstanceAt base language bound type fuel source target) :
    ∃ equation ∈ language.equations, ∃ orientation,
      orientationBound language equation orientation source target = true := by
  obtain ⟨equation, member, orientation, bindings, matched, reduct⟩ := reduct_of_instanceAt instance'
  refine ⟨equation, member, orientation, List.any_eq_true.mpr ⟨bindings, matched, ?_⟩⟩
  by_cases premiseFree : equation.premises = []
  · simp [premiseFree, reduct premiseFree]
  · simp [premiseFree]

/-- **Every generator is within the bound.** -/
theorem rootBound_of_generator {base : BasePremiseEvaluator} {language : LanguageDef} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern}
    (generator : SortedEquationGenerator base language bound type source target) :
    rootBound language source target = true := by
  rcases generator with ⟨_, instance'⟩ | derived
  · obtain ⟨equation, member, orientation, bounded⟩ := orientationBound_of_instanceAt instance'
    refine Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨equation, member, ?_⟩))
    cases orientation <;> simp [bounded]
  · simp [rootBound, lawBound_of_derived derived]

/-- **The reducts of a term**: the instances of the matches of each orientation of each equation against it, read as
the generators read them. -/
def instanceReducts (language : LanguageDef) (source : Pattern) : List (Option Pattern) :=
  language.equations.flatMap fun equation =>
    [Orientation.forward, Orientation.reverse].flatMap fun orientation =>
      (orientationMatches equation orientation source).map (orientationReduct language equation orientation)

/-- **Every sorted instance from a term is one of its reducts**, at every binder context and sort, when the equations
have no premises. -/
theorem reduct_mem_of_instance {base : BasePremiseEvaluator} {language : LanguageDef} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern}
    (premiseFree : ∀ equation ∈ language.equations, equation.premises = [])
    (instance' : SortedEquationInstance base language bound type source target) :
    some target ∈ instanceReducts language source := by
  obtain ⟨_, instance'⟩ := instance'
  obtain ⟨equation, member, orientation, bindings, matched, reduct⟩ := reduct_of_instanceAt instance'
  refine List.mem_flatMap.mpr ⟨equation, member, List.mem_flatMap.mpr ⟨orientation, ?_, ?_⟩⟩
  · cases orientation <;> simp
  · exact List.mem_map.mpr ⟨bindings, matched, reduct (premiseFree equation member)⟩

/-! ## The steps -/

/-- **The bound on the sorted equation steps of a presentation**: one replacement, related by `rootBound`. -/
def stepBound (language : LanguageDef) : Pattern → Pattern → Bool :=
  oneReplacement (rootBound language)

/-- **Every sorted equation step is within the bound**, at every binder context and sort. -/
theorem stepBound_of_contextStep {base : BasePremiseEvaluator} {language : LanguageDef} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern}
    (step : SortedEquationContextStep base language bound type source target) :
    stepBound language source target = true := by
  cases step with
  | inContext context _ _ generator => exact oneReplacement_fill (rootBound_of_generator generator) context

/-- **Two terms outside the bound take no sorted equation step**, at any binder context and sort. -/
theorem no_contextStep {base : BasePremiseEvaluator} {language : LanguageDef} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} (outside : stepBound language source target = false) :
    ¬ SortedEquationContextStep base language bound type source target := fun step => by
  rw [stepBound_of_contextStep step] at outside
  cases outside

end Mettapedia.GSLT.LanguageDef.EquationStepBound
