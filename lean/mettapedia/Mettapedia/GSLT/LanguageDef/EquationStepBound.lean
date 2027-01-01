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

/-- Replace a single member by its expansion. Both flattening and
removal of a unit leave the prefix and suffix untouched. -/
def expandsOne (expand : Pattern → Option (List Pattern)) : List Pattern → List Pattern → Bool
  | [], _ => false
  | x :: xs, ys =>
      (expand x).any (fun zs => decide (ys = zs ++ xs)) ||
        match ys with
        | y :: rest => decide (y = x) && expandsOne expand xs rest
        | [] => false

theorem expands_middle {expand : Pattern → Option (List Pattern)} {x : Pattern}
    {ys : List Pattern} (yes : expand x = some ys) (post : List Pattern) :
    ∀ pre : List Pattern, expandsOne expand (pre ++ x :: post) (pre ++ (ys ++ post)) = true
  | [] => by simp [expandsOne,yes]
  | _ :: pre => by simp [expandsOne,expands_middle yes post pre]

/-- A payload is opened only through the operation that built it. -/
def payload (r : GrammarRule) (k : CollType) (p : Pattern) : Option (List Pattern) :=
  match r.collectionRepresentation, p with
  | .bare, .collection j xs none => if k = j then some xs else none
  | .wrapped, .apply f [.collection j xs none] =>
    if f = r.label ∧ k = j then some xs else none
  | _, _ => none

open EquationSemantics (collectionValue AlgebraRule)

theorem payload_value (r : GrammarRule) (k : CollType) (xs : List Pattern) :
    payload r k (collectionValue r k xs) = some xs := by
  cases h : r.collectionRepresentation <;> simp [collectionValue,payload,h]

def dropUnit (u : String) (x : Pattern) : Option (List Pattern) :=
  if x = .apply u [] then some [] else none

/-- All four algebra laws at one particular declaration. -/
def operationLaw (r : GrammarRule) (k : CollType) (a : CollectionAlgebra) (xs : List Pattern)
    (target : Pattern) : Bool :=
  (a.flatten && (decide (xs = [target]) ||
    (payload r k target).any (expandsOne (payload r k) xs))) ||
  a.unit.any fun u => decide (xs = [] ∧ target = .apply u []) ||
    (payload r k target).any (expandsOne (dropUnit u) xs)

def declaredLaw (source target : Pattern) (r : GrammarRule) : Bool :=
  match r.algebra?, r.params with
  | some a, [.simple _ (.collection k _)] => (payload r k source).any fun xs => operationLaw r k a xs target
  | _, _ => false

/-- Permutations and set idempotence act on the payload. Algebra
laws need a declaration, including the actual name of the unit. -/
def lawBound (language : LanguageDef.Source) (source target : Pattern) : Bool :=
  (match source, target with
   | .collection .hashBag xs none, .collection .hashBag ys none => decide (xs.Perm ys)
   | .collection .hashSet xs none, .collection .hashSet ys none => decide (xs.Perm ys) || dropsDuplicate xs ys
   | _, _ => false) || language.terms.any (declaredLaw source target)

theorem lawBound_of_operation {language : LanguageDef.Source} {r : GrammarRule} {k : CollType}
    {a : CollectionAlgebra} {xs : List Pattern} {y : Pattern}
    (law : AlgebraRule language r k a) (root : operationLaw r k a xs y) :
    lawBound language (collectionValue r k xs) y := by
  obtain ⟨_,params⟩ := law.selfSorted
  refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r,law.authored,?_⟩))
  simpa only [declaredLaw,law.declared,params,payload_value,Option.any_some] using root

/-- **Every law of a collection is within the bound.** -/
theorem lawBound_of_derived {language : LanguageDef.Source} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} (derived : SortedDerivedInstance language bound type source target) :
    lawBound language source target = true := by
  cases derived with
  | bagPerm _ _ permutation | setPerm _ _ permutation => simp [lawBound,permutation]
  | setDedup _ _ => simp [lawBound,dropsDuplicate]
  | @flatten r k a pre inner post h flat _ =>
    apply lawBound_of_operation h
    simp [operationLaw,flat,payload_value,expands_middle (payload_value r k inner)]
  | singleton h flat _ =>
    apply lawBound_of_operation h
    simp [operationLaw,flat]
  | @unitElim r k a u pre post h unit _ =>
    apply lawBound_of_operation h
    have drop : dropUnit u (.apply u []) = some [] := by simp [dropUnit]
    have removes := expands_middle drop post pre
    rw [List.nil_append] at removes
    simp [operationLaw,unit,payload_value,removes]
  | emptyUnit h unit =>
    apply lawBound_of_operation h
    simp [operationLaw,unit]

/-! ## The generators -/

/-- **What an orientation of an equation gives a match**: its instance, by the capture convention's applier for an
equation the ordinary matcher reads, and under its declaration otherwise. -/
def orientationReduct (language : LanguageDef.Source) (equation : Equation) (orientation : Orientation)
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
def orientationBound (language : LanguageDef.Source) (equation : Equation) (orientation : Orientation)
    (source target : Pattern) : Bool :=
  (orientationMatches equation orientation source).any fun bindings =>
    !equation.premises.isEmpty || decide (orientationReduct language equation orientation bindings = some target)

/-- **The bound on the generators**: an orientation of an equation relates the terms, or a law of a collection
does. -/
def rootBound (language : LanguageDef.Source) (source target : Pattern) : Bool :=
  language.equations.any (fun equation =>
      orientationBound language equation .forward source target ||
        orientationBound language equation .reverse source target) ||
    lawBound language source target

/-- **An instance of an equation is the reduct of a match of one of its orientations**, when the equation has no
premises. -/
theorem reduct_of_instanceAt {base : BasePremiseEvaluator} {language : LanguageDef.Source} {bound : List TypeExpr}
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
theorem orientationBound_of_instanceAt {base : BasePremiseEvaluator} {language : LanguageDef.Source}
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
theorem rootBound_of_generator {base : BasePremiseEvaluator} {language : LanguageDef.Source} {bound : List TypeExpr}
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
def instanceReducts (language : LanguageDef.Source) (source : Pattern) : List (Option Pattern) :=
  language.equations.flatMap fun equation =>
    [Orientation.forward, Orientation.reverse].flatMap fun orientation =>
      (orientationMatches equation orientation source).map (orientationReduct language equation orientation)

/-- **Every sorted instance from a term is one of its reducts**, at every binder context and sort, when the equations
have no premises. -/
theorem reduct_mem_of_instance {base : BasePremiseEvaluator} {language : LanguageDef.Source} {bound : List TypeExpr}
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
def stepBound (language : LanguageDef.Source) : Pattern → Pattern → Bool :=
  oneReplacement (rootBound language)

/-- **Every sorted equation step is within the bound**, at every binder context and sort. -/
theorem stepBound_of_contextStep {base : BasePremiseEvaluator} {language : LanguageDef.Source} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern}
    (step : SortedEquationContextStep base language bound type source target) :
    stepBound language source target = true := by
  cases step with
  | inContext context _ _ generator => exact oneReplacement_fill (rootBound_of_generator generator) context

/-- **Two terms outside the bound take no sorted equation step**, at any binder context and sort. -/
theorem no_contextStep {base : BasePremiseEvaluator} {language : LanguageDef.Source} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} (outside : stepBound language source target = false) :
    ¬ SortedEquationContextStep base language bound type source target := fun step => by
  rw [stepBound_of_contextStep step] at outside
  cases outside

end Mettapedia.GSLT.LanguageDef.EquationStepBound
