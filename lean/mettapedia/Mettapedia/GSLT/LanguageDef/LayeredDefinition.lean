module

public import Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement
public import Mettapedia.GSLT.LanguageDef.RewriteFirings
public import Mettapedia.OSLF.MeTTaIL.BindingAgreement
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProfile
public import Mettapedia.OSLF.MeTTaIL.MatchBindingExtension

/-!
# A purse, written into a language definition

`Causality.ResourceLayers` puts a resource beside the terms of a language. Here the same is written as a definition.
From a language definition, and for each of its rewrites what it does with a purse, `layered` builds the definition
whose terms stand beside a purse and whose rewrites take from it and put back.

`a ~> b`, which costs one coin, becomes `<a | one.R> ~> <b | R>`. A rewrite that lets a part of a term go on hands its
purse through: `wrap p ~> wrap q` if `p ~> q` becomes `<wrap p | R> ~> <wrap q | R'>` if `<p | R> ~> <q | R'>`
(`Controls.priced_rewrites`). With several such conditions each one gets what the one before has left (`threaded`).

* **The steps are the steps of the language, and pay** (`step_layered_iff`). A term beside a purse has exactly the steps
  of the term in which what has fired can take from the purse and put back in turn: the rewrite at the root, and what
  has fired in its conditions (`Pays`). What a rewrite takes off and puts back is given as what stands around the rest
  of the purse, so prices, rights and change are all of this kind (`Toll`). It may also ask something of the rest, such
  as that a number is large enough (`Controls.number_is_asked`).
* **With prices** the purse has the bill of all that has fired on top, and what is below it is left
  (`step_priced_iff`, `bill`). Where prices are numbers of equal coins, the numbers are subtracted (`step_counted_iff`).
* **Two purses**, one after the other, are two layers at once (`step_twice_iff`).

A price written into the text need not be this layer: if one letter is wrong in the rewrite that lets a part go on, what
fires inside pays nothing (`Controls.careless_is_no_layer`).

What is asked of the language (`Fits`): the names of purses are new, a price speaks of what the left side has matched,
and **no condition asks for a step of each element of a collection**. Such a condition hands nothing on
(`forAll_hands_on_nothing`), so what is left of a purse after one element reaches neither the next element nor the right
side: two elements would go on for one coin (`Controls.each_is_not_paid`). The same steps can be had by a rewrite that
goes through the elements one by one, and then each element pays (`Controls.one_by_one_is_paid`).

`LayeredEquations` treats the equations of the language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.LayeredDefinition

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (bindParameter find?_bindParameter)
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection
open Mettapedia.OSLF.MeTTaIL.MatchBindingExtension (find_preserved)
open Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement (captureDepth_isSome_of_mem)
open Mettapedia.GSLT.LanguageDef.RewriteFirings

/-! ## Bindings that differ only in some names -/

/-- The two look up each name that is not `away` to the same entry. -/
def Alike (away : String → Prop) (first second : Bindings) : Prop :=
  ∀ name, ¬ away name → first.find? (·.1 == name) = second.find? (·.1 == name)

section Alike

variable {away : String → Prop} {first second : Bindings}

theorem Alike.symm (alike : Alike away first second) : Alike away second first :=
  fun name here => (alike name here).symm

theorem Alike.cons (alike : Alike away first second) (entry : String × Pattern) :
    Alike away (entry :: first) (entry :: second) := by
  intro name here
  simp only [List.find?_cons]
  cases entry.1 == name with
  | true => rfl
  | false => exact alike name here

/-- An entry for a name that is away makes no difference. -/
theorem Alike.put {name : String} (gone : away name) (alike : Alike away first second) (value : Pattern) :
    Alike away first ((name, value) :: second) := by
  intro other here
  have different : (name == other) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    rintro rfl
    exact here gone
  simp only [List.find?_cons, different]
  exact alike other here

theorem Alike.bindParameter (alike : Alike away first second) (parameter : String) (element : Pattern) :
    Alike away (bindParameter first parameter element) (bindParameter second parameter element) := by
  intro name here
  simp only [find?_bindParameter]
  split
  · rfl
  · exact alike name here

theorem Alike.apply (alike : Alike away first second) {pattern : Pattern}
    (here : ∀ name ∈ pattern.freeFvarNames, ¬ away name) :
    applyBindings first pattern = applyBindings second pattern :=
  applyBindings_congr pattern fun name inside => alike name (here name inside)

end Alike

/-- **Merging the same bindings into bindings that are alike** succeeds for both or for none, and the results are
alike. -/
theorem merge_alike {away : String → Prop} : ∀ (extra : Bindings) {first second result : Bindings},
    Alike away first second → (∀ entry ∈ extra, ¬ away entry.1) → mergeBindings first extra = some result →
      ∃ other, mergeBindings second extra = some other ∧ Alike away result other
  | [], first, second, result, alike, _, merged => by
      simp only [mergeBindings, List.foldlM_nil, pure, Option.some.injEq] at merged
      subst merged
      exact ⟨second, rfl, alike⟩
  | (name, value) :: extra, first, second, result, alike, here, merged => by
      have now := here _ List.mem_cons_self
      simp only [mergeBindings, List.foldlM_cons] at merged ⊢
      rw [alike name now] at merged
      cases found : second.find? (fun entry => entry.1 == name) with
      | none =>
        simp only [found] at merged ⊢
        exact merge_alike extra (alike.cons (name, value)) (fun entry inside =>
            here entry (List.mem_cons_of_mem _ inside))
          merged
      | some entry =>
        simp only [found] at merged ⊢
        cases same : entry.2 == value with
        | true =>
          simp only [same, ite_true] at merged ⊢
          exact merge_alike extra alike (fun entry inside => here entry (List.mem_cons_of_mem _ inside)) merged
        | false => simp [same] at merged

/-- A name that is not merged keeps its entry. -/
theorem merge_elsewhere {name : String} : ∀ (extra : Bindings) {bindings result : Bindings},
    (∀ entry ∈ extra, entry.1 ≠ name) → mergeBindings bindings extra = some result →
      result.find? (·.1 == name) = bindings.find? (·.1 == name)
  | [], bindings, result, _, merged => by
      simp only [mergeBindings, List.foldlM_nil, pure, Option.some.injEq] at merged
      rw [merged]
  | (other, value) :: extra, bindings, result, elsewhere, merged => by
      have now := elsewhere _ List.mem_cons_self
      have later := fun entry inside => elsewhere entry (List.mem_cons_of_mem (other, value) inside)
      simp only [mergeBindings, List.foldlM_cons] at merged
      cases found : bindings.find? (fun entry => entry.1 == other) with
      | none =>
        simp only [found] at merged
        rw [merge_elsewhere extra later merged]
        simp [now]
      | some entry =>
        simp only [found] at merged
        cases same : entry.2 == value with
        | true =>
          simp only [same, ite_true] at merged
          exact merge_elsewhere extra later merged
        | false => simp [same] at merged

theorem merge_extends {bindings extra result : Bindings} (merged : mergeBindings bindings extra = some result) :
    BindingsExtends bindings result := fun _ _ found => mergeBindings_subsumed_left merged found

/-! ## The conditions that are not steps -/

/-- The names in a condition. -/
def conditionNames : Premise → List String
  | .freshness fresh => fresh.varName :: fresh.term.freeFvarNames
  | .congruence source target => source.freeFvarNames ++ target.freeFvarNames
  | .scopedStep step => step.source.freeFvarNames ++ step.target.freeFvarNames
  | .relationQuery _ arguments => arguments.flatMap Pattern.freeFvarNames
  | .forAll collection parameter body => collection :: parameter :: conditionNames body

/-- The conditions that are answered from outside the language: is a name fresh, does a relation hold. -/
def asked : Premise → Bool
  | .freshness _ | .relationQuery _ _ => true
  | _ => false

/-- **The answers depend only on what a condition mentions**: not on the language, and of the bindings only on those of
the names in the condition. What is bound stays bound, and no other name is bound. -/
structure Local (base : BasePremiseEvaluator) : Prop where
  alike : ∀ {here there : LanguageDef.Source} {condition : Premise} {away : String → Prop} {bindings others result : Bindings},
    asked condition = true → (∀ name ∈ conditionNames condition, ¬ away name) → Alike away bindings others →
      result ∈ base here bindings condition → ∃ other ∈ base there others condition, Alike away result other
  keeps : ∀ {language : LanguageDef.Source} {condition : Premise} {bindings result : Bindings}, asked condition = true →
    result ∈ base language bindings condition → BindingsExtends bindings result
  elsewhere : ∀ {language : LanguageDef.Source} {condition : Premise} {bindings result : Bindings} {name : String},
    asked condition = true → name ∉ conditionNames condition → result ∈ base language bindings condition →
      result.find? (·.1 == name) = bindings.find? (·.1 == name)

section Engine

theorem matched_names {pattern term : Pattern} {bindings : Bindings} (matched : bindings ∈ matchPattern pattern term) :
    ∀ entry ∈ bindings, entry.1 ∈ pattern.freeFvarNames := fun _ inside =>
  (raw_matching_names_recursive (matchPattern_sound matched) _).mp (List.mem_map_of_mem inside)

theorem merged_names {first second merged : Bindings} {names : List String} (union :
    mergeBindings first second = some merged)
    (one : ∀ entry ∈ first, entry.1 ∈ names) (other : ∀ entry ∈ second, entry.1 ∈ names) :
    ∀ entry ∈ merged, entry.1 ∈ names := by
  intro entry inside
  rcases (mergeBindings_name_union union entry.1).mp (List.mem_map_of_mem inside) with there | there
  · obtain ⟨source, inside, same⟩ := List.mem_map.mp there
    exact same ▸ one source inside
  · obtain ⟨source, inside, same⟩ := List.mem_map.mp there
    exact same ▸ other source inside

private theorem relationArgument_names {seed result : Bindings} {argument value : Pattern}
    (matched : result ∈ matchRelationArgument seed argument value) : ∀ entry ∈ result,
    entry.1 ∈ argument.freeFvarNames := by
  unfold matchRelationArgument at matched
  split at matched
  · split at matched
    · split at matched
      · obtain rfl := List.mem_singleton.mp matched
        simp
      · cases matched
    · obtain rfl := List.mem_singleton.mp matched
      simp [Pattern.freeFvarNames]
  · exact matched_names matched

private theorem mem_relationArgs_cons {seed result : Bindings} {argument value : Pattern} {arguments values :
    List Pattern} :
    result ∈ matchRelationArgs seed (argument :: arguments) (value :: values) ↔
      ∃ head ∈ matchRelationArgument seed argument value, ∃ extended, mergeBindings seed head = some extended ∧
        ∃ tail ∈ matchRelationArgs extended arguments values, mergeBindings head tail = some result := by
  rw [matchRelationArgs]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨head, matched, inside⟩
    cases extend : mergeBindings seed head with
    | none => simp [extend] at inside
    | some extended =>
      simp only [extend, List.mem_filterMap] at inside
      exact ⟨head, matched, extended, extend, inside⟩
  · rintro ⟨head, matched, extended, extend, inside⟩
    refine ⟨head, matched, ?_⟩
    simp only [extend, List.mem_filterMap]
    exact inside

private theorem relationArgs_names : ∀ {arguments values : List Pattern} {seed result : Bindings},
    result ∈ matchRelationArgs seed arguments values →
      ∀ entry ∈ result, entry.1 ∈ arguments.flatMap Pattern.freeFvarNames
  | [], [], _, _, matched => by
      obtain rfl : _ = [] := by simpa [matchRelationArgs] using matched
      simp
  | [], _ :: _, _, _, matched => by simp [matchRelationArgs] at matched
  | _ :: _, [], _, _, matched => by simp [matchRelationArgs] at matched
  | argument :: arguments, value :: values, seed, result, matched => by
      obtain ⟨head, one, extended, _, tail, more, merged⟩ := mem_relationArgs_cons.mp matched
      refine merged_names merged (fun entry inside => ?_) fun entry inside => ?_
      · exact List.mem_append_left _ (relationArgument_names one entry inside)
      · exact List.mem_append_right _ (relationArgs_names more entry inside)

private theorem relationArgs_alike {away : String → Prop} : ∀ {arguments values : List Pattern}
    {first second result : Bindings}, (∀ name ∈ arguments.flatMap Pattern.freeFvarNames, ¬ away name) →
      Alike away first second → result ∈ matchRelationArgs first arguments values →
        result ∈ matchRelationArgs second arguments values
  | [], [], _, _, _, _, _, matched => by simpa [matchRelationArgs] using matched
  | [], _ :: _, _, _, _, _, _, matched => by simp [matchRelationArgs] at matched
  | _ :: _, [], _, _, _, _, _, matched => by simp [matchRelationArgs] at matched
  | argument :: arguments, value :: values, first, second, result, here, alike, matched => by
      obtain ⟨head, one, extended, extend, tail, more, merged⟩ := mem_relationArgs_cons.mp matched
      have own : ∀ name ∈ argument.freeFvarNames, ¬ away name := fun name inside =>
        here name (List.mem_append_left _ inside)
      have same : matchRelationArgument first argument value = matchRelationArgument second argument value := by
        unfold matchRelationArgument
        split
        · rename_i name
          have looked : first.lookup name = second.lookup name := by
            simp only [Bindings.lookup]
            rw [alike name (own name (by simp [Pattern.freeFvarNames]))]
          rw [looked]
        · rfl
      obtain ⟨other, extends', alike'⟩ := merge_alike head alike
        (fun entry inside => own _ (relationArgument_names one entry inside)) extend
      exact mem_relationArgs_cons.mpr ⟨head, same ▸ one, other, extends', tail,
        relationArgs_alike (fun name inside => here name (List.mem_append_right _ inside)) alike' more, merged⟩

private theorem mem_relationQueryStep {relations : RelationEnv} {language : LanguageDef.Source} {bindings result : Bindings}
    {relation : String} {arguments : List Pattern} :
    result ∈ relationQueryStep relations language bindings relation arguments ↔
      ∃ tuple ∈ builtinRelationTuples language relation (arguments.map (applyBindings bindings)) ++
          relations.tuples relation (arguments.map (applyBindings bindings)),
        ∃ extra ∈ matchRelationArgs bindings arguments tuple, mergeBindings bindings extra = some result := by
  simp only [relationQueryStep, List.mem_flatMap, List.mem_filterMap]

/-- The evaluator of the engine is such, whatever the relations are. -/
theorem local_engine (relations : RelationEnv) : Local (engineBasePremises relations) where
  alike := by
    intro here there condition away bindings others result asks names alike answered
    cases condition with
    | freshness fresh =>
      simp only [conditionNames, List.mem_cons, forall_eq_or_imp] at names
      simp only [engineBasePremises, premiseStepWithEnv, runCall_input] at answered ⊢
      have looked : resolveFreshVarName others fresh.varName = resolveFreshVarName bindings fresh.varName := by
        simp only [resolveFreshVarName, Bindings.lookup]
        rw [alike _ names.1]
      rw [looked, ← alike.apply names.2]
      split at answered
      · split at answered
        · obtain rfl := List.mem_singleton.mp answered
          exact ⟨others, by simp_all, alike⟩
        · cases answered
      · cases answered
    | relationQuery relation arguments =>
      obtain ⟨tuple, listed, extra, matched, merged⟩ := mem_relationQueryStep.mp answered
      have same : arguments.map (applyBindings others) = arguments.map (applyBindings bindings) :=
        List.map_congr_left fun argument inside => (alike.apply fun name mentioned =>
          names name (List.mem_flatMap.mpr ⟨argument, inside, mentioned⟩)).symm
      obtain ⟨other, merges, alike'⟩ := merge_alike extra alike
        (fun entry inside => names _ (relationArgs_names matched entry inside)) merged
      refine ⟨other, mem_relationQueryStep.mpr ⟨tuple, ?_, extra, relationArgs_alike names alike matched, merges⟩,
          alike'⟩
      rw [same]
      exact listed
    | _ => cases asks
  keeps := by
    intro language condition bindings result asks answered
    cases condition with
    | freshness fresh =>
      have kept : result = bindings := premiseStepWithEnv_freshness_mem
        (relEnv := relations) (lang := language) (fc := fresh) answered
      subst result
      exact fun _ _ found => found
    | relationQuery relation arguments =>
      obtain ⟨_, _, _, _, merged⟩ := mem_relationQueryStep.mp answered
      exact merge_extends merged
    | _ => cases asks
  elsewhere := by
    intro language condition bindings result name asks absent answered
    cases condition with
    | freshness fresh =>
      have kept : result = bindings := premiseStepWithEnv_freshness_mem
        (relEnv := relations) (lang := language) (fc := fresh) answered
      rw [kept]
    | relationQuery relation arguments =>
      obtain ⟨_, _, extra, matched, merged⟩ := mem_relationQueryStep.mp answered
      refine merge_elsewhere extra (fun entry inside same => ?_) merged
      exact absent (same ▸ relationArgs_names matched entry inside)
    | _ => cases asks

end Engine

/-! ## What stands around the rest of a purse -/

mutual
  /-- Built from constructors and variables only. -/
  def simple : Pattern → Bool
    | .fvar _ => true
    | .apply _ arguments => simpleList arguments
    | _ => false

  def simpleList : List Pattern → Bool
    | [] => true
    | pattern :: patterns => simple pattern && simpleList patterns
end

mutual
  theorem firstOrder_of_simple : ∀ {pattern : Pattern}, simple pattern = true → FirstOrder pattern
    | .fvar name, _ => .metavariable name
    | .apply label arguments, plain =>
        .constructor label arguments (firstOrder_of_simpleList (by simpa [simple] using plain))
    | .bvar _, plain | .lambda _ _, plain | .multiLambda _ _ _, plain | .subst _ _, plain | .collection _ _ _,
        plain => by
        simp [simple] at plain

  theorem firstOrder_of_simpleList : ∀ {patterns : List Pattern}, simpleList patterns = true →
      ∀ pattern ∈ patterns, FirstOrder pattern
    | [], _, _, inside => by cases inside
    | first :: later, plain, pattern, inside => by
        simp only [simpleList, Bool.and_eq_true] at plain
        rcases List.mem_cons.mp inside with same | inside
        · exact same ▸ firstOrder_of_simple plain.1
        · exact firstOrder_of_simpleList plain.2 pattern inside
end

/-- A place below constructors only, among terms built from constructors and variables. -/
def simpleAround : OneHoleContext → Bool
  | .hole => true
  | .apply _ before inner after => simpleList before && simpleAround inner && simpleList after
  | _ => false

/-- The names in what stands around the place. -/
def around (context : OneHoleContext) : List String := (context.fill (.bvar 0)).freeFvarNames

theorem mem_names_fill {name : String} {pattern : Pattern} : ∀ {context : OneHoleContext}, simpleAround context = true →
    (name ∈ (context.fill pattern).freeFvarNames ↔ name ∈ around context ∨ name ∈ pattern.freeFvarNames)
  | .hole, _ => by simp [around, OneHoleContext.fill, Pattern.freeFvarNames]
  | .apply _ before inner after, plain => by
      simp only [simpleAround, Bool.and_eq_true] at plain
      have rest := mem_names_fill (name := name) (pattern := pattern) plain.1.2
      simp only [around, OneHoleContext.fill, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap,
        List.flatMap_append, List.flatMap_cons, List.mem_append] at rest ⊢
      rw [rest]
      tauto
  | .lambda _ _, plain | .multiLambda _ _ _, plain | .substBody _ _, plain | .substReplacement _ _, plain
  | .collection _ _ _ _ _, plain => by simp [simpleAround] at plain

theorem firstOrder_fill {pattern : Pattern} (within : FirstOrder pattern) : ∀ {context : OneHoleContext},
    simpleAround context = true → FirstOrder (context.fill pattern)
  | .hole, _ => within
  | .apply label before inner after, plain => by
      simp only [simpleAround, Bool.and_eq_true] at plain
      refine .constructor label _ fun argument inside => ?_
      rcases List.mem_append.mp inside with inside | inside
      · exact firstOrder_of_simpleList plain.1.1 argument inside
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact firstOrder_fill within plain.1.2
        · exact firstOrder_of_simpleList plain.2 argument inside
  | .lambda _ _, plain | .multiLambda _ _ _, plain | .substBody _ _, plain | .substReplacement _ _, plain
  | .collection _ _ _ _ _, plain => by simp [simpleAround] at plain

theorem substitutionFree_of_simple : ∀ {context : OneHoleContext}, simpleAround context = true →
    context.substitutionFree = true
  | .hole, _ => rfl
  | .apply _ _ inner _, plain => by
      simp only [simpleAround, Bool.and_eq_true] at plain
      exact substitutionFree_of_simple (context := inner) plain.1.2
  | .lambda _ _, plain | .multiLambda _ _ _, plain | .substBody _ _, plain | .substReplacement _ _, plain
  | .collection _ _ _ _ _, plain => by simp [simpleAround] at plain

/-- What stands around the place depends only on what its names are bound to. -/
theorem instantiate_congr {first second : Bindings} : ∀ {context : OneHoleContext}, simpleAround context = true →
    AgreeOn first second (around context) → context.instantiate first = context.instantiate second
  | .hole, _, _ => rfl
  | .apply label before inner after, plain, agree => by
      simp only [simpleAround, Bool.and_eq_true] at plain
      simp only [around, AgreeOn, OneHoleContext.fill, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap,
        List.flatMap_append, List.flatMap_cons, List.mem_append] at agree
      have rest := instantiate_congr (first := first) (second := second) plain.1.2 fun name inside =>
        agree name (.inr (.inl inside))
      simp only [OneHoleContext.instantiate, rest]
      congr 1
      · exact List.map_congr_left fun pattern inside => applyBindings_congr pattern fun name mentioned =>
          agree name (.inl (List.mem_flatMap.mpr ⟨pattern, inside, mentioned⟩))
      · exact List.map_congr_left fun pattern inside => applyBindings_congr pattern fun name mentioned =>
          agree name (.inr (.inr (List.mem_flatMap.mpr ⟨pattern, inside, mentioned⟩)))
  | .lambda _ _, plain, _ | .multiLambda _ _ _, plain, _ | .substBody _ _, plain, _ | .substReplacement _ _, plain, _
  | .collection _ _ _ _ _, plain, _ => by simp [simpleAround] at plain

/-- Without binders above it, a use of a variable is not lifted. -/
theorem scoped_simple (sites : Pattern) (bindings : Bindings) : ∀ {pattern : Pattern}, FirstOrder pattern →
    applyBindingsScoped sites bindings 0 pattern = applyBindings bindings pattern
  | .fvar name, _ => applyBindingsScoped_fvar_zero sites bindings name
  | .apply label arguments, plain => by
      cases plain with
      | constructor _ _ children =>
        simp only [applyBindingsScoped_apply, applyBindings, Pattern.apply.injEq, true_and]
        exact List.map_congr_left fun argument inside => scoped_simple sites bindings (children argument inside)
  | .bvar _, plain | .lambda _ _, plain | .multiLambda _ _ _, plain | .subst _ _, plain | .collection _ _ _, plain => by
      cases plain

mutual
  /-- The right side is built alike when the names in it are bound to the same and stand under as many binders on the
  left. -/
  theorem scoped_alike {here there : Pattern} {first second : Bindings} : ∀ (depth : ℕ) (pattern : Pattern),
      (∀ name ∈ pattern.freeFvarNames, first.find? (·.1 == name) = second.find? (·.1 == name) ∧
        captureDepth name 0 here = captureDepth name 0 there) →
      applyBindingsScoped here first depth pattern = applyBindingsScoped there second depth pattern
    | _, .bvar _, _ => rfl
    | depth, .fvar name, same => by
        obtain ⟨found, depths⟩ := same name (by simp [Pattern.freeFvarNames])
        simp only [applyBindingsScoped, found, depths]
    | depth, .apply label arguments, same => by
        simp only [applyBindingsScoped]
        rw [scopedList_alike depth arguments (by simpa [Pattern.freeFvarNames] using same)]
    | depth, .lambda _ body, same => by
        simp only [applyBindingsScoped]
        rw [scoped_alike (depth + 1) body (by simpa [Pattern.freeFvarNames] using same)]
    | depth, .multiLambda arity _ body, same => by
        simp only [applyBindingsScoped]
        rw [scoped_alike (depth + arity) body (by simpa [Pattern.freeFvarNames] using same)]
    | depth, .subst body value, same => by
        simp only [Pattern.freeFvarNames, List.mem_append] at same
        simp only [applyBindingsScoped]
        rw [scoped_alike (depth + 1) body fun name inside => same name (.inl inside),
          scoped_alike depth value fun name inside => same name (.inr inside)]
    | depth, .collection kind elements rest, same => by
        simp only [Pattern.freeFvarNames, List.mem_append] at same
        have spliced : restSplice here first depth kind rest = restSplice there second depth kind rest := by
          cases rest with
          | none => rfl
          | some name =>
            obtain ⟨found, depths⟩ := same name (.inr (by simp))
            simp only [restSplice, found, depths]
        simp only [applyBindingsScoped, spliced]
        rw [scopedList_alike depth elements fun name inside => same name (.inl inside)]

  theorem scopedList_alike {here there : Pattern} {first second : Bindings} : ∀ (depth : ℕ) (patterns : List Pattern),
      (∀ name ∈ Pattern.freeFvarNamesList patterns, first.find? (·.1 == name) = second.find? (·.1 == name) ∧
        captureDepth name 0 here = captureDepth name 0 there) →
      applyBindingsScopedList here first depth patterns = applyBindingsScopedList there second depth patterns
    | _, [], _ => rfl
    | depth, pattern :: patterns, same => by
        simp only [Pattern.freeFvarNamesList, List.mem_append] at same
        simp only [applyBindingsScopedList]
        rw [scoped_alike depth pattern fun name inside => same name (.inl inside),
          scopedList_alike depth patterns fun name inside => same name (.inr inside)]
end

mutual
  /-- A name that does not occur stands nowhere. -/
  theorem captureDepth_none {name : String} : ∀ (depth : ℕ) (pattern : Pattern), name ∉ pattern.freeFvarNames →
      captureDepth name depth pattern = none
    | _, .bvar _, _ => rfl
    | _, .fvar other, absent => by
        simp only [Pattern.freeFvarNames, List.mem_singleton] at absent
        simp [captureDepth, Ne.symm absent]
    | depth, .apply _ arguments, absent => by
        simp only [captureDepth]
        exact captureDepthList_none depth arguments (by simpa [Pattern.freeFvarNames] using absent)
    | depth, .lambda _ body, absent => by
        simp only [captureDepth]
        exact captureDepth_none _ body (by simpa [Pattern.freeFvarNames] using absent)
    | depth, .multiLambda _ _ body, absent => by
        simp only [captureDepth]
        exact captureDepth_none _ body (by simpa [Pattern.freeFvarNames] using absent)
    | depth, .subst body value, absent => by
        simp only [Pattern.freeFvarNames, List.mem_append, not_or] at absent
        simp only [captureDepth, captureDepth_none _ body absent.1, captureDepth_none _ value absent.2]
    | depth, .collection _ elements rest, absent => by
        simp only [Pattern.freeFvarNames, List.mem_append, not_or] at absent
        simp only [captureDepth, captureDepthList_none _ elements absent.1]
        cases rest with
        | none => rfl
        | some other =>
          have different : other ≠ name := by simpa using Ne.symm (by simpa using absent.2 : name ≠ other)
          simp [different]

  theorem captureDepthList_none {name : String} : ∀ (depth : ℕ) (patterns : List Pattern),
      name ∉ Pattern.freeFvarNamesList patterns → captureDepthList name depth patterns = none
    | _, [], _ => rfl
    | depth, pattern :: patterns, absent => by
        simp only [Pattern.freeFvarNamesList, List.mem_append, not_or] at absent
        simp only [captureDepthList, captureDepth_none depth pattern absent.1,
            captureDepthList_none depth patterns absent.2]
end

/-! ## The construction -/

/-- **The words of a purse**: the constructor that puts a term beside a purse, the name under which a rewrite holds its
purse, the sorts of purses and of terms beside a purse, and what the types and the grammar get in addition. -/
structure Purse where
  pair : String
  held : String
  purseSort : TypeExpr
  pairSort : TypeExpr
  types : List TypeDecl := []
  terms : List GrammarRule := []

namespace Purse

variable (w : Purse)

/-- A term beside a purse. -/
def beside (term purse : Pattern) : Pattern := .apply w.pair [term, purse]

/-- The name of the purse after `i` conditions that are steps: `R`, `R'`, `R''`, and so on. -/
def var (i : ℕ) : String := w.held ++ String.ofList (List.replicate i '\'')

/-- The names of purses. -/
def Own (name : String) : Prop := ∃ i, name = w.var i

theorem length_var (i : ℕ) : (w.var i).length = w.held.length + i := by
  simp [var, String.length_append]

theorem var_injective {i j : ℕ} (same : w.var i = w.var j) : i = j := by
  have lengths := congrArg String.length same
  simp only [length_var] at lengths
  omega

/-- Is it the name of a purse? -/
def owns (name : String) : Bool := (List.range (name.length + 1)).any fun i => name == w.var i

theorem owns_iff {name : String} : w.owns name = true ↔ w.Own name := by
  simp only [owns, List.any_eq_true, List.mem_range, beq_iff_eq, Own]
  constructor
  · rintro ⟨i, _, same⟩
    exact ⟨i, same⟩
  · rintro ⟨i, same⟩
    refine ⟨i, ?_, same⟩
    have lengths := congrArg String.length same
    rw [length_var] at lengths
    omega

end Purse

/-- **What a rewrite does with the purse**: what it takes off when it begins, and what it puts back when it is done,
each as what stands around the rest. A price is taken off, and nothing is put back.

Before anything fires, the conditions `asks` must hold: relations between the rest of the purse, called by the name
under which the rewrite holds its purse, and the variables of the left side. So a purse can be a number that must be
large enough. -/
structure Toll where
  takes : OneHoleContext
  leaves : OneHoleContext := .hole
  asks : List Premise := []

/-- The conditions of a rewrite, with the purse handed through those that are steps, one after the other. -/
def threaded (w : Purse) : ℕ → List Premise → List Premise
  | _, [] => []
  | i, .congruence source target :: later =>
      .congruence (w.beside source (.fvar (w.var i))) (w.beside target (.fvar (w.var (i + 1)))) ::
        threaded w (i + 1) later
  | i, .scopedStep step :: later =>
      .scopedStep { step with
        resultType := w.pairSort
        source := w.beside step.source (.fvar (w.var i))
        target := w.beside step.target (.fvar (w.var (i + 1))) } :: threaded w (i + 1) later
  | i, condition :: later => condition :: threaded w i later

/-- How many of the conditions are steps. -/
def stepCount : List Premise → ℕ
  | [] => 0
  | .congruence _ _ :: later | .scopedStep _ :: later => stepCount later + 1
  | _ :: later => stepCount later

/-- Where a declared use of a variable stands in the rewrite with a purse: in the term, which is the first part of a
term beside a purse. The conditions of the rewrite come after so many conditions on the purse. -/
def moved (asked : ℕ) (conditions : List Premise) (occurrence : MetavariableOccurrence) : MetavariableOccurrence :=
  match occurrence.site with
  | .left | .right => { occurrence with path := 0 :: occurrence.path }
  | .premise index quantifiers argument =>
      let site := RulePatternSite.premise (asked + index) quantifiers argument
      match conditions[index]? with
      | some (.congruence _ _) | some (.scopedStep _) => { occurrence with site, path := 0 :: occurrence.path }
      | _ => { occurrence with site }

/-- **A rewrite with a purse.** The left side has a purse beside it from which something is taken off, the conditions on
the purse come first, each condition that is a step gets what the one before has left, and the right side has the rest
beside it. What the rewrite declares of its variables under binders is kept, and a purse depends on no binder. -/
def withPurse (w : Purse) (toll : Toll) (rewrite : RewriteRule) : RewriteRule where
  name := rewrite.name
  typeContext := rewrite.typeContext ++
    (List.range (stepCount rewrite.premises + 1)).map fun i => (w.var i, w.purseSort)
  premises := toll.asks ++ threaded w 0 rewrite.premises
  left := w.beside rewrite.left (toll.takes.fill (.fvar (w.var 0)))
  right := w.beside rewrite.right (toll.leaves.fill (.fvar (w.var (stepCount rewrite.premises))))
  bindings := rewrite.bindings.map fun spec =>
    { dependencies := spec.dependencies ++ (List.range (stepCount rewrite.premises + 1)).map fun i => (w.var i, [])
      occurrences := spec.occurrences.map (moved toll.asks.length rewrite.premises) }

/-- **A language definition with a purse**: its sorts and words and those of the purse, its equations, and its rewrites
with a purse. -/
def layered (w : Purse) (toll : RewriteRule → Toll) (language : LanguageDef.Source) : LanguageDef.Source where
  name := language.name ++ "/" ++ w.pair
  types := language.types ++ w.types
  terms := language.terms ++ w.terms
  equations := language.equations
  rewrites := language.rewrites.map fun rewrite => withPurse w (toll rewrite) rewrite

/-! ### What is asked of a definition -/

/-- No step occurs in the condition. -/
def still : Premise → Bool
  | .congruence _ _ | .scopedStep _ => false
  | .forAll _ _ body => still body
  | .freshness _ | .relationQuery _ _ => true

/-- No step occurs in what is asked for each element of a collection. -/
def stepsOutside : Premise → Bool
  | .forAll _ _ body => still body
  | _ => true

/-- **The purse can be written into the rewrite**: the names of purses are new, what is taken off is built from
constructors and the variables of the left side, what is put back from constructors and variables, a condition on the
purse is a relation or a freshness between the rest of the purse and the variables of the left side, and no condition of
the rewrite asks for a step of each element of a collection. -/
structure Fits (w : Purse) (toll : Toll) (rewrite : RewriteRule) : Prop where
  left : ∀ name ∈ rewrite.left.freeFvarNames, ¬ w.Own name
  right : ∀ name ∈ rewrite.right.freeFvarNames, ¬ w.Own name
  conditions : ∀ condition ∈ rewrite.premises, (∀ name ∈ conditionNames condition, ¬ w.Own name) ∧
    stepsOutside condition = true
  takes : simpleAround toll.takes = true
  known : ∀ name ∈ around toll.takes, name ∈ rewrite.left.freeFvarNames
  leaves : simpleAround toll.leaves = true
  returned : ∀ name ∈ around toll.leaves, ¬ w.Own name
  asks : ∀ condition ∈ toll.asks, asked condition = true ∧
    ∀ name ∈ conditionNames condition, name ∈ rewrite.left.freeFvarNames ∨ name = w.var 0

/-- The same as a computation. -/
def fits (w : Purse) (toll : Toll) (rewrite : RewriteRule) : Bool :=
  rewrite.left.freeFvarNames.all (fun name => !w.owns name) &&
    rewrite.right.freeFvarNames.all (fun name => !w.owns name) &&
    rewrite.premises.all (fun condition => (conditionNames condition).all (fun name => !w.owns name) &&
      stepsOutside condition) &&
    simpleAround toll.takes && (around toll.takes).all (fun name => rewrite.left.freeFvarNames.contains name) &&
    simpleAround toll.leaves && (around toll.leaves).all (fun name => !w.owns name) &&
    toll.asks.all fun condition => asked condition &&
      (conditionNames condition).all fun name => rewrite.left.freeFvarNames.contains name || name == w.var 0

theorem fits_sound {w : Purse} {toll : Toll} {rewrite : RewriteRule} (checked : fits w toll rewrite = true) :
    Fits w toll rewrite := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_iff_mem, Bool.or_eq_true,
    beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨left, right⟩, conditions⟩, takes⟩, known⟩, leaves⟩, returned⟩, asks⟩ := checked
  have new : ∀ {name : String}, w.owns name = false → ¬ w.Own name := fun {name} no yes => by
    rw [w.owns_iff.mpr yes] at no
    cases no
  exact ⟨fun name inside => new (left name inside), fun name inside => new (right name inside),
    fun condition listed => ⟨fun name inside => new ((conditions condition listed).1 name inside),
      (conditions condition listed).2⟩,
    takes, known, leaves, fun name inside => new (returned name inside), asks⟩

/-- The purse can be written into each rewrite of the language. -/
def FitsAll (w : Purse) (toll : RewriteRule → Toll) (language : LanguageDef.Source) : Prop :=
  ∀ rewrite ∈ language.rewrites, Fits w (toll rewrite) rewrite

theorem fitsAll_of_check {w : Purse} {toll : RewriteRule → Toll} {language : LanguageDef.Source}
    (checked : language.rewrites.all (fun rewrite => fits w (toll rewrite) rewrite) = true) : FitsAll w toll language :=
  fun rewrite listed => fits_sound (List.all_eq_true.mp checked rewrite listed)

/-! ## What a firing does with the purse -/

/-- **The conditions on the purse hold** for what the left side has matched and for this rest. The answers do not depend
on the language (`Local`), so it does not matter in which one they are asked. -/
def Granted (base : BasePremiseEvaluator) (w : Purse) (toll : Toll) (bindings : Bindings) (rest : Pattern) : Prop :=
  ∀ condition ∈ toll.asks, ∃ (language : LanguageDef.Source) (answer : Bindings),
    answer ∈ base language ((w.var 0, rest) :: bindings) condition

/-- Where nothing is asked, it is granted. -/
theorem granted_of_nil {base : BasePremiseEvaluator} {w : Purse} {toll : Toll} (nothing : toll.asks = [])
    (bindings : Bindings) (rest : Pattern) : Granted base w toll bindings rest := by
  intro condition listed
  rw [nothing] at listed
  cases listed

mutual
  /-- **What has fired takes from the purse and puts back.** The rewrite at the root takes off what it takes, its
  conditions on the rest hold, what has fired in its conditions does its part, one after the other, and then the rewrite
  puts back what it leaves. -/
  def Pays (base : BasePremiseEvaluator) (w : Purse) (toll : RewriteRule → Toll) : Firing → Pattern → Pattern → Prop
    | .of rewrite bindings within, before, after => ∃ first last,
        before = ((toll rewrite).takes.instantiate bindings).fill first ∧ Granted base w (toll rewrite) bindings first ∧
          PayInTurn base w toll within first last ∧ after = ((toll rewrite).leaves.instantiate bindings).fill last

  /-- Several firings do it one after the other. -/
  def PayInTurn (base : BasePremiseEvaluator) (w : Purse) (toll : RewriteRule → Toll) :
      List Firing → Pattern → Pattern → Prop
    | [], before, after => before = after
    | firing :: others, before, after => ∃ between, Pays base w toll firing before between ∧
        PayInTurn base w toll others between after
end

theorem payInTurn_append {base : BasePremiseEvaluator} {w : Purse} {toll : RewriteRule → Toll} :
    ∀ {firings others : List Firing} {before after : Pattern}, PayInTurn base w toll (firings ++ others) before after ↔
      ∃ between, PayInTurn base w toll firings before between ∧ PayInTurn base w toll others between after
  | [], others, before, after => by simp [PayInTurn]
  | firing :: firings, others, before, after => by
      simp only [List.cons_append, PayInTurn, payInTurn_append]
      constructor
      · rintro ⟨first, pays, between, rest, more⟩
        exact ⟨between, ⟨first, pays, rest⟩, more⟩
      · rintro ⟨between, ⟨first, pays, rest⟩, more⟩
        exact ⟨first, pays, between, rest, more⟩

mutual
  /-- **The same has fired, with a purse**: the same rewrites with a purse, with the same bindings but for the names of
  purses. -/
  inductive WithPurse (w : Purse) (toll : RewriteRule → Toll) : Firing → Firing → Prop where
    | of {rewrite : RewriteRule} {bindings others : Bindings} {within inside : List Firing} :
        Alike w.Own bindings others → AllWithPurse w toll within inside →
        WithPurse w toll (.of rewrite bindings within) (.of (withPurse w (toll rewrite) rewrite) others inside)

  inductive AllWithPurse (w : Purse) (toll : RewriteRule → Toll) : List Firing → List Firing → Prop where
    | nil : AllWithPurse w toll [] []
    | cons {firing other : Firing} {firings others : List Firing} :
        WithPurse w toll firing other → AllWithPurse w toll firings others →
        AllWithPurse w toll (firing :: firings) (other :: others)
end

theorem AllWithPurse.append {w : Purse} {toll : RewriteRule → Toll} : ∀ {first others second more : List Firing},
    AllWithPurse w toll first others → AllWithPurse w toll second more →
      AllWithPurse w toll (first ++ second) (others ++ more)
  | _, _, _, _, .nil, later => later
  | _, _, _, _, .cons one rest, later => .cons one (rest.append later)

/-! ## Conditions without steps are answered alike -/

section Conditions

variable {base : BasePremiseEvaluator}

theorem find_extends {bindings result : Bindings} (extension : BindingsExtends bindings result) {name : String}
    {entry : String × Pattern} (found : bindings.find? (·.1 == name) = some entry) :
    result.find? (·.1 == name) = some entry := find_preserved extension found

/-- What is bound before a condition is bound after it. -/
theorem conditionFires_extends (answers : Local base) {language : LanguageDef.Source} {depth : ℕ} {condition : Premise}
    {bindings result : Bindings} {within : List Firing} :
    ConditionFires base language depth bindings condition result within → BindingsExtends bindings result
  | .freshness answered => answers.keeps rfl answered
  | .relationQuery answered => answers.keeps rfl answered
  | .forAll _ _ => fun _ _ found => found
  | .congruence _ _ merged => merge_extends merged
  | .scopedRoot _ _ _ merged => merge_extends merged

theorem conditionsFire_extends (answers : Local base) {language : LanguageDef.Source} {depth : ℕ} :
    ∀ {conditions : List Premise} {bindings result : Bindings} {within : List Firing},
      ConditionsFire base language depth bindings conditions result within → BindingsExtends bindings result
  | _, _, _, _, .nil _ => fun _ _ found => found
  | _, _, _, _, .cons first later => fun name value found =>
      conditionsFire_extends answers later name value (conditionFires_extends answers first name value found)

/-- A condition without steps binds only names that occur in it. -/
theorem still_elsewhere (answers : Local base) {language : LanguageDef.Source} {depth : ℕ} {condition : Premise}
    {bindings result : Bindings} {within : List Firing} {name : String} (quiet : still condition = true)
    (absent : name ∉ conditionNames condition)
    (fires : ConditionFires base language depth bindings condition result within) :
    result.find? (·.1 == name) = bindings.find? (·.1 == name) := by
  cases fires with
  | freshness answered => exact answers.elsewhere rfl absent answered
  | relationQuery answered => exact answers.elsewhere rfl absent answered
  | forAll _ _ => rfl
  | congruence _ _ _ | scopedRoot _ _ _ _ => cases quiet

/-- A condition without steps holds in one language as in another, for bindings that are alike. -/
theorem still_alike (answers : Local base) {here there : LanguageDef.Source} {depth deep : ℕ} {away : String → Prop}
    {condition : Premise} : ∀ {bindings others result : Bindings} {within : List Firing}, still condition = true →
      (∀ name ∈ conditionNames condition, ¬ away name) → Alike away bindings others →
        ConditionFires base here depth bindings condition result within →
          within = [] ∧ ∃ other, ConditionFires base there deep others condition other [] ∧ Alike away result other :=
          by
  induction condition with
  | freshness fresh =>
    intro bindings others result within _ names alike fires
    cases fires with
    | freshness answered =>
      obtain ⟨other, answers', alike'⟩ := answers.alike (there := there) rfl names alike answered
      exact ⟨rfl, other, .freshness answers', alike'⟩
  | relationQuery relation arguments =>
    intro bindings others result within _ names alike fires
    cases fires with
    | relationQuery answered =>
      obtain ⟨other, answers', alike'⟩ := answers.alike (there := there) rfl names alike answered
      exact ⟨rfl, other, .relationQuery answers', alike'⟩
  | congruence _ _ | scopedStep _ => intro _ _ _ _ quiet; cases quiet
  | forAll collection parameter body bodyAlike =>
    intro bindings others result within quiet names alike fires
    simp only [conditionNames, List.mem_cons, forall_eq_or_imp] at names
    cases fires with
    | forAll found each =>
      have looked : others.lookup collection = bindings.lookup collection := by
        simp only [Bindings.lookup]
        rw [alike _ names.1]
      have all : ∀ {elements : List Pattern} {within : List Firing},
          ForAllFires base here depth bindings parameter body elements within →
            within = [] ∧ ForAllFires base there deep others parameter body elements [] := by
        intro elements
        induction elements with
        | nil =>
          intro within each
          cases each
          exact ⟨rfl, .nil⟩
        | cons element elements more =>
          intro within each
          cases each with
          | cons first later =>
            obtain ⟨nothing, other, one, _⟩ := bodyAlike quiet names.2.2 (alike.bindParameter parameter element) first
            obtain ⟨none, rest⟩ := more later
            exact ⟨by rw [nothing, none]; rfl, .cons one rest⟩
      obtain ⟨nothing, each'⟩ := all each
      exact ⟨nothing, others, .forAll (looked ▸ found) each', alike⟩

/-- Conditions one after the other, in two parts. -/
theorem conditionsFire_append {language : LanguageDef.Source} {depth : ℕ} : ∀ {first second : List Premise}
    {bindings result : Bindings} {within : List Firing},
    ConditionsFire base language depth bindings (first ++ second) result within ↔ ∃ middle one two,
      ConditionsFire base language depth bindings first middle one ∧
        ConditionsFire base language depth middle second result two ∧ within = one ++ two
  | [], second, bindings, result, within => by
      constructor
      · exact fun fires => ⟨bindings, [], within, .nil _, fires, rfl⟩
      · rintro ⟨middle, one, two, first, later, rfl⟩
        cases first
        exact later
  | condition :: first, second, bindings, result, within => by
      constructor
      · intro fires
        cases fires with
        | cons one later =>
          obtain ⟨middle, inner, two, more, rest, rfl⟩ := conditionsFire_append.mp later
          exact ⟨middle, _, two, .cons one more, rest, (List.append_assoc _ _ _).symm⟩
      · rintro ⟨middle, _, two, fires, rest, rfl⟩
        cases fires with
        | cons one more =>
          rw [List.append_assoc]
          exact .cons one (conditionsFire_append.mpr ⟨middle, _, two, more, rest, rfl⟩)

/-- What is asked is answered by the evaluator, and nothing fires in it. -/
theorem asked_fires_iff {language : LanguageDef.Source} {depth : ℕ} {condition : Premise} (asks : asked condition = true)
    {bindings result : Bindings} {within : List Firing} :
    ConditionFires base language depth bindings condition result within ↔
      within = [] ∧ result ∈ base language bindings condition := by
  constructor
  · intro fires
    cases fires with
    | freshness answered => exact ⟨rfl, answered⟩
    | relationQuery answered => exact ⟨rfl, answered⟩
    | forAll _ _ | congruence _ _ _ | scopedRoot _ _ _ _ => cases asks
  · rintro ⟨rfl, answered⟩
    cases condition with
    | freshness _ => exact .freshness answered
    | relationQuery _ _ => exact .relationQuery answered
    | forAll _ _ _ | congruence _ _ | scopedStep _ => cases asks

/-- The two look up each name to the same entry. -/
abbrev Same (first second : Bindings) : Prop := Alike (fun _ => False) first second

/-- What is asked of names that are bound binds nothing. -/
theorem same_of_answer (answers : Local base) {language : LanguageDef.Source} {condition : Premise}
    (asks : asked condition = true) {bindings result : Bindings}
    (bound : ∀ name ∈ conditionNames condition, ∃ value, bindings.find? (·.1 == name) = some (name, value))
    (answered : result ∈ base language bindings condition) : Same bindings result := by
  intro name _
  by_cases mentioned : name ∈ conditionNames condition
  · obtain ⟨value, found⟩ := bound name mentioned
    rw [found, answers.keeps asks answered name value found]
  · exact (answers.elsewhere asks mentioned answered).symm

/-- **Conditions on names that are bound**: they hold together exactly when each one is answered, nothing fires in them,
and they bind nothing. -/
theorem asked_all_iff (answers : Local base) {language : LanguageDef.Source} {depth : ℕ} : ∀ {conditions : List Premise}
    {bindings result : Bindings} {within : List Firing}, (∀ condition ∈ conditions, asked condition = true ∧
      ∀ name ∈ conditionNames condition, ∃ value, bindings.find? (·.1 == name) = some (name, value)) →
    (ConditionsFire base language depth bindings conditions result within →
      within = [] ∧ Same bindings result ∧
        ∀ condition ∈ conditions, ∃ answer, answer ∈ base language bindings condition)
  | [], bindings, result, within, _, fires => by
      cases fires
      exact ⟨rfl, fun _ _ => rfl, fun _ inside => by cases inside⟩
  | condition :: conditions, bindings, result, within, good, fires => by
      obtain ⟨asks, bound⟩ := good condition List.mem_cons_self
      cases fires with
      | cons first later =>
        obtain ⟨rfl, answered⟩ := (asked_fires_iff asks).mp first
        have same := same_of_answer answers asks bound answered
        have more : ∀ other ∈ conditions, asked other = true ∧ ∀ name ∈ conditionNames other, ∃ value,
            List.find? (·.1 == name) _ = some (name, value) := fun other inside =>
          have good := good other (List.mem_cons_of_mem _ inside)
          ⟨good.1, fun name mentioned => (same name id) ▸ good.2 name mentioned⟩
        obtain ⟨rfl, same', all⟩ := asked_all_iff answers more later
        refine ⟨rfl, fun name here => (same name here).trans (same' name here), fun other inside => ?_⟩
        rcases List.mem_cons.mp inside with rfl | inside
        · exact ⟨_, answered⟩
        · obtain ⟨answer, answered'⟩ := all other inside
          obtain ⟨answer', there, _⟩ := answers.alike (there := language) (good other (List.mem_cons_of_mem _ inside)).1
            (fun _ _ => id) same.symm answered'
          exact ⟨answer', there⟩

theorem asked_all_hold (answers : Local base) {language : LanguageDef.Source} {depth : ℕ} : ∀ {conditions : List Premise}
    {bindings : Bindings}, (∀ condition ∈ conditions, asked condition = true ∧
      (∀ name ∈ conditionNames condition, ∃ value, bindings.find? (·.1 == name) = some (name, value)) ∧
        ∃ answer, answer ∈ base language bindings condition) →
    ∃ result, ConditionsFire base language depth bindings conditions result [] ∧ Same bindings result
  | [], bindings, _ => ⟨bindings, .nil _, fun _ _ => rfl⟩
  | condition :: conditions, bindings, good => by
      obtain ⟨asks, bound, answer, answered⟩ := good condition List.mem_cons_self
      have same := same_of_answer answers asks bound answered
      obtain ⟨result, holds, same'⟩ := asked_all_hold answers (language := language) (depth := depth)
        (conditions := conditions) (bindings := answer) fun other inside => by
          obtain ⟨asks', bound', answer', answered'⟩ := good other (List.mem_cons_of_mem _ inside)
          obtain ⟨answer'', there, _⟩ := answers.alike (there := language) asks' (fun _ _ => id) same answered'
          exact ⟨asks', fun name mentioned => (same name id) ▸ bound' name mentioned, answer'', there⟩
      exact ⟨result, .cons (first := []) ((asked_fires_iff asks).mpr ⟨rfl, answered⟩) holds,
        fun name here => (same name here).trans (same' name here)⟩

/-- The answer to the conditions on a purse depends only on what their names are bound to. -/
theorem granted_congr (answers : Local base) {w : Purse} {toll : Toll} {away : String → Prop}
    (asks : ∀ condition ∈ toll.asks, asked condition = true ∧ ∀ name ∈ conditionNames condition, ¬ away name)
    {bindings others : Bindings} (alike : Alike away bindings others) {rest : Pattern}
    (granted : Granted base w toll bindings rest) : Granted base w toll others rest := by
  intro condition listed
  obtain ⟨language, answer, answered⟩ := granted condition listed
  obtain ⟨other, there, _⟩ := answers.alike (there := language) (asks condition listed).1 (asks condition listed).2
    (alike.cons (w.var 0, rest)) answered
  exact ⟨language, other, there⟩

end Conditions

/-! ## The bindings of a rewrite with a purse -/

/-- `others` binds the names of the rewrite as `bindings` does, and holds `rest` as the purse after `i` steps. -/
structure Carries (w : Purse) (i : ℕ) (rest : Pattern) (bindings others : Bindings) : Prop where
  alike : Alike w.Own bindings others
  held : others.find? (·.1 == w.var i) = some (w.var i, rest)
  later : ∀ j, i < j → others.find? (·.1 == w.var j) = none

theorem Carries.same {w : Purse} {i : ℕ} {rest : Pattern} {bindings others more : Bindings}
    (carries : Carries w i rest bindings others) (same : Same others more) : Carries w i rest bindings more :=
  ⟨fun name here => (carries.alike name here).trans (same name id), (same _ id).symm.trans carries.held,
    fun j later => (same _ id).symm.trans (carries.later j later)⟩

section Pairs

variable {w : Purse}

theorem beside_injective {term other purse rest : Pattern} (same : w.beside term purse = w.beside other rest) :
    term = other ∧ purse = rest := by
  simpa [Purse.beside] using same

/-- What matches a term beside a purse is a term beside a purse, part by part. -/
theorem match_beside {term purse source : Pattern} {bindings : Bindings} :
    bindings ∈ matchPattern (w.beside term purse) source ↔
      ∃ found rest first second, source = w.beside found rest ∧ first ∈ matchPattern term found ∧
        second ∈ matchPattern purse rest ∧ mergeBindings first second = some bindings := by
  constructor
  · intro matched
    have related := matchPattern_sound matched
    unfold Purse.beside at related
    cases related with
    | apply arguments _ =>
      cases arguments with
      | cons one more merged =>
        cases more with
        | cons two none merged' =>
          cases none
          have same := Option.some.inj ((show some _ = _ from rfl).symm.trans merged' : some _ = some _)
          exact ⟨_, _, _, _, rfl, matchRel_complete one, matchRel_complete (same ▸ two), merged⟩
  · rintro ⟨found, rest, first, second, rfl, one, two, merged⟩
    exact matchRel_complete (.apply (.cons (matchPattern_sound one)
      (.cons (matchPattern_sound two) .nil (by simp [mergeBindings])) merged) rfl)

end Pairs

section Sides

variable {w : Purse} {toll : Toll} {rewrite : RewriteRule}

theorem find_none_of_absent {bindings : Bindings} {name : String} (absent : ∀ entry ∈ bindings, entry.1 ≠ name) :
    bindings.find? (·.1 == name) = none :=
  List.find?_eq_none.mpr fun entry inside => by simpa using absent entry inside

theorem fill_same {first second : Pattern} : ∀ {context : OneHoleContext}, simpleAround context = true →
    context.fill first = context.fill second → first = second
  | .hole, _, same => same
  | .apply _ before inner after, plain, same => by
      simp only [simpleAround, Bool.and_eq_true] at plain
      simp only [OneHoleContext.fill, Pattern.apply.injEq, true_and, List.append_cancel_left_eq, List.cons.injEq,
        and_true] at same
      exact fill_same plain.1.2 same
  | .lambda _ _, plain, _ | .multiLambda _ _ _, plain, _ | .substBody _ _, plain, _ | .substReplacement _ _, plain, _
  | .collection _ _ _ _ _, plain, _ => by simp [simpleAround] at plain

/-- What a simple surrounding becomes is one that can be taken off again. -/
theorem instantiate_same {bindings : Bindings} {first second : Pattern} : ∀ {context : OneHoleContext},
    simpleAround context = true →
        (context.instantiate bindings).fill first = (context.instantiate bindings).fill second →
      first = second
  | .hole, _, same => same
  | .apply _ before inner after, plain, same => by
      simp only [simpleAround, Bool.and_eq_true] at plain
      simp only [OneHoleContext.instantiate, OneHoleContext.fill, Pattern.apply.injEq, true_and,
        List.append_cancel_left_eq, List.cons.injEq, and_true] at same
      exact instantiate_same plain.1.2 same
  | .lambda _ _, plain, _ | .multiLambda _ _ _, plain, _ | .substBody _ _, plain, _ | .substReplacement _ _, plain, _
  | .collection _ _ _ _ _, plain, _ => by simp [simpleAround] at plain

/-- Each name of a pattern that has matched is bound. -/
theorem bound_of_matched {pattern term : Pattern} {bindings : Bindings} (matched : bindings ∈ matchPattern pattern term)
    {name : String} (inside : name ∈ pattern.freeFvarNames) : ∃ value,
    bindings.find? (·.1 == name) = some (name, value) := by
  obtain ⟨value, looked⟩ := raw_matching_defined_recursive (matchPattern_sound matched) name inside
  simp only [Bindings.lookup, Option.map_eq_some_iff] at looked
  obtain ⟨entry, found, same⟩ := looked
  have key : entry.1 = name := beq_iff_eq.mp (List.find?_some found :)
  exact ⟨value, by rw [found, ← key, ← same]⟩

/-- **The left side with a purse**: beside what the left side matches, the purse is what is taken off, around a rest. -/
theorem left_carries (fit : Fits w toll rewrite) {term purse : Pattern} {bindings extra others : Bindings}
    (matched : bindings ∈ matchPattern rewrite.left term)
    (taken : extra ∈ matchPattern (toll.takes.fill (.fvar (w.var 0))) purse)
    (merged : mergeBindings bindings extra = some others) :
    ∃ rest, purse = (toll.takes.instantiate bindings).fill rest ∧ Carries w 0 rest bindings others := by
  have extraNames : ∀ entry ∈ extra, entry.1 ∈ around toll.takes ∨ entry.1 = w.var 0 := fun entry inside => by
    have there := (mem_names_fill fit.takes).mp (matched_names taken entry inside)
    simpa [Pattern.freeFvarNames] using there
  have old : ∀ {name : String}, w.Own name → ∀ entry ∈ bindings, entry.1 ≠ name := fun {name} own entry inside same =>
    fit.left _ (matched_names matched entry inside) (same ▸ own)
  have alike : Alike w.Own bindings others := by
    intro name here
    by_cases inside : name ∈ rewrite.left.freeFvarNames
    · obtain ⟨value, found⟩ := bound_of_matched matched inside
      rw [found, merge_extends merged name value found]
    · refine (merge_elsewhere extra (fun entry there same => ?_) merged).symm
      rcases extraNames entry there with known | purse
      · exact inside (same ▸ fit.known _ known)
      · exact here ⟨0, same ▸ purse⟩
  obtain ⟨rest, held⟩ : ∃ rest, others.find? (·.1 == w.var 0) = some (w.var 0, rest) := by
    obtain ⟨value, found⟩ := bound_of_matched taken (name := w.var 0)
      ((mem_names_fill fit.takes).mpr (.inr (by simp [Pattern.freeFvarNames])))
    exact ⟨value, mergeBindings_subsumed_right merged found⟩
  refine ⟨rest, ?_, alike, held, fun j positive => ?_⟩
  · have built := matchRel_correct_of_extends (matchPattern_sound taken)
      (FirstOrder.isMatchCorrect (firstOrder_fill (.metavariable (w.var 0)) fit.takes))
      (fun _ _ found => mergeBindings_subsumed_right merged found)
    rw [OneHoleContext.applyBindings_fill _ _ (substitutionFree_of_simple fit.takes)] at built
    have value : applyBindings others (.fvar (w.var 0)) = rest := by simp [applyBindings, held]
    rw [← built, value, instantiate_congr fit.takes fun name inside =>
        alike name (fit.left name (fit.known name inside))]
  · rw [merge_elsewhere extra (fun entry there same => ?_) merged]
    · exact find_none_of_absent (old ⟨j, rfl⟩)
    · rcases extraNames entry there with known | purse
      · exact fit.left _ (fit.known _ known) ⟨j, same⟩
      · have := w.var_injective (purse.symm.trans same)
        omega

/-- Bindings that agree with what is bound can be merged into it. -/
theorem merge_consistent {environment : Bindings} : ∀ (extra : Bindings) {bindings : Bindings},
    BindingsExtends bindings environment → Compatible environment extra → ∃ result,
    mergeBindings bindings extra = some result
  | [], bindings, _, _ => ⟨bindings, rfl⟩
  | (name, value) :: extra, bindings, extension, compatible => by
      have now : environment.lookup name = some value := compatible _ List.mem_cons_self
      have later : Compatible environment extra := fun entry inside => compatible entry (List.mem_cons_of_mem _ inside)
      simp only [mergeBindings, List.foldlM_cons]
      cases found : bindings.find? (fun entry => entry.1 == name) with
      | none =>
        simp only
        refine merge_consistent extra (fun other content there => ?_) later
        by_cases same : name = other
        · subst same
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at there
          subst there
          simp only [Bindings.lookup, Option.map_eq_some_iff] at now
          obtain ⟨entry, looked, value⟩ := now
          have key : entry.1 = name := beq_iff_eq.mp (List.find?_some looked :)
          rw [looked, ← key, ← value]
        · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr same] at there
          exact extension other content there
      | some entry =>
        have key : entry.1 = name := beq_iff_eq.mp (List.find?_some found :)
        have there := extension name entry.2 (by rw [found, ← key])
        have same : entry.2 = value := by
          simpa [Bindings.lookup, there] using now
        simp only [same, beq_self_eq_true, ite_true]
        exact merge_consistent extra extension later

/-- Whatever the rest is, the left side with a purse matches a term that the left side matches, beside what is taken
off around the rest. -/
theorem left_matches (fit : Fits w toll rewrite) {term : Pattern} {bindings : Bindings} (rest : Pattern)
    (matched : bindings ∈ matchPattern rewrite.left term) :
    ∃ others ∈ matchPattern (w.beside rewrite.left (toll.takes.fill (.fvar (w.var 0))))
        (w.beside term ((toll.takes.instantiate bindings).fill rest)), Carries w 0 rest bindings others := by
  have own : w.Own (w.var 0) := ⟨0, rfl⟩
  have old : ∀ entry ∈ bindings, entry.1 ≠ w.var 0 := fun entry inside same =>
    fit.left _ (matched_names matched entry inside) (same ▸ own)
  have alike : Alike w.Own bindings ((w.var 0, rest) :: bindings) := Alike.put own (fun _ _ => rfl) rest
  have extension : BindingsExtends bindings ((w.var 0, rest) :: bindings) := by
    intro name value found
    have different : (w.var 0 == name) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      rintro rfl
      rw [find_none_of_absent old] at found
      cases found
    simpa only [List.find?_cons, different] using found
  have defined : Defined ((w.var 0, rest) :: bindings) (toll.takes.fill (.fvar (w.var 0))).freeFvarNames := by
    intro name inside
    rcases (mem_names_fill fit.takes).mp inside with known | same
    · obtain ⟨value, found⟩ := bound_of_matched matched (fit.known name known)
      exact ⟨value, by simp only [Bindings.lookup, extension name value found, Option.map_some]⟩
    · obtain rfl : name = w.var 0 := by simpa [Pattern.freeFvarNames] using same
      exact ⟨rest, by simp [Bindings.lookup]⟩
  obtain ⟨extra, taken, compatible, _, _⟩ := match_instance ((w.var 0, rest) :: bindings)
    (firstOrder_fill (.metavariable (w.var 0)) fit.takes) defined
  obtain ⟨others, merged⟩ := merge_consistent extra extension compatible
  have built : applyBindings ((w.var 0, rest) :: bindings) (toll.takes.fill (.fvar (w.var 0))) =
      (toll.takes.instantiate bindings).fill rest := by
    rw [OneHoleContext.applyBindings_fill _ _ (substitutionFree_of_simple fit.takes),
      ← instantiate_congr fit.takes fun name inside => alike name (fit.left name (fit.known name inside))]
    simp [applyBindings]
  rw [built] at taken
  obtain ⟨found, same, carries⟩ := left_carries fit matched (matchRel_complete taken) merged
  obtain rfl := instantiate_same fit.takes same
  exact ⟨others, match_beside.mpr ⟨_, _, _, _, rfl, matched, matchRel_complete taken, merged⟩, carries⟩

/-- **The right side with a purse**: beside what the right side is, what is put back around the last rest. -/
theorem right_beside (fit : Fits w toll rewrite) (here there : LanguageDef.Source) {rest : Pattern} {bindings others :
    Bindings}
    (carries : Carries w (stepCount rewrite.premises) rest bindings others) :
    applyBindingsForRule there (withPurse w toll rewrite) others =
      w.beside (applyBindingsForRule here rewrite bindings) ((toll.leaves.instantiate bindings).fill rest) := by
  rw [applyBindingsForRule_eq_syntactic, applyBindingsForRule_eq_syntactic]
  simp only [applyRuleBindings, withPurse, Purse.beside, applyBindingsScoped_apply, List.map_cons, List.map_nil,
    Pattern.apply.injEq, true_and, List.cons.injEq, and_true]
  constructor
  · refine (scoped_alike 0 rewrite.right fun name inside => ⟨carries.alike name (fit.right name inside), ?_⟩).symm
    simp only [captureDepth, captureDepthList]
    cases captured : captureDepth name 0 rewrite.left with
    | some depth => rfl
    | none =>
      have absent : name ∉ (toll.takes.fill (.fvar (w.var 0))).freeFvarNames := by
        intro there
        rcases (mem_names_fill fit.takes).mp there with known | same
        · obtain ⟨depth, captured'⟩ := Option.isSome_iff_exists.mp
            (captureDepth_isSome_of_mem (depth := 0) (fit.known name known))
          rw [captured] at captured'
          cases captured'
        · exact fit.right name inside ⟨0, by simpa [Pattern.freeFvarNames] using same⟩
      simp [captureDepth_none 0 _ absent]
  · rw [scoped_simple _ _ (firstOrder_fill (.metavariable _) fit.leaves),
      OneHoleContext.applyBindings_fill _ _ (substitutionFree_of_simple fit.leaves),
      ← instantiate_congr fit.leaves fun name inside => carries.alike name (fit.returned name inside)]
    simp [applyBindings, carries.held]

/-- **The conditions on the purse, in the rewrite with a purse**, are the conditions on the rest and on what the left
side has matched. -/
theorem asks_iff {base : BasePremiseEvaluator} (answers : Local base) (fit : Fits w toll rewrite)
    {language : LanguageDef.Source} {depth : ℕ} {term rest : Pattern} {matched bindings others : Bindings}
    (found : matched ∈ matchPattern rewrite.left term) (extends' : BindingsExtends matched bindings)
    (carries : Carries w 0 rest matched others) :
    (Granted base w toll bindings rest ↔ ∃ more, ConditionsFire base language depth others toll.asks more []) ∧
      ∀ {more : Bindings} {within : List Firing}, ConditionsFire base language depth others toll.asks more within →
        within = [] ∧ Same others more := by
  have known : ∀ name, name ∈ rewrite.left.freeFvarNames ∨ name = w.var 0 →
      List.find? (·.1 == name) ((w.var 0, rest) :: bindings) = others.find? (·.1 == name) ∧
        ∃ value, others.find? (·.1 == name) = some (name, value) := by
    rintro name (inside | rfl)
    · obtain ⟨value, looked⟩ := bound_of_matched found inside
      have different : (w.var 0 == name) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        rintro rfl
        exact fit.left _ inside ⟨0, rfl⟩
      have there := carries.alike name (fit.left name inside)
      rw [looked] at there
      simp only [List.find?_cons, different]
      exact ⟨(extends' name value looked).trans there, value, there.symm⟩
    · exact ⟨by simp [carries.held], rest, carries.held⟩
  have good : ∀ condition ∈ toll.asks, asked condition = true ∧
      ∀ name ∈ conditionNames condition, ∃ value, others.find? (·.1 == name) = some (name, value) :=
    fun condition listed => ⟨(fit.asks condition listed).1, fun name mentioned =>
      (known name ((fit.asks condition listed).2 name mentioned)).2⟩
  have alike : ∀ condition ∈ toll.asks, Alike (fun name => name ∉ conditionNames condition)
      ((w.var 0, rest) :: bindings) others := fun condition listed name mentioned =>
    (known name ((fit.asks condition listed).2 name (not_not.mp mentioned))).1
  refine ⟨⟨fun granted => ?_, ?_⟩, fun fires =>
    have all := asked_all_iff answers good fires
    ⟨all.1, all.2.1⟩⟩
  · obtain ⟨more, holds, _⟩ := asked_all_hold answers (language := language) (depth := depth)
      (conditions := toll.asks) (bindings := others) fun condition listed => by
        obtain ⟨_, answer, answered⟩ := granted condition listed
        obtain ⟨other, there, _⟩ := answers.alike (there := language) (good condition listed).1
          (fun name mentioned => not_not.mpr mentioned) (alike condition listed) answered
        exact ⟨(good condition listed).1, (good condition listed).2, other, there⟩
    exact ⟨more, holds⟩
  · rintro ⟨more, holds⟩ condition listed
    obtain ⟨answer, answered⟩ := (asked_all_iff answers good holds).2.2 condition listed
    obtain ⟨other, there, _⟩ := answers.alike (there := language) (good condition listed).1
      (fun name mentioned => not_not.mpr mentioned) (alike condition listed).symm answered
    exact ⟨language, other, there⟩

end Sides

/-! ## The steps are the same, and pay -/

section Steps

variable {base : BasePremiseEvaluator} {w : Purse} {toll : RewriteRule → Toll} {language larger : LanguageDef.Source}

/-- What a step hands on, once its result has been matched. -/
theorem carries_next {i : ℕ} {rest next : Pattern} {bindings others result other found : Bindings} {pattern term :
    Pattern}
    (carries : Carries w i rest bindings others) (names : ∀ name ∈ pattern.freeFvarNames, ¬ w.Own name)
    (matched : found ∈ matchPattern pattern term) (alike : Alike w.Own result other)
    (merged : mergeBindings ((w.var (i + 1), next) :: others) found = some other) :
    Carries w (i + 1) next result other := by
  have foreign : ∀ {j : ℕ}, ∀ entry ∈ found, entry.1 ≠ w.var j := fun {j} entry inside same =>
    names _ (matched_names matched entry inside) ⟨j, same⟩
  refine ⟨alike, ?_, fun j later => ?_⟩
  · rw [merge_elsewhere found foreign merged]
    simp
  · rw [merge_elsewhere found foreign merged]
    have different : (w.var (i + 1) == w.var j) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro same
      have := w.var_injective same
      omega
    simp only [List.find?_cons, different]
    exact carries.later j (by omega)

/-- To match a term beside a purse with a pattern beside the name of the next purse. -/
theorem match_next {i : ℕ} {rest next : Pattern} {bindings others : Bindings} {pattern term : Pattern}
    (carries : Carries w i rest bindings others) (names : ∀ name ∈ pattern.freeFvarNames, ¬ w.Own name) (other :
    Bindings) :
    (∃ found ∈ matchPattern (w.beside pattern (.fvar (w.var (i + 1)))) (w.beside term next),
        mergeBindings others found = some other) ↔
      ∃ found ∈ matchPattern pattern term, mergeBindings ((w.var (i + 1), next) :: others) found = some other := by
  have unheld : others.find? (·.1 == w.var (i + 1)) = none := carries.later _ (by omega)
  have key : ∀ {first : Bindings}, first ∈ matchPattern pattern term →
      mergeBindings first [(w.var (i + 1), next)] = some ((w.var (i + 1), next) :: first) := by
    intro first one
    have absent : first.find? (·.1 == w.var (i + 1)) = none := find_none_of_absent fun entry inside same =>
      names _ (matched_names one entry inside) ⟨_, same⟩
    simp [mergeBindings, absent]
  have step : ∀ (first : Bindings), mergeBindings others ((w.var (i + 1), next) :: first) =
      mergeBindings ((w.var (i + 1), next) :: others) first := by
    intro first
    simp [mergeBindings, List.foldlM_cons, unheld]
  constructor
  · rintro ⟨found, matched, merged⟩
    obtain ⟨_, _, first, second, same, one, two, union⟩ := match_beside.mp matched
    obtain ⟨rfl, rfl⟩ := beside_injective same
    obtain rfl : second = [(w.var (i + 1), next)] := by simpa [matchPattern] using two
    rw [key one] at union
    obtain rfl := Option.some.inj union
    exact ⟨first, one, by rw [← step]; exact merged⟩
  · rintro ⟨first, one, merged⟩
    exact ⟨_, match_beside.mpr ⟨_, _, first, _, rfl, one, by simp [matchPattern], key one⟩, by rw [step]; exact merged⟩

theorem source_beside {i : ℕ} {rest : Pattern} {bindings others : Bindings} {source : Pattern}
    (carries : Carries w i rest bindings others) (names : ∀ name ∈ source.freeFvarNames, ¬ w.Own name) :
    applyBindings others (w.beside source (.fvar (w.var i))) = w.beside (applyBindings bindings source) rest := by
  have value : applyBindings others (.fvar (w.var i)) = rest := by simp [applyBindings, carries.held]
  simp only [Purse.beside, applyBindings, List.map_cons, List.map_nil, carries.alike.apply names] at value ⊢
  rw [value]

/-- The steps at a depth that pay are steps with a purse. -/
def Forward (base : BasePremiseEvaluator) (w : Purse) (toll : RewriteRule → Toll) (language larger : LanguageDef.Source)
    (depth : ℕ) : Prop :=
  ∀ {term next before after : Pattern} {firing : Firing}, StepFires base language depth term next firing →
    Pays base w toll firing before after → ∃ other, WithPurse w toll firing other ∧
      StepFires base larger depth (w.beside term before) (w.beside next after) other

/-- The steps at a depth with a purse are steps that pay. -/
def Backward (base : BasePremiseEvaluator) (w : Purse) (toll : RewriteRule → Toll) (language larger : LanguageDef.Source)
    (depth : ℕ) : Prop :=
  ∀ {source target : Pattern} {other : Firing}, StepFires base larger depth source target other →
    ∃ term next before after firing, source = w.beside term before ∧ target = w.beside next after ∧
      WithPurse w toll firing other ∧ StepFires base language depth term next firing ∧
        Pays base w toll firing before after

/-- A step with no binders of its own is a step. -/
theorem scoped_iff {depth : ℕ} {step : ScopedStepPremise} {bindings result : Bindings} {within : List Firing} :
    ConditionFires base language depth bindings (.scopedStep step) result within ↔
      step.binders = [] ∧ ConditionFires base language depth bindings (.congruence step.source step.target)
      result within := by
  constructor
  · intro fires
    cases fires with
    | scopedRoot empty step matched merged => exact ⟨empty, .congruence step matched merged⟩
  · rintro ⟨empty, fires⟩
    cases fires with
    | congruence step matched merged => exact .scopedRoot empty step matched merged

/-- A condition that is a step, with the purse handed through it. -/
theorem step_forward {depth : ℕ} (steps : Forward base w toll language larger depth) {i : ℕ} {rest after : Pattern}
    {bindings others result : Bindings} {within : List Firing} {source target : Pattern}
    (sources : ∀ name ∈ source.freeFvarNames, ¬ w.Own name) (targets : ∀ name ∈ target.freeFvarNames, ¬ w.Own name)
    (carries : Carries w i rest bindings others)
    (fires : ConditionFires base language depth bindings (.congruence source target) result within)
    (pays : PayInTurn base w toll within rest after) :
    ∃ other inside, ConditionFires base larger depth others
        (.congruence (w.beside source (.fvar (w.var i))) (w.beside target (.fvar (w.var (i + 1))))) other inside ∧
      Carries w (i + 1) after result other ∧ AllWithPurse w toll within inside := by
  cases fires with
  | congruence step matched merged =>
    simp only [PayInTurn] at pays
    obtain ⟨handed, payment, rfl⟩ := pays
    obtain ⟨inner, shadow, step'⟩ := steps step payment
    obtain ⟨other, merges, alike⟩ := merge_alike _ (carries.alike.put ⟨i + 1, rfl⟩ handed)
      (fun entry inside => targets _ (matched_names matched entry inside)) merged
    obtain ⟨found, founds, merges'⟩ := (match_next carries targets other).mpr ⟨_, matched, merges⟩
    refine ⟨other, [inner], .congruence ?_ founds merges', carries_next carries targets matched alike merges,
      .cons shadow .nil⟩
    rw [source_beside carries sources]
    exact step'

theorem step_backward {depth : ℕ} (steps : Backward base w toll language larger depth) {i : ℕ} {rest : Pattern}
    {bindings others other : Bindings} {inside : List Firing} {source target : Pattern}
    (sources : ∀ name ∈ source.freeFvarNames, ¬ w.Own name) (targets : ∀ name ∈ target.freeFvarNames, ¬ w.Own name)
    (carries : Carries w i rest bindings others)
    (fires : ConditionFires base larger depth others
      (.congruence (w.beside source (.fvar (w.var i))) (w.beside target (.fvar (w.var (i + 1))))) other inside) :
    ∃ result within after, ConditionFires base language depth bindings (.congruence source target) result within ∧
      Carries w (i + 1) after result other ∧ AllWithPurse w toll within inside ∧
        PayInTurn base w toll within rest after := by
  cases fires with
  | congruence step matched merged =>
    rw [source_beside carries sources] at step
    obtain ⟨term, next, before, after, firing, same, rfl, shadow, step', payment⟩ := steps step
    obtain ⟨rfl, rfl⟩ := beside_injective same
    obtain ⟨found, founds, merges⟩ := (match_next carries targets other).mp ⟨_, matched, merged⟩
    obtain ⟨result, merged', alike⟩ := merge_alike found (carries.alike.put ⟨i + 1, rfl⟩ after).symm
      (fun entry inside => targets _ (matched_names founds entry inside)) merges
    exact ⟨result, [firing], after, .congruence step' founds merged',
      carries_next carries targets founds alike.symm merges, .cons shadow .nil, after, payment, rfl⟩

/-- A condition without steps leaves the purse as it is. -/
theorem carries_still (answers : Local base) {there : LanguageDef.Source} {depth : ℕ} {condition : Premise}
    (quiet : still condition = true) (names : ∀ name ∈ conditionNames condition, ¬ w.Own name) {i : ℕ} {rest : Pattern}
    {bindings others result other : Bindings} {within : List Firing} (carries : Carries w i rest bindings others)
    (holds : ConditionFires base there depth others condition other within) (alike : Alike w.Own result other) :
    Carries w i rest result other := by
  have keep : ∀ {name : String}, w.Own name → other.find? (·.1 == name) = others.find? (·.1 == name) :=
    fun own => still_elsewhere answers quiet (fun inside => names _ inside own) holds
  exact ⟨alike, (keep ⟨i, rfl⟩).trans carries.held, fun j later => (keep ⟨j, rfl⟩).trans (carries.later j later)⟩

theorem threaded_still {condition : Premise} (quiet : still condition = true) (i : ℕ) (conditions : List Premise) :
    threaded w i (condition :: conditions) = condition :: threaded w i conditions ∧
      stepCount (condition :: conditions) = stepCount conditions := by
  cases condition with
  | congruence _ _ | scopedStep _ => cases quiet
  | freshness _ | relationQuery _ _ | forAll _ _ _ => exact ⟨rfl, rfl⟩

/-- A condition has no steps, or it is a step. -/
theorem still_or_step {condition : Premise} (outside : stepsOutside condition = true) :
    still condition = true ∨ (∃ source target, condition = .congruence source target) ∨
      ∃ step, condition = .scopedStep step := by
  cases condition with
  | freshness _ | relationQuery _ _ => exact .inl rfl
  | forAll _ _ _ => exact .inl outside
  | congruence source target => exact .inr (.inl ⟨source, target, rfl⟩)
  | scopedStep step => exact .inr (.inr ⟨step, rfl⟩)

/-- The conditions of a rewrite, one after the other: what holds with firings that pay holds with a purse. -/
theorem conditions_forward (answers : Local base) {depth : ℕ} (steps : Forward base w toll language larger depth) :
    ∀ {conditions : List Premise} {i : ℕ} {rest after : Pattern} {bindings others result : Bindings} {within :
    List Firing},
      (∀ condition ∈ conditions, (∀ name ∈ conditionNames condition, ¬ w.Own name) ∧ stepsOutside condition = true) →
      Carries w i rest bindings others → ConditionsFire base language depth bindings conditions result within →
      PayInTurn base w toll within rest after →
      ∃ other inside, ConditionsFire base larger depth others (threaded w i conditions) other inside ∧
        Carries w (i + stepCount conditions) after result other ∧ AllWithPurse w toll within inside := by
  intro conditions
  induction conditions with
  | nil =>
    intro i rest after bindings others result within _ carries fires pays
    cases fires with
    | nil =>
      simp only [PayInTurn] at pays
      subst pays
      exact ⟨others, [], .nil _, carries, .nil⟩
  | cons condition conditions more =>
    intro i rest after bindings others result within good carries fires pays
    obtain ⟨names, outside⟩ := good condition List.mem_cons_self
    have later := fun condition inside => good condition (List.mem_cons_of_mem _ inside)
    cases fires with
    | cons first rests =>
      obtain ⟨between, paysFirst, paysRest⟩ := payInTurn_append.mp pays
      have count : ∀ n, i + (n + 1) = i + 1 + n := fun n => by omega
      rcases still_or_step outside with quiet | ⟨source, target, rfl⟩ | ⟨step, rfl⟩
      · obtain ⟨rfl, middle, holds, alike⟩ := still_alike (there := larger) (deep := depth) answers quiet
          names carries.alike first
        simp only [PayInTurn] at paysFirst
        subst paysFirst
        obtain ⟨other, inside, rest', carried, shadows⟩ :=
          more later (carries_still answers quiet names carries holds alike) rests paysRest
        rw [(threaded_still (w := w) quiet i conditions).1, (threaded_still (w := w) quiet i conditions).2]
        exact ⟨other, [] ++ inside, .cons holds rest', carried, by simpa using shadows⟩
      · simp only [conditionNames, List.mem_append] at names
        obtain ⟨middle, inner, holds, carries', shadow⟩ :=
            step_forward steps (fun name inside => names name (.inl inside))
          (fun name inside => names name (.inr inside)) carries first paysFirst
        obtain ⟨other, inside, rest', carried, shadows⟩ := more later carries' rests paysRest
        exact ⟨other, inner ++ inside, .cons holds rest',
            by rw [stepCount, count]; exact carried, shadow.append shadows⟩
      · simp only [conditionNames, List.mem_append] at names
        obtain ⟨empty, first⟩ := scoped_iff.mp first
        obtain ⟨middle, inner, holds, carries', shadow⟩ :=
            step_forward steps (fun name inside => names name (.inl inside))
          (fun name inside => names name (.inr inside)) carries first paysFirst
        obtain ⟨other, inside, rest', carried, shadows⟩ := more later carries' rests paysRest
        exact ⟨other, inner ++ inside, .cons (scoped_iff.mpr ⟨empty, holds⟩) rest',
            by rw [stepCount, count]; exact carried,
          shadow.append shadows⟩

/-- What holds with a purse holds with firings that pay. -/
theorem conditions_backward (answers : Local base) {depth : ℕ} (steps : Backward base w toll language larger depth) :
    ∀ {conditions : List Premise} {i : ℕ} {rest : Pattern} {bindings others other : Bindings} {inside : List Firing},
      (∀ condition ∈ conditions, (∀ name ∈ conditionNames condition, ¬ w.Own name) ∧ stepsOutside condition = true) →
      Carries w i rest bindings others →
      ConditionsFire base larger depth others (threaded w i conditions) other inside →
      ∃ result within after, ConditionsFire base language depth bindings conditions result within ∧
        Carries w (i + stepCount conditions) after result other ∧ AllWithPurse w toll within inside ∧
          PayInTurn base w toll within rest after := by
  intro conditions
  induction conditions with
  | nil =>
    intro i rest bindings others other inside _ carries fires
    cases fires with
    | nil => exact ⟨bindings, [], rest, .nil _, carries, .nil, rfl⟩
  | cons condition conditions more =>
    intro i rest bindings others other inside good carries fires
    obtain ⟨names, outside⟩ := good condition List.mem_cons_self
    have later := fun condition inside => good condition (List.mem_cons_of_mem _ inside)
    have count : ∀ n, i + (n + 1) = i + 1 + n := fun n => by omega
    rcases still_or_step outside with quiet | ⟨source, target, rfl⟩ | ⟨step, rfl⟩
    · rw [(threaded_still quiet i conditions).1] at fires
      cases fires with
      | cons first rests =>
        obtain ⟨rfl, middle, holds, alike⟩ := still_alike (there := language) (deep := depth) answers quiet names
          carries.alike.symm first
        obtain ⟨result, within, after, rest', carried, shadows, pays⟩ :=
          more later (carries_still answers quiet names carries first alike.symm) rests
        rw [(threaded_still (w := w) quiet i conditions).2]
        exact ⟨result, [] ++ within, after, .cons holds rest', carried, by simpa using shadows, by simpa using pays⟩
    · simp only [conditionNames, List.mem_append] at names
      cases fires with
      | cons first rests =>
        obtain ⟨middle, inner, between, holds, carries', shadow, paysFirst⟩ := step_backward steps
          (fun name inside => names name (.inl inside)) (fun name inside => names name (.inr inside)) carries first
        obtain ⟨result, within, after, rest', carried, shadows, pays⟩ := more later carries' rests
        exact ⟨result, inner ++ within, after, .cons holds rest', by rw [stepCount, count]; exact carried,
          shadow.append shadows, payInTurn_append.mpr ⟨between, paysFirst, pays⟩⟩
    · simp only [conditionNames, List.mem_append] at names
      cases fires with
      | cons first rests =>
        obtain ⟨empty, first⟩ := scoped_iff.mp first
        obtain ⟨middle, inner, between, holds, carries', shadow, paysFirst⟩ := step_backward steps
          (fun name inside => names name (.inl inside)) (fun name inside => names name (.inr inside)) carries first
        obtain ⟨result, within, after, rest', carried, shadows, pays⟩ := more later carries' rests
        exact ⟨result, inner ++ within, after, .cons (scoped_iff.mpr ⟨empty, holds⟩) rest',
          by rw [stepCount, count]; exact carried, shadow.append shadows,
              payInTurn_append.mpr ⟨between, paysFirst, pays⟩⟩

theorem forward (answers : Local base) (fit : FitsAll w toll language)
    (written : larger.rewrites = language.rewrites.map fun rewrite => withPurse w (toll rewrite) rewrite) (depth : ℕ) :
    Forward base w toll language larger depth := by
  induction depth with
  | zero => intro _ _ _ _ _ step; cases step
  | succ depth earlier =>
      intro term next before after firing step pays
      cases step with
      | rewrite listed matched conditions result =>
        rename_i rewrite matched' bindings within
        obtain ⟨first, last, rfl, granted, inner, rfl⟩ := pays
        have good := fit rewrite listed
        rw [matchPatternForRule_eq_syntactic] at matched
        obtain ⟨others, matches', carries⟩ := left_matches good first matched
        have asks := asks_iff answers good (language := larger) (depth := depth) matched
          (conditionsFire_extends answers conditions) carries
        obtain ⟨more, asked'⟩ := asks.1.mp granted
        obtain ⟨other, inside, conditions', carried, shadows⟩ :=
            conditions_forward answers earlier good.conditions (carries.same (asks.2 asked').2) conditions inner
        rw [Nat.zero_add] at carried
        have same : (toll rewrite).takes.instantiate matched' = (toll rewrite).takes.instantiate bindings := by
          refine instantiate_congr good.takes fun name inside => ?_
          obtain ⟨value, found⟩ := bound_of_matched matched (good.known name inside)
          rw [found, conditionsFire_extends answers conditions name value found]
        refine ⟨_, .of carried.alike shadows, .rewrite (written ▸ List.mem_map_of_mem listed) ?_
          (conditionsFire_append.mpr ⟨more, [], inside, asked', conditions', rfl⟩) ?_⟩
        · rw [matchPatternForRule_eq_syntactic, ← same]
          exact matches'
        · rw [right_beside good language _ carried, result]

theorem backward (answers : Local base) (fit : FitsAll w toll language)
    (written : larger.rewrites = language.rewrites.map fun rewrite => withPurse w (toll rewrite) rewrite) (depth : ℕ) :
    Backward base w toll language larger depth := by
  induction depth with
  | zero => intro _ _ _ step; cases step
  | succ depth earlier =>
      intro source target other step
      cases step with
      | rewrite listed matched conditions result =>
        rename_i found matched' others inside
        rw [written] at listed
        obtain ⟨rewrite, there, rfl⟩ := List.mem_map.mp listed
        have good := fit rewrite there
        rw [matchPatternForRule_eq_syntactic] at matched
        obtain ⟨term, purse, first, extra, rfl, one, taken, merged⟩ := match_beside.mp matched
        obtain ⟨rest, rfl, carries⟩ := left_carries good one taken merged
        obtain ⟨more, _, inside, asked', later, rfl⟩ := conditionsFire_append.mp conditions
        obtain ⟨rfl, same'⟩ := (asks_iff answers good one (fun _ _ found => found) carries).2 asked'
        obtain ⟨bindings, within, last, conditions', carried, shadows, pays⟩ := conditions_backward answers
          earlier good.conditions (carries.same same') later
        have granted := (asks_iff answers good one (conditionsFire_extends answers conditions') carries).1.mpr
          ⟨more, asked'⟩
        rw [Nat.zero_add] at carried
        have same : (toll rewrite).takes.instantiate first = (toll rewrite).takes.instantiate bindings := by
          refine instantiate_congr good.takes fun name inside => ?_
          obtain ⟨value, found⟩ := bound_of_matched one (good.known name inside)
          rw [found, conditionsFire_extends answers conditions' name value found]
        rw [right_beside good language _ carried] at result
        refine ⟨term, _, _, _, _, rfl, result.symm, .of carried.alike shadows, .rewrite there ?_ conditions' rfl,
          rest, last, by rw [same], granted, pays, rfl⟩
        rw [matchPatternForRule_eq_syntactic]
        exact one

/-- **The steps of a language with a purse are the steps of the language, and pay.** Whatever the rewrites take from the
purse and put back, a term beside a purse has exactly the steps of the term in which what has fired can take and put
back in turn: the rewrite at the root, and what has fired in its conditions. This holds for every language whose
rewrites are those of the given one with a purse. -/
theorem step_iff (answers : Local base) (fit : FitsAll w toll language)
    (written : larger.rewrites = language.rewrites.map fun rewrite => withPurse w (toll rewrite) rewrite) {depth : ℕ}
    {term before target : Pattern} : StepAt base larger depth (w.beside term before) target ↔
      ∃ next after firing, target = w.beside next after ∧ StepFires base language depth term next firing ∧
        Pays base w toll firing before after := by
  constructor
  · intro step
    obtain ⟨other, fires⟩ := exists_stepFires step
    obtain ⟨_, next, _, after, firing, same, rfl, _, step', pays⟩ := backward answers fit written depth fires
    obtain ⟨rfl, rfl⟩ := beside_injective same
    exact ⟨next, after, firing, rfl, step', pays⟩
  · rintro ⟨next, after, firing, rfl, step, pays⟩
    obtain ⟨other, _, fires⟩ := forward answers fit written depth step pays
    exact fires.holds

/-- Nothing but a term beside a purse has a step with a purse. -/
theorem beside_of_step (answers : Local base) (fit : FitsAll w toll language)
    (written : larger.rewrites = language.rewrites.map fun rewrite => withPurse w (toll rewrite) rewrite) {depth : ℕ}
    {source target : Pattern} (step : StepAt base larger depth source target) : ∃ term purse,
    source = w.beside term purse := by
  obtain ⟨other, fires⟩ := exists_stepFires step
  obtain ⟨term, _, purse, _, _, same, _⟩ := backward answers fit written depth fires
  exact ⟨term, purse, same⟩

/-- **The steps of the definition with a purse.** -/
theorem step_layered_iff (answers : Local base) (fit : FitsAll w toll language) {depth : ℕ} {term before target :
    Pattern} :
    StepAt base (layered w toll language) depth (w.beside term before) target ↔
      ∃ next after firing, target = w.beside next after ∧ StepFires base language depth term next firing ∧
        Pays base w toll firing before after := step_iff answers fit rfl

end Steps

/-! ## Prices -/

/-- Tokens on top of a rest, the first one uppermost. -/
def stack (coin : String) (tokens : List Pattern) (rest : Pattern) : Pattern :=
  tokens.foldr (fun token below => .apply coin [token, below]) rest

theorem stack_append (coin : String) (first second : List Pattern) (rest : Pattern) :
    stack coin (first ++ second) rest = stack coin first (stack coin second rest) := by simp [stack, List.foldr_append]

/-- **A price**: the tokens are taken off, and nothing is put back. -/
def Toll.price (coin : String) (tokens : List Pattern) : Toll where
  takes := tokens.foldr (fun token below => .apply coin [token] below []) .hole

theorem Toll.price_takes (coin : String) (bindings : Bindings) (rest : Pattern) : ∀ tokens : List Pattern,
    ((Toll.price coin tokens).takes.instantiate bindings).fill rest =
      stack coin (tokens.map (applyBindings bindings)) rest
  | [] => rfl
  | token :: tokens => by
      have later := Toll.price_takes coin bindings rest tokens
      simp only [Toll.price, List.foldr_cons, OneHoleContext.instantiate, OneHoleContext.fill, stack, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, Pattern.apply.injEq, List.cons.injEq, true_and, and_true]
      simpa only [Toll.price, stack] using later

mutual
  /-- **What a firing has to pay**: the price of the rewrite at the root, for what it has matched, and then the prices
  of what has fired in its conditions, one after the other. -/
  def bill (price : RewriteRule → List Pattern) : Firing → List Pattern
    | .of rewrite bindings within => (price rewrite).map (applyBindings bindings) ++ bills price within

  /-- What several firings have to pay. -/
  def bills (price : RewriteRule → List Pattern) : List Firing → List Pattern
    | [] => []
    | firing :: others => bill price firing ++ bills price others
end

section Prices

variable {base : BasePremiseEvaluator} {w : Purse} {coin : String} {price : RewriteRule → List Pattern}

mutual
  /-- **With prices, what a firing does with the purse is to take off its bill.** -/
  theorem pays_price_iff : ∀ {firing : Firing} {before after : Pattern},
      Pays base w (fun rewrite => .price coin (price rewrite)) firing before after ↔
        before = stack coin (bill price firing) after
    | .of rewrite bindings within, before, after => by
        simp only [Pays, Toll.price_takes, bill, stack_append]
        constructor
        · rintro ⟨first, last, rfl, _, inner, rfl⟩
          rw [payInTurn_price_iff.mp inner]
        · rintro rfl
          exact ⟨_, after, rfl, granted_of_nil rfl _ _, payInTurn_price_iff.mpr rfl, rfl⟩

  theorem payInTurn_price_iff : ∀ {firings : List Firing} {before after : Pattern},
      PayInTurn base w (fun rewrite => .price coin (price rewrite)) firings before after ↔
        before = stack coin (bills price firings) after
    | [], before, after => by simp [PayInTurn, bills, stack]
    | firing :: firings, before, after => by
        simp only [PayInTurn, bills, stack_append]
        constructor
        · rintro ⟨between, first, later⟩
          rw [pays_price_iff.mp first, payInTurn_price_iff.mp later]
        · rintro rfl
          exact ⟨_, pays_price_iff.mpr rfl, payInTurn_price_iff.mpr rfl⟩
end

/-- **The steps of a definition with prices.** A term beside a purse has exactly the steps of the term whose bill lies
on top of the purse, and what is below it is left. -/
theorem step_priced_iff {language : LanguageDef.Source} (answers : Local base)
    (fit : FitsAll w (fun rewrite => .price coin (price rewrite)) language) {depth : ℕ} {term before target : Pattern} :
    StepAt base (layered w (fun rewrite => .price coin (price rewrite)) language) depth (w.beside term before) target ↔
      ∃ next after firing, target = w.beside next after ∧ StepFires base language depth term next firing ∧
        before = stack coin (bill price firing) after := by
  simp only [step_layered_iff answers fit, pays_price_iff]

/-! ### Prices that are numbers -/

/-- So many tokens of one kind, on nothing. -/
def fuel (coin nothing : String) (token : Pattern) (count : ℕ) : Pattern :=
  stack coin (List.replicate count token) (.apply nothing [])

mutual
  theorem bill_counted {cost : RewriteRule → ℕ} {token : Pattern} (closed : ∀ bindings,
      applyBindings bindings token = token) :
      ∀ firing : Firing, bill (fun rewrite => List.replicate (cost rewrite) token) firing =
        List.replicate (firing.total fun rewrite _ => cost rewrite) token
    | .of rewrite bindings within => by
        simp only [bill, Firing.total, List.map_replicate, closed, bills_counted closed within, List.replicate_add]

  theorem bills_counted {cost : RewriteRule → ℕ} {token : Pattern} (closed : ∀ bindings,
      applyBindings bindings token = token) :
      ∀ firings : List Firing, bills (fun rewrite => List.replicate (cost rewrite) token) firings =
        List.replicate (Firing.totals (fun rewrite _ => cost rewrite) firings) token
    | [] => rfl
    | firing :: firings => by
        simp only [bills, Firing.totals, bill_counted closed firing, bills_counted closed firings, List.replicate_add]
end

theorem fuel_split {nothing : String} {token rest : Pattern} : ∀ {taken count : ℕ},
    fuel coin nothing token count = stack coin (List.replicate taken token) rest →
      ∃ left, rest = fuel coin nothing token left ∧ count = taken + left
  | 0, count, same => ⟨count, same.symm, by omega⟩
  | taken + 1, 0, same => by simp [fuel, stack, List.replicate_succ] at same
  | taken + 1, count + 1, same => by
      simp only [fuel, stack, List.replicate_succ, List.foldr_cons, Pattern.apply.injEq, List.cons.injEq, true_and,
        and_true] at same
      obtain ⟨left, rest, counts⟩ := fuel_split (taken := taken) (count := count) same
      exact ⟨left, rest, by omega⟩

/-- **Where each price is a number of equal tokens**, the steps with a purse are the steps that the number of tokens
allows, and what has fired is taken from the number: also what has fired inside. -/
theorem step_counted_iff {language : LanguageDef.Source} {cost : RewriteRule → ℕ}
    {nothing : String} {token : Pattern} (answers : Local base) (closed : ∀ bindings,
    applyBindings bindings token = token)
    (fit : FitsAll w (fun rewrite => .price coin (List.replicate (cost rewrite) token)) language) {depth count : ℕ}
    {term target : Pattern} :
    StepAt base (layered w (fun rewrite => .price coin (List.replicate (cost rewrite) token)) language) depth
        (w.beside term (fuel coin nothing token count)) target ↔
      ∃ next left firing, target = w.beside next (fuel coin nothing token left) ∧
        StepFires base language depth term next firing ∧
        count = firing.total (fun rewrite _ => cost rewrite) + left := by
  rw [step_priced_iff (price := fun rewrite => List.replicate (cost rewrite) token) answers fit]
  simp only [bill_counted closed]
  constructor
  · rintro ⟨next, after, firing, rfl, fires, same⟩
    obtain ⟨left, rfl, counts⟩ := fuel_split same
    exact ⟨next, left, firing, rfl, fires, counts⟩
  · rintro ⟨next, left, firing, rfl, fires, rfl⟩
    exact ⟨next, _, firing, rfl, fires, by simp only [fuel, stack, List.replicate_add, List.foldr_append]⟩

end Prices

/-! ## Two purses -/

/-- What a rewrite does with one purse does not mention the names of another. -/
structure Apart (w : Purse) (toll : Toll) : Prop where
  takes : simpleAround toll.takes = true
  leaves : simpleAround toll.leaves = true
  taken : ∀ name ∈ around toll.takes, ¬ w.Own name
  left : ∀ name ∈ around toll.leaves, ¬ w.Own name
  asks : ∀ condition ∈ toll.asks, asked condition = true ∧ ∀ name ∈ conditionNames condition, ¬ w.Own name

section Two

variable {base : BasePremiseEvaluator} {w other : Purse} {toll second : RewriteRule → Toll}

mutual
  /-- What a firing does with the second purse is the same with and without the first. -/
  theorem pays_withPurse (answers : Local base)
      (same : ∀ rewrite, second (withPurse w (toll rewrite) rewrite) = second rewrite)
      (apart : ∀ rewrite, Apart w (second rewrite)) : ∀ {firing shadow : Firing} {before after : Pattern},
      WithPurse w toll firing shadow →
        (Pays base other second shadow before after ↔ Pays base other second firing before after)
    | _, _, before, after, .of (rewrite := rewrite) (bindings := bindings) (others := others) alike inner => by
        have takes : (second rewrite).takes.instantiate others = (second rewrite).takes.instantiate bindings :=
          (instantiate_congr (apart rewrite).takes fun name inside =>
          alike name ((apart rewrite).taken name inside)).symm
        have leaves : (second rewrite).leaves.instantiate others = (second rewrite).leaves.instantiate bindings :=
          (instantiate_congr (apart rewrite).leaves fun name inside =>
          alike name ((apart rewrite).left name inside)).symm
        have granted : ∀ rest, Granted base other (second rewrite) others rest ↔
            Granted base other (second rewrite) bindings rest := fun rest =>
          ⟨granted_congr answers (apart rewrite).asks alike.symm, granted_congr answers (apart rewrite).asks alike⟩
        simp only [Pays, same, takes, leaves, granted, payInTurn_withPurse answers same apart inner]

  theorem payInTurn_withPurse (answers : Local base)
      (same : ∀ rewrite, second (withPurse w (toll rewrite) rewrite) = second rewrite)
      (apart : ∀ rewrite, Apart w (second rewrite)) : ∀ {firings shadows : List Firing} {before after : Pattern},
      AllWithPurse w toll firings shadows →
      (PayInTurn base other second shadows before after ↔ PayInTurn base other second firings before after)
    | _, _, _, _, .nil => Iff.rfl
    | _, _, _, _, .cons one more => by
        simp only [PayInTurn, pays_withPurse answers same apart one, payInTurn_withPurse answers same apart more]
end

/-- **A purse around a purse is two purses.** When what the rewrites do with the second purse depends neither on the
first nor on its being there, the steps of the definition that has got one purse after the other are the steps of the
language that pay from both. -/
theorem step_twice_iff {language : LanguageDef.Source} (answers : Local base)
    (fit : FitsAll w toll language) (fits : FitsAll other second (layered w toll language))
    (same : ∀ rewrite, second (withPurse w (toll rewrite) rewrite) = second rewrite)
    (apart : ∀ rewrite, Apart w (second rewrite)) {depth : ℕ} {term before before' target : Pattern} :
    StepAt base (layered other second (layered w toll language)) depth (other.beside (w.beside term before) before')
    target ↔
      ∃ next after after' firing, target = other.beside (w.beside next after) after' ∧
        StepFires base language depth term next firing ∧ Pays base w toll firing before after ∧
        Pays base other second firing before' after' := by
  rw [step_layered_iff answers fits]
  constructor
  · rintro ⟨_, after', shadow, rfl, fires, pays⟩
    obtain ⟨_, next, _, after, firing, equal, rfl, shadows, step, paid⟩ := backward answers fit rfl depth fires
    obtain ⟨rfl, rfl⟩ := beside_injective equal
    exact ⟨next, after, after', firing, rfl, step, paid, (pays_withPurse answers same apart shadows).mp pays⟩
  · rintro ⟨next, after, after', firing, rfl, step, paid, pays⟩
    obtain ⟨shadow, shadows, fires⟩ := forward answers fit (larger := layered w toll language) rfl depth step paid
    exact ⟨_, after', shadow, rfl, fires, (pays_withPurse answers same apart shadows).mpr pays⟩

end Two

/-! ## What a condition for each element of a collection cannot do -/

/-- **A condition for each element hands nothing on**: whatever its body is, it leaves the bindings as they are. So what
a step of one element leaves of a purse reaches neither the next element nor the right side. -/
theorem forAll_hands_on_nothing {base : BasePremiseEvaluator} {language : LanguageDef.Source} {depth : ℕ} {body : Premise}
    {collection parameter : String} {bindings result : Bindings} {within : List Firing}
    (fires : ConditionFires base language depth bindings (.forAll collection parameter body) result within) :
    result = bindings := by
  cases fires
  rfl

/-! ## Examples -/

namespace Controls

open Mettapedia.GSLT.LanguageDef.RewriteFirings.Controls (go inside)

abbrev base : BasePremiseEvaluator := engineBasePremises RelationEnv.empty

/-- Fuel, coin by coin. -/
def gas : Purse where
  pair := "paid"
  held := "R"
  purseSort := .base "Gas"
  pairSort := .base "Paid"
  types := ["Token", "Gas", "Paid"]
  terms := [
    { label := "one", category := "Token", params := [], syntaxPattern := [.terminal "one"] },
    { label := "none", category := "Gas", params := [], syntaxPattern := [.terminal "none"] },
    { label := "coin", category := "Gas", params := [.simple "t" (.base "Token"), .simple "r" (.base "Gas")],
      syntaxPattern := [.nonTerminal "t", .terminal ".", .nonTerminal "r"] },
    { label := "paid", category := "Paid", params := [.simple "p" (.base "T"), .simple "r" (.base "Gas")],
      syntaxPattern := [.terminal "<", .nonTerminal "p", .terminal "|", .nonTerminal "r", .terminal ">"] }]

/-- `a` becomes `b`, also inside `wrap`. -/
def wrapping : LanguageDef.Source where
  name := "wrapping"
  types := ["T"]
  terms := [
    { label := "a", category := "T", params := [], syntaxPattern := [.terminal "a"] },
    { label := "b", category := "T", params := [], syntaxPattern := [.terminal "b"] },
    { label := "wrap", category := "T", params := [.simple "p" (.base "T")],
      syntaxPattern := [.terminal "wrap", .nonTerminal "p"] }]
  equations := []
  rewrites := [go, inside]

/-- The rewrite `go` costs one coin, and nothing else costs anything. -/
def price (rewrite : RewriteRule) : List Pattern := if rewrite.name = "go" then [.apply "one" []] else []

def priced (language : LanguageDef.Source) : LanguageDef.Source := layered gas (fun rewrite => .price "coin" (price rewrite)) language

def a : Pattern := .apply "a" []
def b : Pattern := .apply "b" []
def wrap (term : Pattern) : Pattern := .apply "wrap" [term]
def coins (count : ℕ) : Pattern := fuel "coin" "none" (.apply "one" []) count
def paid (term purse : Pattern) : Pattern := .apply "paid" [term, purse]

/-- **The text**: `<a | one.R> ~> <b | R>`, and `<wrap p | R> ~> <wrap q | R'>` if `<p | R> ~> <q | R'>`. -/
theorem priced_rewrites : (priced wrapping).rewrites = [
    { name := "go", typeContext := [("R", .base "Gas")], premises := [],
      left := paid a (.apply "coin" [.apply "one" [], .fvar "R"]), right := paid b (.fvar "R") },
    { name := "inside", typeContext := [("p", .base "T"), ("q", .base "T"), ("R", .base "Gas"), ("R'", .base "Gas")],
      premises := [.congruence (paid (.fvar "p") (.fvar "R")) (paid (.fvar "q") (.fvar "R'"))],
      left := paid (wrap (.fvar "p")) (.fvar "R"), right := paid (wrap (.fvar "q")) (.fvar "R'") }] := by
  decide +kernel

/-- It is a valid definition. -/
theorem priced_valid : (priced wrapping).validate = [] := by decide +kernel

theorem priced_fits : FitsAll gas (fun rewrite => .price "coin" (price rewrite)) wrapping :=
  fitsAll_of_check (by decide +kernel)

/-- **What fires inside pays from the purse on top**, and without a coin it does not fire. -/
theorem inside_pays : rewriteAt base (priced wrapping) 2 (paid (wrap a) (coins 1)) = [paid (wrap b) (coins 0)] ∧
    rewriteAt base (priced wrapping) 2 (paid (wrap a) (coins 0)) = [] := by decide +kernel

/-- The same text, but for one letter: what is left inside is forgotten, and the purse on top stays as it was. -/
def careless : LanguageDef.Source := { priced wrapping with
  rewrites := (priced wrapping).rewrites.map fun rewrite =>
    if rewrite.name = "inside" then { rewrite with right := paid (wrap (.fvar "q")) (.fvar "R") } else rewrite }

/-- **A price in the text need not be the layer.** In this text the price of `go` is written as before, and yet inside
`wrap` it fires for nothing; no occurrence of the step has such a bill. -/
theorem careless_is_no_layer : careless.validate = [] ∧
    paid (wrap b) (coins 1) ∈ rewriteAt base careless 2 (paid (wrap a) (coins 1)) ∧
      ¬ ∃ firing, StepFires base wrapping 2 (wrap a) (wrap b) firing ∧
        coins 1 = stack "coin" (bill price firing) (coins 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨firing, fires, same⟩
  have step := (step_priced_iff (local_engine _) priced_fits).mpr ⟨_, _, firing, rfl, fires, same⟩
  exact absurd (mem_rewriteAt_iff_stepAt.mpr step) (by decide +kernel)

/-! ### For each element of a collection -/

/-- `all` is done when each element can go on. -/
def each : RewriteRule where
  name := "each"
  typeContext := [("xs", .collection .vec (.base "T")), ("y", .base "T")]
  premises := [.forAll "xs" "x" (.congruence (.fvar "x") (.fvar "y"))]
  left := .apply "all" [.fvar "xs"]
  right := .apply "done" []

/-- The best that can be written in this form: each element gets the purse. What it leaves is bound inside only, so the
right side has nothing but the purse from before. -/
def eachWithPurse : RewriteRule where
  name := "each"
  typeContext := each.typeContext ++ [("R", .base "Gas"), ("R'", .base "Gas")]
  premises := [.forAll "xs" "x" (.congruence (paid (.fvar "x") (.fvar "R")) (paid (.fvar "y") (.fvar "R'")))]
  left := paid (.apply "all" [.fvar "xs"]) (.fvar "R")
  right := paid (.apply "done" []) (.fvar "R")

def both : Pattern := .apply "all" [.collection .vec [a, a] none]

/-- **Two elements go on for one coin, and it is still there**, although two coins are due. So the construction leaves
such a rewrite out (`fits`). -/
theorem each_is_not_paid :
    paid (.apply "done" []) (coins 1) ∈ rewriteAt base
        { priced wrapping with rewrites := eachWithPurse :: (priced wrapping).rewrites } 2 (paid both (coins 1)) ∧
      (∃ firing, StepFires base { wrapping with rewrites := [go, inside, each] } 2 both (.apply "done" []) firing ∧
        bill price firing = [.apply "one" [], .apply "one" []]) ∧
      fits gas (.price "coin" []) each = false := by
  refine ⟨by decide +kernel, ⟨.of each [("xs", .collection .vec [a, a] none)] [.of go [] [], .of go [] []], ?_, ?_⟩,
    by decide +kernel⟩
  · have one : ConditionFires base { wrapping with rewrites := [go, inside, each] } 1
        (bindParameter [("xs", .collection .vec [a, a] none)] "x" a) (.congruence (.fvar "x") (.fvar "y"))
        [("y", b), ("x", a), ("xs", .collection .vec [a, a] none)] [.of go [] []] := by
      refine .congruence (candidate := b) (matched := [("y", b)]) ?_ (by decide +kernel) (by decide +kernel)
      rw [show applyBindings (bindParameter [("xs", .collection .vec [a, a] none)] "x" a) (.fvar "x") = a
          by decide +kernel]
      exact .rewrite (matched := []) (by decide +kernel) (by decide +kernel) (.nil _) (by decide +kernel)
    refine .rewrite (matched := [("xs", .collection .vec [a, a] none)]) (by decide +kernel) (by decide +kernel) ?_
      (by decide +kernel)
    exact .cons (first := [.of go [] [], .of go [] []]) (later := [])
      (.forAll (elements := [a, a]) (kind := .vec) (by decide +kernel) (.cons one (.cons one .nil))) (.nil _)
  · decide +kernel

/-- The same steps with a rewrite that goes through the elements one by one. -/
def oneByOne : LanguageDef.Source := { wrapping with
  rewrites := [go, inside,
    { name := "all-none", typeContext := [], premises := [], left := .apply "all" [.collection .vec [] none],
      right := .apply "done" [] },
    { name := "all-more", typeContext := [("x", .base "T"), ("y", .base "T"), ("xs", .collection .vec (.base "T"))],
      premises := [.congruence (.fvar "x") (.fvar "y"),
        .congruence (.apply "all" [.collection .vec [] (some "xs")]) (.apply "done" [])],
      left := .apply "all" [.collection .vec [.fvar "x"] (some "xs")], right := .apply "done" [] }] }

/-- **Written so, each element pays**: two coins are needed, and they are gone. -/
theorem one_by_one_is_paid : FitsAll gas (fun rewrite => .price "coin" (price rewrite)) oneByOne ∧
    rewriteAt base (priced oneByOne) 4 (paid both (coins 2)) = [paid (.apply "done" []) (coins 0)] ∧
      rewriteAt base (priced oneByOne) 4 (paid both (coins 1)) = [] :=
  ⟨fitsAll_of_check (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-! ### A price and a right -/

/-- Rights, in a purse of their own. -/
def rights : Purse where
  pair := "allowed"
  held := "L"
  purseSort := .base "Rights"
  pairSort := .base "Allowed"

/-- The rewrite `go` asks for the right `mayGo` and leaves it where it is. -/
def asks (rewrite : RewriteRule) : Toll :=
  if rewrite.name = "go" then
    { takes := .apply "holds" [.apply "mayGo" []] .hole [], leaves := .apply "holds" [.apply "mayGo" []] .hole [] }
  else { takes := .hole }

/-- **Both at once**: inside `wrap`, `go` pays its coin and shows its right; without the right it does not fire. -/
theorem price_and_right :
    rewriteAt base (layered rights asks (priced wrapping)) 2
        (.apply "allowed" [paid (wrap a) (coins 1), .apply "holds" [.apply "mayGo" [], .apply "none" []]]) =
      [.apply "allowed" [paid (wrap b) (coins 0), .apply "holds" [.apply "mayGo" [], .apply "none" []]]] ∧
    rewriteAt base (layered rights asks (priced wrapping)) 2
        (.apply "allowed" [paid (wrap a) (coins 1), .apply "none" []]) = [] := by decide +kernel

/-! ### A purse that is a number -/

/-- A purse that is a number: `zero`, `succ n`, and `pred n`. -/
def counter : Purse where
  pair := "paid"
  held := "n"
  purseSort := .base "Num"
  pairSort := .base "Paid"
  types := ["Num", "Paid"]
  terms := [
    { label := "zero", category := "Num", params := [], syntaxPattern := [.terminal "zero"] },
    { label := "succ", category := "Num", params := [.simple "n" (.base "Num")],
      syntaxPattern := [.terminal "succ", .nonTerminal "n"] },
    { label := "pred", category := "Num", params := [.simple "n" (.base "Num")],
      syntaxPattern := [.terminal "pred", .nonTerminal "n"] },
    { label := "paid", category := "Paid", params := [.simple "p" (.base "T"), .simple "n" (.base "Num")],
      syntaxPattern := [.terminal "<", .nonTerminal "p", .terminal "|", .nonTerminal "n", .terminal ">"] }]

/-- `go` asks that `zero` is less than the number, and leaves the number before it. -/
def counts (rewrite : RewriteRule) : Toll :=
  if rewrite.name = "go" then
    { takes := .hole
      leaves := .apply "pred" [] .hole []
      asks := [.relationQuery "less" [.apply "zero" [], .fvar "n"]] }
  else { takes := .hole }

def zero : Pattern := .apply "zero" []
def succ (number : Pattern) : Pattern := .apply "succ" [number]

/-- `zero` is less than each successor. -/
def less : RelationEnv where
  tuples
    | "less", [.apply "zero" [], .apply "succ" [number]] => [[zero, succ number]]
    | _, _ => []

/-- **The text of `go`**: `<a | n> ~> <b | pred n>` if `less(zero, n)`. -/
theorem counted_go : ((layered counter counts wrapping).rewrites.map fun rewrite =>
      (rewrite.name, rewrite.premises, rewrite.left, rewrite.right)).head? =
    some ("go", [.relationQuery "less" [zero, .fvar "n"]], paid a (.fvar "n"),
      paid b (.apply "pred" [.fvar "n"])) := by decide +kernel

/-- **Inside `wrap` it fires while the number is large enough**, and the number that is left comes out; with `zero` it
does not fire. -/
theorem number_is_asked : FitsAll counter counts wrapping ∧
    rewriteAt (engineBasePremises less) (layered counter counts wrapping) 2 (paid (wrap a) (succ zero)) =
      [paid (wrap b) (.apply "pred" [succ zero])] ∧
    rewriteAt (engineBasePremises less) (layered counter counts wrapping) 2 (paid (wrap a) zero) = [] :=
  ⟨fitsAll_of_check (by decide +kernel), by decide +kernel, by decide +kernel⟩

end Controls

end Mettapedia.GSLT.LanguageDef.LayeredDefinition
