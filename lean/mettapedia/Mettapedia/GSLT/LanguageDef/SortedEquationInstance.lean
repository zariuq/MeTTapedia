module

public import Mettapedia.GSLT.LanguageDef.EquationSemantics
public import Mettapedia.GSLT.LanguageDef.ScopedSchemaTyping
public import Mettapedia.GSLT.LanguageDef.WellSortedOccurrenceReplacement
public import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
public import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping

/-!
# Equations at the sort of their place

An authored equation carries a type context: it declares, for each of its
schema variables, the sort the variable ranges over.  The instance relation that
generates a presentation's equation theory does not read that context, and its
one-hole closure does not read the sort of the hole.  Many-sorted equational
logic does both: an instance of an equation of sort `T` replaces only at a
position of sort `T`, with a substitution that puts at each variable a term of
the variable's declared sort.

This module supplies that disciplined theory beside the permissive one.

* **The typing of an equation** (`EquationTyping`).  An equation is a
  second-order equation: each variable has a binder scope, the binders its value
  may refer to, and both sides are schemas of one type in which every use of a
  variable sits under binders that extend its scope (`weakeningContext`).  So a
  side may use a variable under a binder the other side does not hold above it,
  as scope extrusion `{ν.P, ...rest} = ν.{P, ...rest}` uses `rest`.
* **Instances at a typed place** (`SortedEquationInstanceAt`).  An instance
  reads one orientation of its equation as a rule (`orientedRule`), and is that
  rule's sorted firing: the matched side captures every variable in its scope,
  the produced side is instantiated by the scope-correct applier the rules use
  (`applyBindingsForRule`), which lifts each value from its capture depth to its
  use depth, and is typed in the context that applier induces (`RuleTyping`).
  The values are object terms of their declared types in their scopes over the
  binders of the place, the rests splice, and the source is an object term of
  the place.  An orientation that would move a value out from under a binder has
  no typing, since the applier does not lower: the term outside is related to
  the one inside only as the instance of the orientation that lifts it, so only
  a value in the image of the lift, one that does not use the bound index, is
  moved out (`π`'s side condition `x ∉ fn(Q)`).  A typing of an orientation is
  a typing of its equation (`RuleTyping.equationTyping`).
* **Declared instances at a typed place** (`SortedEquationInstanceAt.declared`). An equation with binders that
  declares its binding dependencies is read under its declaration, as the reference reads a rule
  (`ReferenceStep.ruleReduct?`): each occurrence of a metavariable receives the arguments it declares, so exchanging
  two binders exchanges a body's references to them. The orientation is typed against its declaration
  (`DeclaredSchemaTyping.DeclaredTyping`): every occurrence supplies bound variables of the sorts of its
  metavariable's dependencies. A declared orientation is read without premises.
* **Derived laws at a typed place** (`SortedDerivedInstance`).  A law of a
  collection kind is a law at every sort of its collection; a law of a declared
  collection algebra is a law of the algebra's category, read through the
  algebra rule's operation at its result sort.
* **The typed-place closure** (`SortedEquationContextStep`).  A generator is
  placed in a one-hole context only through a typing descent of the context to
  its hole (`WellSorted.TypedAt`), at the hole's binder context and type, with
  a replacement that keeps the representation every authored parameter on the
  path requires (`WellSorted.RepresentationCompatible`).
* **The theory of closed terms** (`SortedEquationEquiv`): the least equivalence
  containing every typed step of a term under no binders, at each of its types.

The permissive theory instantiates the produced side with the plain applier,
which does not lift.  On equations the ordinary matcher reads, no orientation of
which moves a value across a binder (`EquationsDepthAligned`), the two appliers
agree, and the disciplined theory is contained in the permissive one
(`equationEquiv_of_sortedEquationEquiv`), so every negative proved about the
disciplined theory there is a statement about the discipline and not about a
different presentation.  A predicate respected by every typed step of a closed
term is respected by the whole disciplined theory
(`sortedEquationEquiv_invariant`), which is what a frame of predicates needs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.EquationSemantics

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule
  applyBindingsForRuleUsing_empty_eq_applyBindings)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ScopedHasType captureContext weakeningContext
  RestsSpliced RuleTyping instanceContext instanceContext_sound captureContext_sound
  weakeningContext_of_captureContext weakeningContext_of_ruleUseContext)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff isObjectPatternList_iff
  hasCanonicalBinderMetadataList_iff derived_isObjectPattern derived_hasCanonicalBinderMetadata)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (DeclaredTyping)

/-- **The discipline.**  At every variable the type context declares, the
substitution puts an *object term* of the declared type: an element of the
open object carrier `OpenPatternWellSorted`, so neither a pending explicit
substitution nor an open collection tail, with canonical binder metadata,
and sorted at the declared type by the presentation's own grammar.  Free
atoms are typed by `free`; bound variables by the variable's own scope and
then the ambient binders `bound` of the instance.  With the empty scope and
no ambient binders every value is closed under binders. -/
def SortedBindings (language : LanguageDef.Source) (free : WellSorted.FreeTypeContext)
    (bound : List TypeExpr) (scope : BinderScope)
    (typeContext : List (String × TypeExpr)) (bindings : Bindings) : Prop :=
  ∀ name type, (name, type) ∈ typeContext →
    WellSorted.OpenPatternWellSorted language free (scope name ++ bound) type
      (applyBindings bindings (.fvar name))

/-! ## Authored instances at a typed place -/

/-- **A typing of an equation** at one type, with one binder scope for its
schema variables: both sides are schemas of the type in which every use of a
variable sits under binders that extend its scope, and both sides carry
canonical binder metadata, as object terms do.  It reads no orientation: the
typing of the orientation an instance reads is its rule's (`RuleTyping`), and
it is one of these (`RuleTyping.equationTyping`). -/
structure EquationTyping (language : LanguageDef.Source) (equation : Equation) (scope : BinderScope)
    (type : TypeExpr) : Prop where
  left : ScopedHasType language (weakeningContext scope equation.typeContext) [] equation.left type
  right : ScopedHasType language (weakeningContext scope equation.typeContext) [] equation.right type
  leftCanonical : equation.left.hasCanonicalBinderMetadata = true
  rightCanonical : equation.right.hasCanonicalBinderMetadata = true

/-- **A typing of an orientation is a typing of its equation**, when its matched
side carries canonical binder metadata: a capture is a use without added
binders, a use the scope-correct applier permits extends the scope, and the
variables of the orientation's instances are declared by the equation. -/
theorem RuleTyping.equationTyping {language : LanguageDef.Source} {equation : Equation}
    {orientation : Orientation} {scope : BinderScope} {type : TypeExpr}
    (typed : RuleTyping language (orientedRule equation orientation) scope type)
    (matchedCanonical : (orientedRule equation orientation).left.hasCanonicalBinderMetadata = true) :
    EquationTyping language equation scope type := by
  have declared : ∀ {name : String} {sort : TypeExpr},
      FreeTypeContext.ofList (instanceContext (orientedRule equation orientation)) name = some sort →
        FreeTypeContext.ofList equation.typeContext name = some sort := fun lookup => by
    simpa only [Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule_typeContext] using
      instanceContext_sound lookup
  have fromCapture : ∀ bound name sort,
      captureContext scope (instanceContext (orientedRule equation orientation)) bound name = some sort →
        weakeningContext scope equation.typeContext bound name = some sort := by
    intro bound name sort lookup
    have weakened := weakeningContext_of_captureContext bound name sort lookup
    simp only [weakeningContext] at weakened ⊢
    split at weakened
    · rw [ite_eq_left ‹_›]
      exact declared weakened
    · cases weakened
  have fromUse : ∀ bound name sort,
      Mettapedia.GSLT.LanguageDef.SortedRewriting.ruleUseContext
          (orientedRule equation orientation).left scope
          (instanceContext (orientedRule equation orientation)) bound name = some sort →
        weakeningContext scope equation.typeContext bound name = some sort := by
    intro bound name sort lookup
    have weakened := weakeningContext_of_ruleUseContext bound name sort lookup
    simp only [weakeningContext] at weakened ⊢
    split at weakened
    · rw [ite_eq_left ‹_›]
      exact declared weakened
    · cases weakened
  cases orientation with
  | forward =>
      exact ⟨typed.left.mono fromCapture, typed.right.mono fromUse, matchedCanonical, typed.canonical⟩
  | reverse =>
      exact ⟨typed.right.mono fromUse, typed.left.mono fromCapture, typed.canonical, matchedCanonical⟩

/-- **An authored equation instance at a typed place**: at the binder context
`bound` and the type `type`, through one orientation of an equation read as a
rule.  The source is an object term of the place and matches the orientation's
matched side; the orientation is typed at `type`; the final bindings put at each
variable of its instances an object term of its declared type in its scope over
`bound`, and bind each rest of the produced side to a collection value; the
target is the produced side under the final bindings, each value lifted from its
capture depth to its use depth. -/
inductive SortedEquationInstanceAt
    (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (bound : List TypeExpr) (type : TypeExpr) :
    Nat → Pattern → Pattern → Prop where
  | oriented
      {fuel : Nat} {equation : Equation} {orientation : Orientation} {scope : BinderScope}
      {source target : Pattern} {initialBindings finalBindings : Bindings} :
      List.Mem equation language.equations → readsRaw equation = true →
      OpenPatternWellSorted language FreeTypeContext.empty bound type source →
      initialBindings ∈ matchPattern (orientedRule equation orientation).left source →
      PremisesAt base language fuel initialBindings equation.premises finalBindings →
      RuleTyping language (orientedRule equation orientation) scope type →
      SortedBindings language FreeTypeContext.empty bound scope
        (instanceContext (orientedRule equation orientation)) finalBindings →
      RestsSpliced (orientedRule equation orientation).right finalBindings →
      applyBindingsForRule language (orientedRule equation orientation) finalBindings = target →
      SortedEquationInstanceAt base language bound type fuel source target
  /-- **A declared instance at a typed place**: an equation with binders that declares its binding dependencies, read
  under its declaration in one orientation. The source is an object term of the place and matches the orientation's
  matched side by the orientation's reading (`ReferenceStep.matchRule`), so the occurrences of a metavariable read one
  value through the arguments the declaration gives each of them; the orientation has no premises and is typed against
  its declaration at `type`; the bindings put at each variable an object term of its declared type in its scope over
  `bound`, and bind each rest of the produced side to a collection value; the target is the produced side instantiated
  under the declaration, each occurrence receiving the arguments the declaration gives it. -/
  | declared
      {fuel : Nat} {equation : Equation} {orientation : Orientation} {scope : BinderScope}
      {spec : RuleBindingSpec} {source target : Pattern} {bindings : Bindings} :
      List.Mem equation language.equations → readsRaw equation = false → equation.premises = [] →
      (orientedRule equation orientation).bindings = some spec →
      OpenPatternWellSorted language FreeTypeContext.empty bound type source →
      bindings ∈ Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule (orientedRule equation orientation) source →
      DeclaredTyping language (orientedRule equation orientation) spec scope type →
      SortedBindings language FreeTypeContext.empty bound scope
        (instanceContext (orientedRule equation orientation)) bindings →
      RestsSpliced (orientedRule equation orientation).right bindings →
      Mettapedia.OSLF.MeTTaIL.ReferenceStep.ruleReduct? (orientedRule equation orientation) bindings = some target →
      SortedEquationInstanceAt base language bound type fuel source target

/-- A sorted instance at a typed place has some finite premise-derivation
depth. -/
def SortedEquationInstance
    (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (bound : List TypeExpr) (type : TypeExpr) (source target : Pattern) : Prop :=
  ∃ fuel, SortedEquationInstanceAt base language bound type fuel source target

/-- **Equations that move no value across a binder**: each equation keeps its
places, so plain substitution reads it (`keepsPlace`), and each orientation, read
as a rule, uses every value at the depth where its matched side captures it, so
the scope-correct applier is the plain one on it. -/
def EquationsDepthAligned (language : LanguageDef.Source) : Prop :=
  ∀ equation ∈ language.equations, keepsPlace equation = true ∧ ∀ orientation,
    ruleDepthAligned (orientedRule equation orientation) = true

/-- **On equations that move no value across a binder, the discipline only
removes instances.** -/
theorem equationInstance_of_sortedEquationInstance
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (aligned : EquationsDepthAligned language)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (sorted : SortedEquationInstance base language bound type source target) :
    EquationInstance base language source target := by
  obtain ⟨fuel, instance'⟩ := sorted
  refine ⟨fuel, ?_⟩
  cases instance' with
  | @oriented equation orientation _ _ _ _ final member raw _ matched premises _ _ _ applied =>
      have plain := applyBindingsForRuleUsing_empty_eq_applyBindings
        (orientedRule equation orientation) final ((aligned equation member).2 orientation)
      rw [← applied]
      cases orientation with
      | forward => exact EquationInstanceAt.forward member raw matched premises plain.symm (aligned equation member).1
      | reverse => exact EquationInstanceAt.reverse member raw matched premises plain.symm (aligned equation member).1
  | declared member notRaw => exact absurd (readsRaw_of_keepsPlace (aligned _ member).1) (by simp [notRaw])

/-- The source of a sorted instance is an object term of its place. -/
theorem SortedEquationInstance.source_object
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (sorted : SortedEquationInstance base language bound type source target) :
    OpenPatternWellSorted language FreeTypeContext.empty bound type source := by
  obtain ⟨_, instance'⟩ := sorted
  cases instance' with
  | oriented _ _ object => exact object
  | declared _ _ _ _ object => exact object

/-! ## Derived laws at a typed place -/

/-- **A presentation-derived law at a typed place**, at the binder context
`bound` and the type of the place.  A law of a collection kind is a law at
every sort of its collection, so it is read wherever the collection stands.  A
law of a declared collection algebra is a law of the algebra's category: it is
read only at a place of that category, through the algebra rule's own
typing, so the elements it rearranges are terms of the category under the
place's binders. -/
inductive SortedDerivedInstance (language : LanguageDef.Source) (bound : List TypeExpr) :
    TypeExpr → Pattern → Pattern → Prop where
  | bagPerm {type : TypeExpr} {rule : GrammarRule} {elements elements' : List Pattern} :
      rule ∈ language.terms →
      CollectionTypedAt language rule .hashBag elements →
      List.Perm elements elements' →
      SortedDerivedInstance language bound type
        (.collection .hashBag elements none) (.collection .hashBag elements' none)
  | setPerm {type : TypeExpr} {rule : GrammarRule} {elements elements' : List Pattern} :
      rule ∈ language.terms →
      CollectionTypedAt language rule .hashSet elements →
      List.Perm elements elements' →
      SortedDerivedInstance language bound type
        (.collection .hashSet elements none) (.collection .hashSet elements' none)
  | setDedup {type : TypeExpr} {rule : GrammarRule} {element : Pattern}
      {elements : List Pattern} :
      rule ∈ language.terms →
      CollectionTypedAt language rule .hashSet (element :: element :: elements) →
      SortedDerivedInstance language bound type
        (.collection .hashSet (element :: element :: elements) none)
        (.collection .hashSet (element :: elements) none)
  | flatten {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra}
      {pre inner post : List Pattern} :
      AlgebraRule language rule kind algebra →
      algebra.flatten = true →
      ElementsHaveType language FreeTypeContext.empty bound (pre ++ inner ++ post)
        (.base rule.category) →
      SortedDerivedInstance language bound (.base rule.category)
        (collectionValue rule kind (pre ++ (collectionValue rule kind inner) :: post))
        (collectionValue rule kind (pre ++ inner ++ post))
  | singleton {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra}
      {element : Pattern} :
      AlgebraRule language rule kind algebra →
      algebra.flatten = true →
      HasType language FreeTypeContext.empty bound element (.base rule.category) →
      SortedDerivedInstance language bound (.base rule.category)
        (collectionValue rule kind [element]) element
  | unitElim {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra}
      {unit : String} {pre post : List Pattern} :
      AlgebraRule language rule kind algebra →
      algebra.unit = some unit →
      ElementsHaveType language FreeTypeContext.empty bound (pre ++ post)
        (.base rule.category) →
      SortedDerivedInstance language bound (.base rule.category)
        (collectionValue rule kind (pre ++ (.apply unit []) :: post))
        (collectionValue rule kind (pre ++ post))
  | emptyUnit {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra}
      {unit : String} :
      AlgebraRule language rule kind algebra →
      algebra.unit = some unit →
      SortedDerivedInstance language bound (.base rule.category)
        (collectionValue rule kind []) (.apply unit [])

/-- A bare algebra rule types a collection of terms of its category. -/
theorem AlgebraRule.collection_hasType {language : LanguageDef.Source} {rule : GrammarRule}
    {kind : CollType} {algebra : CollectionAlgebra}
    (algebraRule : AlgebraRule language rule kind algebra)
    (bare : rule.collectionRepresentation = .bare) {bound : List TypeExpr}
    {elements : List Pattern}
    (typed : ElementsHaveType language FreeTypeContext.empty bound elements
      (.base rule.category)) :
    HasType language FreeTypeContext.empty bound (.collection kind elements none)
      (.base rule.category) := by
  obtain ⟨parameterName, parameters⟩ := algebraRule.selfSorted
  exact .collectionConstructor algebraRule.authored
    (by rw [GrammarRule.bareParams_of_bare _ bare, parameters]) typed

/-- Both presentations use the same element typing and the same sort.
The retained head takes the structural collection as its one argument. -/
theorem AlgebraRule.value_hasType {language : LanguageDef.Source} {rule : GrammarRule}
    {kind : CollType} {algebra : CollectionAlgebra} (h : AlgebraRule language rule kind algebra)
    {bound : List TypeExpr} {xs : List Pattern}
    (typed : ElementsHaveType language FreeTypeContext.empty bound xs (.base rule.category)) :
    HasType language FreeTypeContext.empty bound (collectionValue rule kind xs)
      (.base rule.category) := by
  cases mode : rule.collectionRepresentation with
  | bare => rw [collectionValue_bare mode]; exact h.collection_hasType mode typed
  | wrapped =>
    rw [collectionValue_wrapped mode]
    refine .constructor h.authored ?_ ?_
    · simp [UsesBareCollection,GrammarRule.bareParams,mode]
    · obtain ⟨name,shape⟩ := h.selfSorted
      rw [shape]
      exact .cons (expected := .collection kind (.base rule.category)) trivial rfl
        (.collection typed) .nil

/-- The unit of an algebra rule is a term of its category. -/
theorem AlgebraRule.unit_hasType {language : LanguageDef.Source} {rule : GrammarRule}
    {kind : CollType} {algebra : CollectionAlgebra}
    (algebraRule : AlgebraRule language rule kind algebra) {unit : String}
    (declared : algebra.unit = some unit) (bound : List TypeExpr) :
    HasType language FreeTypeContext.empty bound (.apply unit []) (.base rule.category) := by
  obtain ⟨unitRule, unitMember, rfl, categoryEq, parametersEq⟩ :=
    algebraRule.unitAuthored unit declared
  rw [← categoryEq]
  apply HasType.constructor unitMember
  · rintro ⟨parameterName, collectionKind, elementType, shape⟩
    have ordinaryShape := (GrammarRule.bareParams_cons_iff _ _ _).mp shape |>.2
    rw [parametersEq] at ordinaryShape
    cases ordinaryShape
  · rw [parametersEq]
    exact .nil

/-- **The discipline only removes derived laws.**  The sort premise of an
algebra law is the algebra rule's own typing of its collection. -/
theorem derivedInstance_of_sorted {language : LanguageDef.Source} {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern}
    (derived : SortedDerivedInstance language bound type source target) :
    DerivedInstance language source target := by
  cases derived with
  | bagPerm member typed permutation => exact .bagPerm member typed permutation
  | setPerm member typed permutation => exact .setPerm member typed permutation
  | setDedup member typed => exact .setDedup member typed
  | flatten algebraRule flattens typed =>
      refine .flatten algebraRule flattens ⟨_, bound,
        algebraRule.value_hasType (elementsHaveType_iff.mpr ?_)⟩
      intro element member
      simp only [List.mem_append, List.mem_cons] at member
      rcases member with inPre | rfl | inPost
      · exact elementsHaveType_iff.mp typed element (by simp [inPre])
      · exact algebraRule.value_hasType (elementsHaveType_iff.mpr
          fun inner member => elementsHaveType_iff.mp typed inner (by simp [member]))
      · exact elementsHaveType_iff.mp typed element (by simp [inPost])
  | singleton algebraRule flattens typed =>
      exact .singleton algebraRule flattens
        ⟨_, bound, algebraRule.value_hasType (.cons typed (.nil _ _))⟩
  | unitElim algebraRule declared typed =>
      refine .unitElim algebraRule declared ⟨_, bound,
        algebraRule.value_hasType (elementsHaveType_iff.mpr ?_)⟩
      intro element member
      simp only [List.mem_append, List.mem_cons] at member
      rcases member with inPre | rfl | inPost
      · exact elementsHaveType_iff.mp typed element (by simp [inPre])
      · exact algebraRule.unit_hasType declared bound
      · exact elementsHaveType_iff.mp typed element (by simp [inPost])
  | emptyUnit algebraRule declared =>
      exact .emptyUnit algebraRule declared
        ⟨_, bound, algebraRule.value_hasType (.nil _ _)⟩

/-- **A derived law keeps the type of its place.**  A law of a collection kind
keeps the elements' type, whichever typing the place gives the collection; an
algebra law produces a term of its category by its own typing. -/
theorem SortedDerivedInstance.target_typed {language : LanguageDef.Source}
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (derived : SortedDerivedInstance language bound type source target)
    (typed : HasType language FreeTypeContext.empty bound source type) :
    HasType language FreeTypeContext.empty bound target type := by
  have kindLaw : ∀ {kind : CollType} {elements elements' : List Pattern},
      HasType language FreeTypeContext.empty bound (.collection kind elements none) type →
      (∀ element ∈ elements', element ∈ elements) →
      HasType language FreeTypeContext.empty bound (.collection kind elements' none) type := by
    intro kind elements elements' collectionTyped included
    rcases hasType_collection_inversion collectionTyped with
      ⟨elementType, rfl, elementsTyped⟩ |
        ⟨rule, parameterName, elementType, member, shape, rfl, elementsTyped⟩
    · exact .collection (elementsHaveType_iff.mpr fun element inside =>
        elementsHaveType_iff.mp elementsTyped element (included element inside))
    · exact .collectionConstructor member shape (elementsHaveType_iff.mpr fun element inside =>
        elementsHaveType_iff.mp elementsTyped element (included element inside))
  cases derived with
  | bagPerm _ _ permutation =>
      exact kindLaw typed fun _ member => permutation.mem_iff.mpr member
  | setPerm _ _ permutation =>
      exact kindLaw typed fun _ member => permutation.mem_iff.mpr member
  | setDedup _ _ => exact kindLaw typed fun _ member => List.mem_cons_of_mem _ member
  | flatten algebraRule _ elementsTyped => exact algebraRule.value_hasType elementsTyped
  | singleton _ _ elementTyped => exact elementTyped
  | unitElim algebraRule _ elementsTyped =>
      exact algebraRule.value_hasType elementsTyped
  | emptyUnit algebraRule declared => exact algebraRule.unit_hasType declared bound

/-- **A derived law relates object patterns exactly to object patterns.** -/
theorem DerivedInstance.isObjectPattern_iff {language : LanguageDef.Source} {source target : Pattern}
    (derived : DerivedInstance language source target) :
    isObjectPattern source = true ↔ isObjectPattern target = true := by
  refine ⟨derived_isObjectPattern derived, fun object => ?_⟩
  cases derived with
  | bagPerm _ _ permutation =>
      simp only [isObjectPattern, Option.isNone_none, Bool.true_and,
        isObjectPatternList_iff] at object ⊢
      exact fun pattern membership => object pattern (permutation.mem_iff.mp membership)
  | setPerm _ _ permutation =>
      simp only [isObjectPattern, Option.isNone_none, Bool.true_and,
        isObjectPatternList_iff] at object ⊢
      exact fun pattern membership => object pattern (permutation.mem_iff.mp membership)
  | setDedup _ _ =>
      simp only [isObjectPattern, Option.isNone_none, Bool.true_and,
        isObjectPatternList_iff, List.mem_cons] at object ⊢
      rintro pattern (rfl | rfl | inTail)
      · exact object _ (Or.inl rfl)
      · exact object _ (Or.inl rfl)
      · exact object pattern (Or.inr inTail)
  | flatten _ _ _ =>
      simp only [collectionValue_object,
        isObjectPatternList_iff, List.mem_append, List.mem_cons] at object ⊢
      rintro pattern (inPre | rfl | inPost)
      · exact object pattern (Or.inl (Or.inl inPre))
      · simp only [collectionValue_object,
          isObjectPatternList_iff]
        exact fun inner member => object inner (Or.inl (Or.inr member))
      · exact object pattern (Or.inr inPost)
  | singleton _ _ _ =>
      simp only [collectionValue_object,
        isObjectPatternList_iff, List.mem_singleton]
      rintro _ rfl
      exact object
  | unitElim _ _ _ =>
      simp only [collectionValue_object,
        isObjectPatternList_iff, List.mem_append, List.mem_cons] at object ⊢
      rintro pattern (inPre | rfl | inPost)
      · exact object pattern (Or.inl inPre)
      · simp [isObjectPattern, isObjectPatternList]
      · exact object pattern (Or.inr inPost)
  | emptyUnit _ _ _ => simp [collectionValue_object, isObjectPatternList]

/-- **A derived law relates canonically bound patterns exactly to canonically
bound patterns.** -/
theorem DerivedInstance.hasCanonicalBinderMetadata_iff {language : LanguageDef.Source}
    {source target : Pattern} (derived : DerivedInstance language source target) :
    source.hasCanonicalBinderMetadata = true ↔ target.hasCanonicalBinderMetadata = true := by
  refine ⟨derived_hasCanonicalBinderMetadata derived, fun canonical => ?_⟩
  cases derived with
  | bagPerm _ _ permutation =>
      simp only [Pattern.hasCanonicalBinderMetadata,
        hasCanonicalBinderMetadataList_iff] at canonical ⊢
      exact fun pattern membership => canonical pattern (permutation.mem_iff.mp membership)
  | setPerm _ _ permutation =>
      simp only [Pattern.hasCanonicalBinderMetadata,
        hasCanonicalBinderMetadataList_iff] at canonical ⊢
      exact fun pattern membership => canonical pattern (permutation.mem_iff.mp membership)
  | setDedup _ _ =>
      simp only [Pattern.hasCanonicalBinderMetadata,
        hasCanonicalBinderMetadataList_iff, List.mem_cons] at canonical ⊢
      rintro pattern (rfl | rfl | inTail)
      · exact canonical _ (Or.inl rfl)
      · exact canonical _ (Or.inl rfl)
      · exact canonical pattern (Or.inr inTail)
  | flatten _ _ _ =>
      simp only [collectionValue_metadata,
        hasCanonicalBinderMetadataList_iff, List.mem_append, List.mem_cons] at canonical ⊢
      rintro pattern (inPre | rfl | inPost)
      · exact canonical pattern (Or.inl (Or.inl inPre))
      · simp only [collectionValue_metadata, hasCanonicalBinderMetadataList_iff]
        exact fun inner member => canonical inner (Or.inl (Or.inr member))
      · exact canonical pattern (Or.inr inPost)
  | singleton _ _ _ =>
      simp only [collectionValue_metadata, hasCanonicalBinderMetadataList_iff,
        List.mem_singleton]
      rintro _ rfl
      exact canonical
  | unitElim _ _ _ =>
      simp only [collectionValue_metadata,
        hasCanonicalBinderMetadataList_iff, List.mem_append, List.mem_cons] at canonical ⊢
      rintro pattern (inPre | rfl | inPost)
      · exact canonical pattern (Or.inl inPre)
      · simp [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
      · exact canonical pattern (Or.inr inPost)
  | emptyUnit _ _ _ =>
      simp [collectionValue_metadata, Pattern.hasCanonicalBinderMetadataList]

/-! ### The algebra laws at their category

A place of an algebra's category may type a collection through any bare
constructor of that category.  When collection choice is deterministic, every
such constructor of the algebra's kind has the algebra's element type, so every
collection standing at the category is read through the algebra rule, and the
algebra laws apply at every place of the category. -/

section AlgebraAtCategory

variable {language : LanguageDef.Source} {bound : List TypeExpr} {rule : GrammarRule}
  {kind : CollType} {algebra : CollectionAlgebra}

/-- With deterministic collection choice, a collection of the algebra's kind at
the algebra's category has elements of the category. -/
theorem AlgebraRule.elements_of_hasType {free : FreeTypeContext} (deterministic : CollectionChoiceDeterministic language)
    (algebraRule : AlgebraRule language rule kind algebra)
    (bare : rule.collectionRepresentation = .bare) {elements : List Pattern}
    {rest : Option String}
    (typed : HasType language free bound (.collection kind elements rest)
      (.base rule.category)) :
    ElementsHaveType language free bound elements (.base rule.category) := by
  rcases hasType_collection_inversion typed with
    ⟨_, typeEq, _⟩ | ⟨carrier, parameterName, elementType, member, shape, typeEq,
      elementsTyped⟩
  · cases typeEq
  · obtain ⟨ownName, parameters⟩ := algebraRule.selfSorted
    have elementEq : elementType = .base rule.category :=
      deterministic member algebraRule.authored shape
        (by rw [GrammarRule.bareParams_of_bare _ bare, parameters])
        (TypeExpr.base.inj typeEq).symm
    exact elementEq ▸ elementsTyped

/-- A stored head selects the constructor directly. In the compact
representation its kind and result sort must determine the element sort. -/
theorem AlgebraRule.value_elements {free : FreeTypeContext} (valid : language.validate = [])
    (deterministic : rule.collectionRepresentation = .bare → CollectionChoiceDeterministic language)
    (h : AlgebraRule language rule kind algebra) {xs : List Pattern}
    (typed : HasType language free bound (collectionValue rule kind xs)
      (.base rule.category)) :
    ElementsHaveType language free bound xs (.base rule.category) := by
  cases mode : rule.collectionRepresentation with
  | bare =>
    rw [collectionValue_bare mode] at typed
    exact h.elements_of_hasType (deterministic mode) mode typed
  | wrapped =>
    rw [collectionValue_wrapped mode] at typed
    obtain ⟨r,mem,head,_,_,args⟩ := hasType_apply_inversion typed
    have same : rule = r := List.inj_on_of_nodup_map
      (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid) h.authored mem head
    subst r
    obtain ⟨_,shape⟩ := h.selfSorted
    rw [shape] at args
    cases args with
    | cons _ found field _ =>
      simp only [parameterType?,Option.some.injEq] at found
      subst_vars
      cases field with
      | collection elems => exact elems

/-- **Flattening at the category.** -/
theorem SortedDerivedInstance.flatten_of_hasType
    (valid : language.validate = []) (deterministic : CollectionChoiceDeterministic language)
    (algebraRule : AlgebraRule language rule kind algebra) (flattens : algebra.flatten = true)
    {pre inner post : List Pattern}
    (typed : HasType language FreeTypeContext.empty bound
      (collectionValue rule kind (pre ++ (collectionValue rule kind inner) :: post))
      (.base rule.category)) :
    SortedDerivedInstance language bound (.base rule.category)
      (collectionValue rule kind (pre ++ (collectionValue rule kind inner) :: post))
      (collectionValue rule kind (pre ++ inner ++ post)) := by
  have elementsTyped := algebraRule.value_elements valid (fun _ => deterministic) typed
  refine .flatten algebraRule flattens (elementsHaveType_iff.mpr ?_)
  intro element member
  simp only [List.mem_append] at member
  rcases member with (inPre | inInner) | inPost
  · exact elementsHaveType_iff.mp elementsTyped element (by simp [inPre])
  · have nested := elementsHaveType_iff.mp elementsTyped (collectionValue rule kind inner) (by simp)
    exact elementsHaveType_iff.mp (algebraRule.value_elements valid (fun _ => deterministic) nested)
      element inInner
  · exact elementsHaveType_iff.mp elementsTyped element (by simp [inPost])

/-- **The singleton law at the category.** -/
theorem SortedDerivedInstance.singleton_of_hasType
    (valid : language.validate = []) (deterministic : CollectionChoiceDeterministic language)
    (algebraRule : AlgebraRule language rule kind algebra) (flattens : algebra.flatten = true)
    {element : Pattern}
    (typed : HasType language FreeTypeContext.empty bound (collectionValue rule kind [element])
      (.base rule.category)) :
    SortedDerivedInstance language bound (.base rule.category)
      (collectionValue rule kind [element]) element :=
  .singleton algebraRule flattens
    (elementsHaveType_iff.mp (algebraRule.value_elements valid (fun _ => deterministic) typed) element
      (by simp))

/-- **Absorption of the unit at the category.** -/
theorem SortedDerivedInstance.unitElim_of_hasType
    (valid : language.validate = []) (deterministic : CollectionChoiceDeterministic language)
    (algebraRule : AlgebraRule language rule kind algebra) {unit : String}
    (declared : algebra.unit = some unit)
    {pre post : List Pattern}
    (typed : HasType language FreeTypeContext.empty bound
      (collectionValue rule kind (pre ++ (.apply unit []) :: post)) (.base rule.category)) :
    SortedDerivedInstance language bound (.base rule.category)
      (collectionValue rule kind (pre ++ (.apply unit []) :: post))
      (collectionValue rule kind (pre ++ post)) := by
  have elementsTyped := algebraRule.value_elements valid (fun _ => deterministic) typed
  refine .unitElim algebraRule declared (elementsHaveType_iff.mpr ?_)
  intro element member
  simp only [List.mem_append] at member
  rcases member with inPre | inPost
  · exact elementsHaveType_iff.mp elementsTyped element (by simp [inPre])
  · exact elementsHaveType_iff.mp elementsTyped element (by simp [inPost])

end AlgebraAtCategory

/-! ## The typed-place closure -/

/-- One generator at a typed place: an authored instance or a derived law, both
read at the place's binder context and type. -/
def SortedEquationGenerator
    (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (bound : List TypeExpr) (type : TypeExpr) (source target : Pattern) : Prop :=
  SortedEquationInstance base language bound type source target ∨
    SortedDerivedInstance language bound type source target

theorem equationGenerator_of_sorted
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (aligned : EquationsDepthAligned language)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (generator : SortedEquationGenerator base language bound type source target) :
    EquationGenerator base language source target :=
  generator.imp (equationInstance_of_sortedEquationInstance aligned) derivedInstance_of_sorted

/-- **One generator at a typed place of a term**, at the binder context `bound`
and the type `type` of the whole term.  Many-sorted equational logic replaces
only at a position of the equation's sort: the typing of the context descends
to its hole at the binder context `holeBound` and the type `holeType`, the
generator is read there, and the replacement keeps the representation each
authored parameter on the path requires. -/
inductive SortedEquationContextStep
    (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (bound : List TypeExpr) (type : TypeExpr) :
    Pattern → Pattern → Prop where
  | inContext (context : OneHoleContext) {redex contractum : Pattern}
      {holeBound : List TypeExpr} {holeType : TypeExpr} :
      TypedAt language FreeTypeContext.empty redex context bound type holeBound holeType →
      RepresentationCompatible redex contractum →
      SortedEquationGenerator base language holeBound holeType redex contractum →
      SortedEquationContextStep base language bound type
        (context.fill redex) (context.fill contractum)

theorem equationContextStep_of_sorted
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (aligned : EquationsDepthAligned language)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (step : SortedEquationContextStep base language bound type source target) :
    EquationContextStep base language source target := by
  cases step with
  | inContext context _ _ generator =>
      exact EquationContextStep.inContext context (equationGenerator_of_sorted aligned generator)

/-- The source of a typed step is a term of the step's binder context and
type. -/
theorem SortedEquationContextStep.source_typed
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (step : SortedEquationContextStep base language bound type source target) :
    HasType language FreeTypeContext.empty bound source type := by
  cases step with
  | inContext _ selected _ _ => exact selected.source_typed

/-- A pattern that is not a binder node can be replaced by any pattern without
losing the representation an authored parameter requires: only a binder node
represents an abstraction parameter, and above the hole the two fillings share
their frame. -/
theorem representationCompatible_of_not_binder {source : Pattern} (target : Pattern)
    (notLambda : ∀ binder body, source ≠ .lambda binder body)
    (notMultiLambda : ∀ arity binders body, source ≠ .multiLambda arity binders body) :
    RepresentationCompatible source target := by
  intro context parameter represented
  cases context with
  | hole =>
      cases parameter with
      | simple => trivial
      | abstractionNamed binderName bodyName parameterType =>
          obtain ⟨label, body, shape⟩ :=
            (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented
          exact absurd shape (notLambda label body)
      | multiAbstractionNamed binderNames bodyName parameterType =>
          obtain ⟨arity, labels, body, shape⟩ :=
            (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented
          exact absurd shape (notMultiLambda arity labels body)
  | apply _ _ _ _ =>
      cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
  | lambda binder _ =>
      cases binder <;> cases parameter <;>
        simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
  | multiLambda _ binders _ =>
      cases binders <;> cases parameter <;>
        simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
  | substBody _ _ =>
      cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
  | substReplacement _ _ =>
      cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]
  | collection _ _ _ _ _ =>
      cases parameter <;> simp_all [MatchesParameterRepresentation, OneHoleContext.fill]

/-- The source of a derived law is a collection, so it can be replaced by its
target wherever it stands. -/
theorem SortedDerivedInstance.representationCompatible {language : LanguageDef.Source}
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (derived : SortedDerivedInstance language bound type source target) :
    RepresentationCompatible source target := by
  have op (r : GrammarRule) (k : CollType) (xs : List Pattern) (p : Pattern) :
      RepresentationCompatible (collectionValue r k xs) p := by
    cases h : r.collectionRepresentation <;> simp only [collectionValue,h] <;>
      apply representationCompatible_of_not_binder <;> simp
  cases derived <;> first
    | exact op _ _ _ _
    | apply representationCompatible_of_not_binder <;> simp

/-- A typed step stays a typed step inside a further context whose typing
descends to the step's place. -/
theorem SortedEquationContextStep.fill
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {outer : OneHoleContext} {bound innerBound : List TypeExpr} {type innerType : TypeExpr}
    {source target : Pattern}
    (selected : TypedAt language FreeTypeContext.empty source outer bound type innerBound
      innerType)
    (step : SortedEquationContextStep base language innerBound innerType source target) :
    SortedEquationContextStep base language bound type (outer.fill source)
      (outer.fill target) := by
  cases step with
  | inContext inner innerSelected compatible generator =>
      have composite := TypedAt.comp selected innerSelected
      simpa only [OneHoleContext.fill_comp] using
        SortedEquationContextStep.inContext (outer.comp inner) composite compatible generator

/-! ## The disciplined theory of closed terms -/

/-- **The disciplined equation theory of closed terms**: the least equivalence
containing every typed step of a term under no binders, at each of its types.
A pattern records neither a binder context nor a type, so the theory of
patterns reads each step where a closed term stands; an open pattern is the
body of a binder, and is equated inside the closed terms that bind it. -/
def SortedEquationEquiv
    (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
    Pattern → Pattern → Prop :=
  Relation.EqvGen fun left right => ∃ type, SortedEquationContextStep base language [] type left right

/-- **On equations that move no value across a binder it is contained in the
generated one**, so a negative about it is a statement about the discipline
rather than about a different presentation. -/
theorem equationEquiv_of_sortedEquationEquiv
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (aligned : EquationsDepthAligned language)
    {left right : Pattern}
    (equivalent : SortedEquationEquiv base language left right) :
    EquationEquiv base language left right := by
  induction equivalent with
  | rel _ _ step =>
      obtain ⟨_, step⟩ := step
      exact Relation.EqvGen.rel _ _ (equationContextStep_of_sorted aligned step)
  | refl pattern => exact Relation.EqvGen.refl pattern
  | symm _ _ _ inductionHypothesis => exact Relation.EqvGen.symm _ _ inductionHypothesis
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

/-- **The invariance principle.**  A predicate respected by every typed step of
a closed term is respected by the whole disciplined theory.  This is what a
frame of predicates needs, and what the permissive theory does not supply. -/
theorem sortedEquationEquiv_invariant
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {predicate : Pattern → Prop}
    (respects : ∀ (type : TypeExpr) (left right : Pattern),
      SortedEquationContextStep base language [] type left right →
      (predicate left ↔ predicate right))
    {left right : Pattern}
    (equivalent : SortedEquationEquiv base language left right) :
    predicate left ↔ predicate right := by
  induction equivalent with
  | rel _ _ step =>
      obtain ⟨type, step⟩ := step
      exact respects type _ _ step
  | refl _ => exact Iff.rfl
  | symm _ _ _ inductionHypothesis => exact inductionHypothesis.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- A generator's sides sit in a context, and a predicate that reads only the
context's own frame cannot tell them apart.  This is the half of `respects`
that every concrete invariant shares, so it is proved once here: outside the
hole, a predicate of the head former is independent of what is plugged in. -/
theorem headedBy_fill_congr (label : String) :
    ∀ (context : OneHoleContext) (left right : Pattern),
      context ≠ .hole →
      ((∃ inner, context.fill left = .apply label [inner]) ↔
        (∃ inner, context.fill right = .apply label [inner]))
  | .hole, _, _, notHole => absurd rfl notHole
  | .apply constructor before inner after, left, right, _ => by
      simp only [OneHoleContext.fill, Pattern.apply.injEq]
      constructor
      · rintro ⟨witness, sameLabel, shape⟩
        refine ⟨inner.fill right, sameLabel, ?_⟩
        cases before with
        | nil =>
            cases after with
            | nil => rfl
            | cons _ _ => simp at shape
        | cons _ _ => simp at shape
      · rintro ⟨witness, sameLabel, shape⟩
        refine ⟨inner.fill left, sameLabel, ?_⟩
        cases before with
        | nil =>
            cases after with
            | nil => rfl
            | cons _ _ => simp at shape
        | cons _ _ => simp at shape
  | .lambda _ _, _, _, _ => by
      simp only [OneHoleContext.fill]
      constructor <;> rintro ⟨witness, shape⟩ <;> exact Pattern.noConfusion shape
  | .multiLambda _ _ _, _, _, _ => by
      simp only [OneHoleContext.fill]
      constructor <;> rintro ⟨witness, shape⟩ <;> exact Pattern.noConfusion shape
  | .substBody _ _, _, _, _ => by
      simp only [OneHoleContext.fill]
      constructor <;> rintro ⟨witness, shape⟩ <;> exact Pattern.noConfusion shape
  | .substReplacement _ _, _, _, _ => by
      simp only [OneHoleContext.fill]
      constructor <;> rintro ⟨witness, shape⟩ <;> exact Pattern.noConfusion shape
  | .collection _ _ _ _ _, _, _, _ => by
      simp only [OneHoleContext.fill]
      constructor <;> rintro ⟨witness, shape⟩ <;> exact Pattern.noConfusion shape

/-- **A derived law at a closed place is a law of the disciplined theory.** -/
theorem sortedDerivedInstance_equivalent
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {type : TypeExpr} {source target : Pattern}
    (derivedWitness : SortedDerivedInstance language [] type source target)
    (typed : HasType language FreeTypeContext.empty [] source type) :
    SortedEquationEquiv base language source target :=
  Relation.EqvGen.rel _ _ ⟨type,
    SortedEquationContextStep.inContext .hole (.here typed)
      derivedWitness.representationCompatible (Or.inr derivedWitness)⟩

/-! ## The disciplined operational theory

A presentation's operational theory is its authored step with a change of
representative at each end.  Everything below is the ordinary construction with
the disciplined equivalence in place of the permissive one, so the two theories
differ in exactly one thing, and the containment theorems say which.
-/

/-- The disciplined equivalence is an equivalence. -/
def sortedEquationSetoid
    (base : BasePremiseEvaluator) (language : LanguageDef.Source) : Setoid Pattern where
  r := SortedEquationEquiv base language
  iseqv :=
    ⟨Relation.EqvGen.refl,
      fun relation => Relation.EqvGen.symm _ _ relation,
      fun first second => Relation.EqvGen.trans _ _ _ first second⟩

/-- One authored rewrite, with disciplined changes of representative at both
ends. -/
def StepModuloSortedEquations
    (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (source target : Pattern) : Prop :=
  ∃ redex contractum : Pattern,
    SortedEquationEquiv base language source redex ∧
      Step base language redex contractum ∧
        SortedEquationEquiv base language contractum target

theorem stepModuloSortedEquations_resp_left
    (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
    ∀ {source source' target : Pattern},
      SortedEquationEquiv base language source source' →
      StepModuloSortedEquations base language source target →
      ∃ target', StepModuloSortedEquations base language source' target' ∧
        SortedEquationEquiv base language target target' := by
  intro source source' target sourceEquivalent
  rintro ⟨redex, contractum, redexEquivalent, primitive, targetEquivalent⟩
  refine ⟨target, ⟨redex, contractum, ?_, primitive, targetEquivalent⟩, ?_⟩
  · exact (sortedEquationSetoid base language).iseqv.trans
      ((sortedEquationSetoid base language).iseqv.symm sourceEquivalent)
      redexEquivalent
  · exact (sortedEquationSetoid base language).iseqv.refl target

theorem stepModuloSortedEquations_resp_right
    (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
    ∀ {source target target' : Pattern},
      StepModuloSortedEquations base language source target →
      SortedEquationEquiv base language target target' →
      StepModuloSortedEquations base language source target' := by
  rintro source target target' ⟨redex, contractum, redexEquivalent, primitive,
    targetEquivalent⟩ targetsEquivalent
  exact ⟨redex, contractum, redexEquivalent, primitive,
    (sortedEquationSetoid base language).iseqv.trans targetEquivalent
      targetsEquivalent⟩

/-- **The disciplined generated theory.**  Same presentation, same authored
step; the equations are read at the sorts of their places. -/
def gsltModuloSortedEquations
    (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
    Mettapedia.GSLT.GSLT where
  Term := Pattern
  equations := sortedEquationSetoid base language
  rewrites := StepModuloSortedEquations base language
  rewrites_resp_left := stepModuloSortedEquations_resp_left base language
  rewrites_resp_right := stepModuloSortedEquations_resp_right base language

/-- On equations that move no value across a binder, the disciplined step is a
step of the permissive theory. -/
theorem stepModuloEquations_of_sorted
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (aligned : EquationsDepthAligned language)
    {source target : Pattern}
    (step : StepModuloSortedEquations base language source target) :
    StepModuloEquations base language source target := by
  obtain ⟨redex, contractum, redexEquivalent, primitive, targetEquivalent⟩ := step
  exact ⟨redex, contractum, equationEquiv_of_sortedEquationEquiv aligned redexEquivalent,
    primitive, equationEquiv_of_sortedEquationEquiv aligned targetEquivalent⟩

/-- Every authored step is a disciplined step, so the theory is not empty for
want of equations. -/
theorem stepModuloSortedEquations_of_step
    {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {source target : Pattern}
    (primitive : Step base language source target) :
    StepModuloSortedEquations base language source target :=
  ⟨source, target, (sortedEquationSetoid base language).iseqv.refl source,
    primitive, (sortedEquationSetoid base language).iseqv.refl target⟩

end Mettapedia.GSLT.LanguageDef.EquationSemantics
