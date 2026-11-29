import Mettapedia.GSLT.LanguageDef.RestAwareTyping
import Mettapedia.OSLF.MeTTaIL.Match
import Mettapedia.OSLF.MeTTaIL.SchemaVariables

/-!
# Second-order schema typing

A schema variable matched under binders of a side is matched to an open body.
Its *binder scope* lists the types of those binders, innermost first, and a
schema is typed in a metavariable context whose answer depends on the binders
above each occurrence (`ScopedHasType`).  The capture context of a scope
(`captureContext`) answers a variable exactly under the binders of its scope:
that is how a matched side captures its variables.  The weakening context
(`weakeningContext`) answers it under every binder context that extends its
scope: that is how the two sides of an equation use it.  A rule's right side is
typed in the context of the scope-correct applier (`ruleUseContext`), which
lifts a captured value across the binders added above its use, and a typing of
a rule (`RuleTyping`) reads both sides so.

A collection rest of a schema is a splice: its value must be a collection value
(`RestsSpliced`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.EquationSemantics

open Mettapedia.OSLF.MeTTaIL.Syntax

/-- The binders a schema variable's value may refer to, innermost first, beyond
the ambient context of the instance.  A variable matched under binders of a
rule's left side is matched to an open body; its scope lists the types of
those binders.  A variable whose value refers to no binder of the schema has
the empty scope. -/
abbrev BinderScope := String → List TypeExpr

/-- Every variable has the empty scope: its value lives in the ambient
context of the instance. -/
def BinderScope.empty : BinderScope := fun _ => []

@[simp] theorem BinderScope.empty_apply (name : String) :
    BinderScope.empty name = [] := rfl

end Mettapedia.GSLT.LanguageDef.EquationSemantics

namespace Mettapedia.GSLT.LanguageDef.SortedRewriting

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)

/-! ## Second-order schema typing -/

/-- A metavariable context whose answer may depend on the binders above an
occurrence.  The schema typing of `RestAwareTyping` is the case that ignores
them. -/
abbrev MetaContext := List TypeExpr → FreeTypeContext

/-- A collection rest is a metavariable occurrence of the enclosing collection
type, read at the binders above the collection. -/
def ScopedRestHasType (metaContext : MetaContext) (bound : List TypeExpr) (kind : CollType)
    (elementType : TypeExpr) : Option String → Prop
  | none => True
  | some name => metaContext bound name = some (.collection kind elementType)

mutual
  /-- Schema typing in a metavariable context that reads the binders above each
  occurrence.  Every other rule is the rest-aware schema typing. -/
  inductive ScopedHasType (language : LanguageDef) (metaContext : MetaContext) :
      List TypeExpr → Pattern → TypeExpr → Prop where
    | bvar {bound : List TypeExpr} {index : Nat} {type : TypeExpr} :
        bound[index]? = some type →
        ScopedHasType language metaContext bound (.bvar index) type
    | fvar {bound : List TypeExpr} {name : String} {type : TypeExpr} :
        metaContext bound name = some type →
        ScopedHasType language metaContext bound (.fvar name) type
    | constructor
        {bound : List TypeExpr} {rule : GrammarRule} {arguments : List Pattern} :
        rule ∈ language.terms →
        ¬ UsesBareCollection rule →
        ScopedArgumentsHaveTypes language metaContext bound arguments rule.params →
        ScopedHasType language metaContext bound (.apply rule.label arguments) (.base rule.category)
    | lambda
        {bound : List TypeExpr} {binder : Option String} {body : Pattern}
        {domain codomain : TypeExpr} :
        ScopedHasType language metaContext (domain :: bound) body codomain →
        ScopedHasType language metaContext bound (.lambda binder body) (.arrow domain codomain)
    | multiLambda
        {bound : List TypeExpr} {arity : Nat} {binders : List String}
        {body : Pattern} {domain codomain : TypeExpr} :
        ScopedHasType language metaContext (List.replicate arity domain ++ bound) body codomain →
        ScopedHasType language metaContext bound (.multiLambda arity binders body)
          (.arrow (.multiBinder domain) codomain)
    | subst
        {bound : List TypeExpr} {body replacement : Pattern}
        {domain codomain : TypeExpr} :
        ScopedHasType language metaContext (domain :: bound) body codomain →
        ScopedHasType language metaContext bound replacement domain →
        ScopedHasType language metaContext bound (.subst body replacement) codomain
    | collection
        {bound : List TypeExpr} {kind : CollType}
        {elements : List Pattern} {rest : Option String} {elementType : TypeExpr} :
        ScopedElementsHaveType language metaContext bound elements elementType →
        ScopedRestHasType metaContext bound kind elementType rest →
        ScopedHasType language metaContext bound (.collection kind elements rest)
          (.collection kind elementType)
    | collectionConstructor
        {bound : List TypeExpr} {rule : GrammarRule} {parameterName : String}
        {kind : CollType} {elements : List Pattern}
        {rest : Option String} {elementType : TypeExpr} :
        rule ∈ language.terms →
        rule.bareParams = [.simple parameterName (.collection kind elementType)] →
        ScopedElementsHaveType language metaContext bound elements elementType →
        ScopedRestHasType metaContext bound kind elementType rest →
        ScopedHasType language metaContext bound (.collection kind elements rest)
          (.base rule.category)

  /-- Ordered constructor arguments in a metavariable context. -/
  inductive ScopedArgumentsHaveTypes (language : LanguageDef) (metaContext : MetaContext) :
      List TypeExpr → List Pattern → List TermParam → Prop where
    | nil {bound : List TypeExpr} :
        ScopedArgumentsHaveTypes language metaContext bound [] []
    | cons
        {bound : List TypeExpr} {argument : Pattern} {arguments : List Pattern}
        {parameter : TermParam} {parameters : List TermParam} {expected : TypeExpr} :
        MatchesParameterRepresentation parameter argument →
        parameterType? parameter = some expected →
        ScopedHasType language metaContext bound argument expected →
        ScopedArgumentsHaveTypes language metaContext bound arguments parameters →
        ScopedArgumentsHaveTypes language metaContext bound
          (argument :: arguments) (parameter :: parameters)

  /-- Collection elements in a metavariable context. -/
  inductive ScopedElementsHaveType (language : LanguageDef) (metaContext : MetaContext) :
      List TypeExpr → List Pattern → TypeExpr → Prop where
    | nil (bound : List TypeExpr) (elementType : TypeExpr) :
        ScopedElementsHaveType language metaContext bound [] elementType
    | cons
        {bound : List TypeExpr} {element : Pattern} {elements : List Pattern}
        {elementType : TypeExpr} :
        ScopedHasType language metaContext bound element elementType →
        ScopedElementsHaveType language metaContext bound elements elementType →
        ScopedElementsHaveType language metaContext bound (element :: elements) elementType
end

theorem ScopedRestHasType.forget {metaContext : MetaContext} {free : FreeTypeContext}
    (sound : ∀ bound name type, metaContext bound name = some type → free name = some type)
    {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr} :
    ∀ {rest : Option String}, ScopedRestHasType metaContext bound kind elementType rest →
      RestAwareTyping.RestHasType free kind elementType rest
  | none, _ => trivial
  | some _, typed => sound _ _ _ typed

mutual
  /-- A metavariable context that answers only what `free` answers forgets to
  the rest-aware schema typing. -/
  theorem ScopedHasType.forget {language : LanguageDef} {metaContext : MetaContext}
      {free : FreeTypeContext}
      (sound : ∀ bound name type, metaContext bound name = some type → free name = some type)
      {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
      (typed : ScopedHasType language metaContext bound pattern type) :
      RestAwareTyping.HasType language free bound pattern type := by
    cases typed with
    | bvar lookup => exact .bvar lookup
    | fvar lookup => exact .fvar (sound _ _ _ lookup)
    | constructor membership shape arguments =>
        exact .constructor membership shape (arguments.forget sound)
    | lambda body => exact .lambda (body.forget sound)
    | multiLambda body => exact .multiLambda (body.forget sound)
    | subst body replacement => exact .subst (body.forget sound) (replacement.forget sound)
    | collection elements rest =>
        exact .collection (elements.forget sound) (rest.forget sound)
    | collectionConstructor membership shape elements rest =>
        exact .collectionConstructor membership shape (elements.forget sound) (rest.forget sound)

  theorem ScopedArgumentsHaveTypes.forget {language : LanguageDef} {metaContext : MetaContext}
      {free : FreeTypeContext}
      (sound : ∀ bound name type, metaContext bound name = some type → free name = some type)
      {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
      (typed : ScopedArgumentsHaveTypes language metaContext bound arguments parameters) :
      RestAwareTyping.ArgumentsHaveTypes language free bound arguments parameters := by
    cases typed with
    | nil => exact .nil
    | cons representation expected argument rest =>
        exact .cons representation expected (argument.forget sound) (rest.forget sound)

  theorem ScopedElementsHaveType.forget {language : LanguageDef} {metaContext : MetaContext}
      {free : FreeTypeContext}
      (sound : ∀ bound name type, metaContext bound name = some type → free name = some type)
      {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr}
      (typed : ScopedElementsHaveType language metaContext bound elements elementType) :
      RestAwareTyping.ElementsHaveType language free bound elements elementType := by
    cases typed with
    | nil => exact .nil _ _
    | cons element rest => exact .cons (element.forget sound) (rest.forget sound)
end

/-! ## The capture context -/

/-- The metavariable context of a rule's left side: a variable is captured
exactly under the binders of its scope, so the scope is the capture context. -/
def captureContext (scope : BinderScope) (typeContext : List (String × TypeExpr)) :
    MetaContext :=
  fun bound name => if bound = scope name then FreeTypeContext.ofList typeContext name else none

theorem captureContext_eq_some {scope : BinderScope} {typeContext : List (String × TypeExpr)}
    {bound : List TypeExpr} {name : String} {type : TypeExpr}
    (lookup : captureContext scope typeContext bound name = some type) :
    bound = scope name ∧ FreeTypeContext.ofList typeContext name = some type := by
  simp only [captureContext] at lookup
  split at lookup
  · exact ⟨‹_›, lookup⟩
  · cases lookup

theorem captureContext_sound {scope : BinderScope} {typeContext : List (String × TypeExpr)} :
    ∀ bound name type, captureContext scope typeContext bound name = some type →
      FreeTypeContext.ofList typeContext name = some type :=
  fun _ _ _ lookup => (captureContext_eq_some lookup).2

/-! ## The weakening context -/

/-- **The metavariable context of an equation**: a variable is answered under
every binder context that extends its scope.  A second-order variable matched
under the binders of its scope may be used under more binders, its value
weakened across the binders added above it; so either side of an equation may
use a variable outside or under binders the other side does not hold above it.
Both sides of an equation are typed in this one context, whichever side is
matched. -/
def weakeningContext (scope : BinderScope) (typeContext : List (String × TypeExpr)) :
    MetaContext :=
  fun bound name =>
    if (scope name).isSuffixOf bound then FreeTypeContext.ofList typeContext name else none

theorem weakeningContext_eq_some {scope : BinderScope} {typeContext : List (String × TypeExpr)}
    {bound : List TypeExpr} {name : String} {type : TypeExpr}
    (lookup : weakeningContext scope typeContext bound name = some type) :
    scope name <:+ bound ∧ FreeTypeContext.ofList typeContext name = some type := by
  simp only [weakeningContext] at lookup
  split at lookup
  · exact ⟨List.isSuffixOf_iff_suffix.mp ‹_›, lookup⟩
  · cases lookup

theorem weakeningContext_sound {scope : BinderScope} {typeContext : List (String × TypeExpr)} :
    ∀ bound name type, weakeningContext scope typeContext bound name = some type →
      FreeTypeContext.ofList typeContext name = some type :=
  fun _ _ _ lookup => (weakeningContext_eq_some lookup).2

/-- A capture is a use without added binders. -/
theorem weakeningContext_of_captureContext {scope : BinderScope}
    {typeContext : List (String × TypeExpr)} :
    ∀ bound name type, captureContext scope typeContext bound name = some type →
      weakeningContext scope typeContext bound name = some type := by
  intro bound name type lookup
  obtain ⟨rfl, declared⟩ := captureContext_eq_some lookup
  simp [weakeningContext, declared]

theorem ScopedRestHasType.mono {first second : MetaContext}
    (larger : ∀ bound name type, first bound name = some type → second bound name = some type)
    {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr} :
    ∀ {rest : Option String}, ScopedRestHasType first bound kind elementType rest →
      ScopedRestHasType second bound kind elementType rest
  | none, _ => trivial
  | some _, typed => larger _ _ _ typed

mutual
  /-- **A schema typing survives a larger metavariable context.** -/
  theorem ScopedHasType.mono {language : LanguageDef} {first second : MetaContext}
      (larger : ∀ bound name type, first bound name = some type → second bound name = some type)
      {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
      (typed : ScopedHasType language first bound pattern type) :
      ScopedHasType language second bound pattern type := by
    cases typed with
    | bvar lookup => exact .bvar lookup
    | fvar lookup => exact .fvar (larger _ _ _ lookup)
    | constructor membership shape arguments =>
        exact .constructor membership shape (arguments.mono larger)
    | lambda body => exact .lambda (body.mono larger)
    | multiLambda body => exact .multiLambda (body.mono larger)
    | subst body replacement => exact .subst (body.mono larger) (replacement.mono larger)
    | collection elements rest => exact .collection (elements.mono larger) (rest.mono larger)
    | collectionConstructor membership shape elements rest =>
        exact .collectionConstructor membership shape (elements.mono larger) (rest.mono larger)

  theorem ScopedArgumentsHaveTypes.mono {language : LanguageDef} {first second : MetaContext}
      (larger : ∀ bound name type, first bound name = some type → second bound name = some type)
      {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
      (typed : ScopedArgumentsHaveTypes language first bound arguments parameters) :
      ScopedArgumentsHaveTypes language second bound arguments parameters := by
    cases typed with
    | nil => exact .nil
    | cons representation expected argument rest =>
        exact .cons representation expected (argument.mono larger) (rest.mono larger)

  theorem ScopedElementsHaveType.mono {language : LanguageDef} {first second : MetaContext}
      (larger : ∀ bound name type, first bound name = some type → second bound name = some type)
      {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr}
      (typed : ScopedElementsHaveType language first bound elements elementType) :
      ScopedElementsHaveType language second bound elements elementType := by
    cases typed with
    | nil => exact .nil _ _
    | cons element rest => exact .cons (element.mono larger) (rest.mono larger)
end

/-! ## The scope-correct applier's binder convention -/

/-- Where the scope-correct applier may use the value of `name`.  A variable the
left side `lhs` captures at depth `d` is matched to a body under `d` binders and
lifted, at a use, across the binders the right side adds above it: its scope
has length `d` and is a suffix of the use's binders.  A variable the left side
does not capture is used unshifted, so exactly at its scope. -/
def scopedUse (lhs : Pattern) (scope : BinderScope) (name : String)
    (bound : List TypeExpr) : Bool :=
  match captureDepth name 0 lhs with
  | some depth => (scope name).length == depth && (scope name).isSuffixOf bound
  | none => bound == scope name

/-- The metavariable context of a rule's right side under the scope-correct
applier: the declared type of a variable, at the occurrences its scope
permits. -/
def ruleUseContext (lhs : Pattern) (scope : BinderScope)
    (typeContext : List (String × TypeExpr)) : MetaContext :=
  fun bound name =>
    if scopedUse lhs scope name bound then FreeTypeContext.ofList typeContext name else none

theorem mem_of_ofList_eq_some :
    ∀ {typeContext : List (String × TypeExpr)} {name : String} {type : TypeExpr},
      FreeTypeContext.ofList typeContext name = some type → (name, type) ∈ typeContext
  | [], _, _, lookup => by cases lookup
  | (key, value) :: rest, name, type, lookup => by
      by_cases same : key = name
      · subst key
        simp only [FreeTypeContext.ofList, if_true, Option.some.injEq] at lookup
        subst type
        exact List.mem_cons_self
      · simp only [FreeTypeContext.ofList, same, if_false] at lookup
        exact List.mem_cons_of_mem _ (mem_of_ofList_eq_some lookup)

theorem ruleUseContext_eq_some {lhs : Pattern} {scope : BinderScope}
    {typeContext : List (String × TypeExpr)} {bound : List TypeExpr} {name : String}
    {type : TypeExpr} (lookup : ruleUseContext lhs scope typeContext bound name = some type) :
    scopedUse lhs scope name bound = true ∧ (name, type) ∈ typeContext := by
  simp only [ruleUseContext] at lookup
  split at lookup
  · exact ⟨‹_›, mem_of_ofList_eq_some lookup⟩
  · cases lookup

theorem ruleUseContext_sound {lhs : Pattern} {scope : BinderScope}
    {typeContext : List (String × TypeExpr)} :
    ∀ bound name type, ruleUseContext lhs scope typeContext bound name = some type →
      FreeTypeContext.ofList typeContext name = some type := by
  intro bound name type lookup
  simp only [ruleUseContext] at lookup
  split at lookup
  · exact lookup
  · cases lookup

/-- A captured use: the binders of the use are the inserted binders above the
scope, and the applier's shift is exactly their number. -/
theorem scopedUse_captured {lhs : Pattern} {scope : BinderScope} {name : String}
    {bound : List TypeExpr} {depth : Nat} (captured : captureDepth name 0 lhs = some depth)
    (use : scopedUse lhs scope name bound = true) :
    ∃ inserted, bound = inserted ++ scope name ∧ bound.length - depth = inserted.length := by
  simp only [scopedUse, captured, Bool.and_eq_true, beq_iff_eq,
    List.isSuffixOf_iff_suffix] at use
  obtain ⟨length, inserted, shape⟩ := use
  refine ⟨inserted, shape.symm, ?_⟩
  rw [← shape, List.length_append, length]
  omega

theorem scopedUse_uncaptured {lhs : Pattern} {scope : BinderScope} {name : String}
    {bound : List TypeExpr} (uncaptured : captureDepth name 0 lhs = none)
    (use : scopedUse lhs scope name bound = true) : bound = scope name := by
  simpa only [scopedUse, uncaptured, beq_iff_eq] using use

/-- Every use the scope-correct applier permits extends the variable's scope. -/
theorem weakeningContext_of_ruleUseContext {lhs : Pattern} {scope : BinderScope}
    {typeContext : List (String × TypeExpr)} :
    ∀ bound name type, ruleUseContext lhs scope typeContext bound name = some type →
      weakeningContext scope typeContext bound name = some type := by
  intro bound name type lookup
  have declared := ruleUseContext_sound bound name type lookup
  obtain ⟨use, -⟩ := ruleUseContext_eq_some lookup
  have suffix : scope name <:+ bound := by
    cases captured : captureDepth name 0 lhs with
    | none =>
        rw [scopedUse_uncaptured captured use]
        exact List.suffix_refl _
    | some depth =>
        obtain ⟨inserted, shape, -⟩ := scopedUse_captured captured use
        exact ⟨inserted, shape.symm⟩
  simp [weakeningContext, List.isSuffixOf_iff_suffix.mpr suffix, declared]

/-! ## The variables of an instance

A universal premise checks its body at every element of a collection and passes
on the bindings it was given (`ContextualStep.PremiseAt.forAll`): what the body
binds is bound inside it, once per element, and reaches no instance.  A rule's
premises are typed over its declared variables less its quantified parameters
(`premiseContext`); its instances bind those less the variables that only
quantified bodies bind (`instanceContext`). -/

/-- **The names a premise binds** when it holds, read structurally: the
variables of a step premise's target and of a query's arguments.  A test binds
nothing, and a universal premise passes its bindings on.  It is
`LanguageDef.premiseProducedFvarNames []` (`premiseVariables_eq`), computed by
structural recursion so that the kernel evaluates it on an authored rule. -/
def premiseVariables : Premise → List String
  | .congruence _ target => target.schemaVariables
  | .scopedStep step => step.target.schemaVariables
  | .relationQuery _ arguments => Pattern.schemaVariablesList arguments
  | .freshness _ => []
  | .forAll _ _ _ => []

theorem premiseVariables_eq (premise : Premise) :
    premiseVariables premise = LanguageDef.premiseProducedFvarNames [] premise := by
  have same : Pattern.schemaVariables = Pattern.freeFvarNames := funext Pattern.schemaVariables_eq_freeFvarNames
  have unbound : LanguageDef.patternFvarNames [] = Pattern.freeFvarNames :=
    funext fun pattern => by simp [LanguageDef.patternFvarNames]
  cases premise <;>
    simp [premiseVariables, LanguageDef.premiseProducedFvarNames, unbound, same, Pattern.schemaVariablesList_eq_flatMap]

/-- **The names a premise reads or binds outside its quantified bodies**: the
variables of its patterns and the name its freshness test reads; of a universal
premise, the collection it ranges over. -/
def premiseOuterVariables : Premise → List String
  | .freshness condition => condition.varName :: condition.term.schemaVariables
  | .congruence source target => source.schemaVariables ++ target.schemaVariables
  | .scopedStep step => step.source.schemaVariables ++ step.target.schemaVariables
  | .relationQuery _ arguments => Pattern.schemaVariablesList arguments
  | .forAll collection _ _ => [collection]

/-- **The names quantified bodies bind**: what the body of a universal premise
binds, under every level of quantification. -/
def quantifiedBinds : Premise → List String
  | .forAll _ _ body => premiseVariables body ++ quantifiedBinds body
  | _ => []

/-- **The variables local to quantified bodies**: those a quantified body binds
that neither side holds and no premise reads or binds outside its quantified
bodies.  Each is bound inside its body, once per element, and in no instance. -/
def bodyLocalNames (rule : RewriteRule) : List String :=
  (rule.premises.flatMap quantifiedBinds).filter fun name =>
    !(rule.left.schemaVariables ++ rule.right.schemaVariables ++
      rule.premises.flatMap premiseOuterVariables).contains name

/-- **The variables a rule's premises are typed over**: the declared variables,
less the parameters its universal premises quantify.  A quantified parameter
takes one value per element inside its premise. -/
def premiseContext (rule : RewriteRule) : List (String × TypeExpr) :=
  rule.typeContext.filter fun entry =>
    !(rule.premises.flatMap LanguageDef.premiseForAllParams).contains entry.1

/-- **The variables of a rule's instances**: those its premises are typed over,
less the variables local to quantified bodies (`bodyLocalNames`). -/
def instanceContext (rule : RewriteRule) : List (String × TypeExpr) :=
  (premiseContext rule).filter fun entry => !(bodyLocalNames rule).contains entry.1

/-- **A context filtered by names** answers what the context answers at a kept
name, and nothing elsewhere. -/
theorem ofList_filter {keep : String → Bool} :
    ∀ (context : List (String × TypeExpr)) (name : String),
      FreeTypeContext.ofList (context.filter fun entry => keep entry.1) name =
        if keep name then FreeTypeContext.ofList context name else none
  | [], name => by simp [FreeTypeContext.ofList, FreeTypeContext.empty]
  | (key, value) :: rest, name => by
      have recurse := ofList_filter (keep := keep) rest name
      by_cases kept : keep key = true <;> by_cases same : key = name <;>
        simp_all [FreeTypeContext.ofList]

/-- Filtering a context by names keeps the lookups that remain. -/
theorem ofList_filter_sound {keep : String → Bool} {typeContext : List (String × TypeExpr)}
    {name : String} {type : TypeExpr}
    (lookup : FreeTypeContext.ofList (typeContext.filter fun entry => keep entry.1) name = some type) :
    FreeTypeContext.ofList typeContext name = some type := by
  rw [ofList_filter] at lookup
  split at lookup
  · exact lookup
  · cases lookup

/-- A variable that no universal premise quantifies is a variable the premises
are typed over, at its declared sort. -/
theorem ofList_premiseContext {rule : RewriteRule} {name : String}
    (unquantified : name ∉ rule.premises.flatMap LanguageDef.premiseForAllParams) :
    FreeTypeContext.ofList (premiseContext rule) name = FreeTypeContext.ofList rule.typeContext name := by
  have filtered := ofList_filter (keep := fun candidate =>
    !(rule.premises.flatMap LanguageDef.premiseForAllParams).contains candidate) rule.typeContext name
  rw [if_pos (by simpa using unquantified)] at filtered
  exact filtered

/-- A variable the premises are typed over and not local to a quantified body is
a variable of the instances, at the same sort. -/
theorem ofList_instanceContext {rule : RewriteRule} {name : String}
    (outside : name ∉ bodyLocalNames rule) :
    FreeTypeContext.ofList (instanceContext rule) name =
      FreeTypeContext.ofList (premiseContext rule) name := by
  have filtered := ofList_filter (keep := fun candidate => !(bodyLocalNames rule).contains candidate)
    (premiseContext rule) name
  rw [if_pos (by simpa using outside)] at filtered
  exact filtered

/-- **A variable of a side is not local to a quantified body.** -/
theorem not_mem_bodyLocalNames_of_side {rule : RewriteRule} {name : String}
    (side : name ∈ rule.left.schemaVariables ++ rule.right.schemaVariables) : name ∉ bodyLocalNames rule := by
  intro bodyLocal
  have outside := (List.mem_filter.mp bodyLocal).2
  simp only [Bool.not_eq_true'] at outside
  rw [List.contains_iff_mem.mpr (List.mem_append_left _ side)] at outside
  cases outside

/-- A variable of a side is a variable of the instances at the sort the premises give it. -/
theorem ofList_instanceContext_of_side {rule : RewriteRule} {name : String}
    (side : name ∈ rule.left.schemaVariables ++ rule.right.schemaVariables) :
    FreeTypeContext.ofList (instanceContext rule) name =
      FreeTypeContext.ofList (premiseContext rule) name :=
  ofList_instanceContext (not_mem_bodyLocalNames_of_side side)

theorem premiseContext_sound {rule : RewriteRule} {name : String} {type : TypeExpr}
    (lookup : FreeTypeContext.ofList (premiseContext rule) name = some type) :
    FreeTypeContext.ofList rule.typeContext name = some type :=
  ofList_filter_sound
    (keep := fun candidate => !(rule.premises.flatMap LanguageDef.premiseForAllParams).contains candidate)
    lookup

/-- **The variables of the instances are variables of the premises**, at the
same sorts. -/
theorem instanceContext_premiseContext {rule : RewriteRule} {name : String} {type : TypeExpr}
    (lookup : FreeTypeContext.ofList (instanceContext rule) name = some type) :
    FreeTypeContext.ofList (premiseContext rule) name = some type :=
  ofList_filter_sound (keep := fun candidate => !(bodyLocalNames rule).contains candidate) lookup

theorem instanceContext_sound {rule : RewriteRule} {name : String} {type : TypeExpr}
    (lookup : FreeTypeContext.ofList (instanceContext rule) name = some type) :
    FreeTypeContext.ofList rule.typeContext name = some type :=
  premiseContext_sound (instanceContext_premiseContext lookup)

/-- A capture context answers what the capture context of a context with more
lookups answers. -/
theorem captureContext_mono {scope : BinderScope} {first second : List (String × TypeExpr)}
    (larger : ∀ name type, FreeTypeContext.ofList first name = some type →
      FreeTypeContext.ofList second name = some type) :
    ∀ bound name type, captureContext scope first bound name = some type →
      captureContext scope second bound name = some type := by
  intro bound name type lookup
  obtain ⟨rfl, declared⟩ := captureContext_eq_some lookup
  simp [captureContext, larger _ _ declared]

/-! ## Typings of a rewrite rule -/

/-- **A typing of a rewrite rule** at one type with one binder scope for its
variables, over the variables of its instances: the left side is a schema of
the type with every variable captured exactly in its scope, the right side is a
schema of the type in the metavariable context the scope-correct applier
induces, and the right side carries canonical binder metadata, as object terms
do. -/
structure RuleTyping (language : LanguageDef) (rule : RewriteRule) (scope : BinderScope)
    (type : TypeExpr) : Prop where
  left : ScopedHasType language (captureContext scope (instanceContext rule)) [] rule.left type
  right : ScopedHasType language (ruleUseContext rule.left scope (instanceContext rule)) []
    rule.right type
  canonical : rule.right.hasCanonicalBinderMetadata = true

/-- **A typed rule passes the static check.**  Forgetting the scopes leaves the
rest-aware schema typing of both sides at one type. -/
theorem RuleTyping.rewriteHasType {language : LanguageDef} {rule : RewriteRule}
    {scope : BinderScope} {type : TypeExpr} (typed : RuleTyping language rule scope type) :
    RestAwareTyping.RewriteHasType language rule :=
  ⟨type, typed.left.forget fun bound name type lookup =>
      instanceContext_sound (captureContext_sound bound name type lookup),
    typed.right.forget fun bound name type lookup =>
      instanceContext_sound (ruleUseContext_sound bound name type lookup)⟩

/-- **The left side of a typed rule is typed over the variables of its
premises**, which hold those of its instances. -/
theorem RuleTyping.left_premiseContext {language : LanguageDef} {rule : RewriteRule}
    {scope : BinderScope} {type : TypeExpr} (typed : RuleTyping language rule scope type) :
    ScopedHasType language (captureContext scope (premiseContext rule)) [] rule.left type :=
  typed.left.mono (captureContext_mono fun _ _ => instanceContext_premiseContext)

/-! ## Collection rests -/

mutual
  /-- The names a pattern uses as collection rests, under binders included. -/
  def restNames : Pattern → List String
    | .bvar _ => []
    | .fvar _ => []
    | .apply _ arguments => restNamesList arguments
    | .lambda _ body => restNames body
    | .multiLambda _ _ body => restNames body
    | .subst body replacement => restNames body ++ restNames replacement
    | .collection _ elements rest => restNamesList elements ++ rest.toList

  def restNamesList : List Pattern → List String
    | [] => []
    | pattern :: patterns => restNames pattern ++ restNamesList patterns
end

/-- A rest is a splice: every rest of `pattern` is bound to a collection value,
so its elements can be spliced.  A variable of collection type (a free atom, or
a bound variable of a collection-typed binder) has no spliced form among object
terms, which have no open tails. -/
def RestsSpliced (pattern : Pattern) (bindings : Bindings) : Prop :=
  ∀ name ∈ restNames pattern, ∃ kind elements,
    applyBindings bindings (.fvar name) = .collection kind elements none

mutual
  /-- **A rest of a typed schema is declared at a collection type**, at the
  binders of its occurrence. -/
  theorem ScopedHasType.restDeclared {language : LanguageDef} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        ScopedHasType language metaContext bound pattern type →
        ∀ {name : String}, name ∈ restNames pattern →
          ∃ site kind elementType, metaContext site name = some (.collection kind elementType)
    | _, _, _, .bvar _, _, member => by simp [restNames] at member
    | _, _, _, .fvar _, _, member => by simp [restNames] at member
    | _, _, _, .constructor _ _ arguments, _, member =>
        ScopedArgumentsHaveTypes.restDeclared arguments (by simpa only [restNames] using member)
    | _, _, _, .lambda body, _, member =>
        ScopedHasType.restDeclared body (by simpa only [restNames] using member)
    | _, _, _, .multiLambda body, _, member =>
        ScopedHasType.restDeclared body (by simpa only [restNames] using member)
    | _, _, _, .subst body replacement, _, member => by
        simp only [restNames, List.mem_append] at member
        rcases member with inBody | inReplacement
        · exact ScopedHasType.restDeclared body inBody
        · exact ScopedHasType.restDeclared replacement inReplacement
    | bound, _, _, @ScopedHasType.collection _ _ _ kind _ restName elementType elements rest,
        _, member => by
        simp only [restNames, List.mem_append] at member
        rcases member with inElements | inRest
        · exact ScopedElementsHaveType.restDeclared elements inElements
        · cases restName with
          | none => simp at inRest
          | some other =>
              simp only [Option.toList_some, List.mem_singleton] at inRest
              subst inRest
              exact ⟨bound, kind, elementType, rest⟩
    | bound, _, _, @ScopedHasType.collectionConstructor _ _ _ _ _ kind _ restName elementType _ _
        elements rest, _, member => by
        simp only [restNames, List.mem_append] at member
        rcases member with inElements | inRest
        · exact ScopedElementsHaveType.restDeclared elements inElements
        · cases restName with
          | none => simp at inRest
          | some other =>
              simp only [Option.toList_some, List.mem_singleton] at inRest
              subst inRest
              exact ⟨bound, kind, elementType, rest⟩

  theorem ScopedArgumentsHaveTypes.restDeclared {language : LanguageDef}
      {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ScopedArgumentsHaveTypes language metaContext bound arguments parameters →
        ∀ {name : String}, name ∈ restNamesList arguments →
          ∃ site kind elementType, metaContext site name = some (.collection kind elementType)
    | _, _, _, .nil, _, member => by simp [restNamesList] at member
    | _, _, _, .cons _ _ argument arguments, _, member => by
        simp only [restNamesList, List.mem_append] at member
        rcases member with here | later
        · exact ScopedHasType.restDeclared argument here
        · exact ScopedArgumentsHaveTypes.restDeclared arguments later

  theorem ScopedElementsHaveType.restDeclared {language : LanguageDef}
      {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr},
        ScopedElementsHaveType language metaContext bound elements elementType →
        ∀ {name : String}, name ∈ restNamesList elements →
          ∃ site kind elementType, metaContext site name = some (.collection kind elementType)
    | _, _, _, .nil _ _, _, member => by simp [restNamesList] at member
    | _, _, _, .cons element elements, _, member => by
        simp only [restNamesList, List.mem_append] at member
        rcases member with here | later
        · exact ScopedHasType.restDeclared element here
        · exact ScopedElementsHaveType.restDeclared elements later
end

end Mettapedia.GSLT.LanguageDef.SortedRewriting
