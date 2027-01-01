module

public import Mettapedia.GSLT.LanguageDef.EquationSortInference

/-!
# The sorts of the variables of equations and rewrite rules

An equation and a rewrite rule are both schemas: declared sorts, premises, and two sides at one sort (`Schema`). A
written schema leaves the sorts of its variables to their positions. This module reads them, for equations and rules
alike, with the descent of `EquationSortInference.occurrences`: constructor parameters, binder domains and collection
elements give the sorts below a position, and an explicit substitution, whose domain no position fixes, determines
nothing.

* **Positions.** At a sort, the reading records the occurrences of both sides there, then of each premise in order,
  under the context the positions before it give (`readingContext`): a step premise relates two terms of one sort, so
  both endpoints are read at each sort the roots of its endpoints determine under that context, from the roots whose
  variables it sorts (`stepCandidates`); each argument of a query at the known sort of its relation argument, which
  signatures give (`signatureSorts`, from `SortedRewriting.relationArgTypes?`) or which
  `LanguageSortInference` learns, unless its root determines other sorts, where the argument stands at two sorts
  (`SortInferenceError.relationIllSorted`), and with no known sort at each sort its root determines, as an endpoint
  is (`argumentReading`, `argumentReadings`); the body of a universal premise over a collection the context
  sorts with the parameter at the element sort, its occurrences checked there and kept inside the premise
  (`closeParameter`). A freshness test and a position whose root determines nothing record nothing. Each choice of
  sort for a premise position is one reading (`premiseReadings`, `premisesReadings`).
* **Readings.** A reading keeps the declarations and gives each undeclared variable the sort of its first occurrence
  (`readingContext`). It holds when every occurrence stands at that sort and every variable has a sort
  (`checkReading`); otherwise a variable stands at two sorts (`SortInferenceError.illSorted`) or at no position that
  determines its sort (`SortInferenceError.undetermined`).
* **Inference.** At the candidate sorts of the schema itself, the inferred context is the one context its readings
  give (`inferTypeContext`): different contexts are refused (`SortInferenceError.ambiguous`), with no reading the
  first failure is reported, and with no candidate an undeclared variable is undetermined. An equation is read at the
  sorts the roots of both its sides determine (`EquationSortInference.candidates`, `inferEquationTypeContext`), a
  rewrite rule at the sort the root of its left side determines, the sort of its redexes (`ruleCandidates`,
  `inferRuleTypeContext`).

A typing of a schema (`SchemaTyping`) types both sides at its sort, in metavariable contexts that answer only the
context's sorts, and every premise in one scope over the context. An equation's typing (`EquationTyping`) and a rule's
(`RuleTyping` over the variables of its instances, its premises over the variables they are typed over,
`SortedRewriting.premiseContext`) are typings of their schemas. A variable local to a quantified body is a variable of
the rule's premises and of no instance; the readings sort it at its positions in the body, as any variable.
A typing is read by the reading at its sort when its positions anchor every variable (`Schema.anchored`): a variable
is anchored when it is declared, occurs on a side free of explicit substitutions, or in such a premise position whose
sort the names anchored before it determine, or, for a query argument, whose relation argument's sort is known. For a
valid grammar whose bare collection choice is deterministic, and known relation sorts that the typing's signatures
keep (`KeepsRelations`):

* `schemaReading_typed`: a typing at a sort, with any context that keeps the declarations, is a partial reading there,
  at the typing's sorts;
* `readingsAt_typed`: a typing at a sort, with any context that keeps the declarations, is a reading there, and
  agrees with it on every variable;
* `inferTypeContext_principal`: a typing at a candidate agrees with the inferred context on every variable;
* `inferTypeContext_untyped`: a schema refused as ill-sorted or undetermined has no typing at a candidate.

For equations (`inferEquationTypeContext_principal`, `inferEquationTypeContext_untyped`) and rules
(`inferRuleTypeContext_principal`, `inferRuleTypeContext_sound`, `inferRuleTypeContext_untyped`), the inferred context
types the schema wherever a context that keeps the declarations does, at the same scope and sort, its premises at the
same binders. `mem_ruleCandidates`: when the left side's root is a constructor application, every typing of a rule is
at a candidate.

All definitions recurse structurally, so they evaluate by `decide` and `rfl` on concrete presentations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaSortInference

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope EquationTyping)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (rootSorts candidates Occurrence occurrences
  argumentOccurrences elementOccurrences constructorRule?_eq collectionSort?_collection collectionSort?_eq
  rootSorts_complete occurrences_recorded occurrences_names scopedHasType_congr
  SortInferenceError RelationArgument firstSort ofList_append sideVariables mem_sideVariables equationTyping_congr)

/-! ## Schemas -/

/-- **What sort inference reads of an equation or a rewrite rule**: its declared sorts, its premises and its two
sides. -/
structure Schema where
  typeContext : List (String × TypeExpr)
  premises : List Premise
  left : Pattern
  right : Pattern

/-- An equation as a schema. -/
def Schema.ofEquation (equation : Equation) : Schema :=
  ⟨equation.typeContext, equation.premises, equation.left, equation.right⟩

/-- A rewrite rule as a schema. -/
def Schema.ofRule (rule : RewriteRule) : Schema :=
  ⟨rule.typeContext, rule.premises, rule.left, rule.right⟩

/-- **The variables a premise's typing sorts**: those of a step premise's endpoints and of a query's arguments, and the
collection of a universal premise with the variables of its body other than its parameter, which the premise binds.
A freshness premise is a test and sorts nothing. -/
def premiseTypedVariables : Premise → List String
  | .freshness _ => []
  | .congruence source target => source.freeFvarNames ++ target.freeFvarNames
  | .scopedStep step => step.source.freeFvarNames ++ step.target.freeFvarNames
  | .relationQuery _ arguments => Pattern.freeFvarNamesList arguments
  | .forAll collection parameter body =>
      collection :: (premiseTypedVariables body).filter fun name => name != parameter

/-- **The variables of a schema**, each once, in order: those of its sides, then those its premises sort. -/
def Schema.variables (schema : Schema) : List String :=
  (schema.left.freeFvarNames ++ schema.right.freeFvarNames ++
    schema.premises.flatMap premiseTypedVariables).eraseDups

/-- **The context occurrences give a schema**: its declarations, then each undeclared variable at the sort of its first
occurrence. -/
def readingContext (schema : Schema) (found : List Occurrence) : List (String × TypeExpr) :=
  schema.typeContext ++ FreeTypeContext.entriesOn (fun name =>
      if (FreeTypeContext.ofList schema.typeContext name).isSome then none else firstSort found name)
    schema.variables

/-! ## The positions of premises -/

/-- The occurrences of two patterns at one sort. -/
def pairOccurrences (language : LanguageDef.Source) (first second : Pattern) (type : TypeExpr) : List Occurrence :=
  occurrences language [] type first ++ occurrences language [] type second

/-- **The variables a root's sorts read** (`EquationSortInference.rootSorts`): none for a constructor application,
the variable itself, a collection's rest, or else the root variables of its first element; `none` for a root that
determines no sort. -/
def rootVariables : Pattern → Option (List String)
  | .apply _ _ => some []
  | .fvar name => some [name]
  | .collection _ elements rest =>
      match rest, elements with
      | some name, _ => some [name]
      | none, element :: _ => rootVariables element
      | none, [] => none
  | _ => none

/-- Whether a context sorts every variable a root reads. -/
def rootSorted (context : List (String × TypeExpr)) (pattern : Pattern) : Bool :=
  match rootVariables pattern with
  | some names => names.all fun name => (FreeTypeContext.ofList context name).isSome
  | none => false

/-- The sorts a root determines under a context, when the context sorts every variable it reads. -/
def rootCandidates (language : LanguageDef.Source) (context : List (String × TypeExpr)) (pattern : Pattern) :
    List TypeExpr :=
  if rootSorted context pattern then (rootSorts language context pattern).getD [] else []

/-- **The candidate sorts of a step premise** under a context: those the roots of its endpoints determine there. -/
def stepCandidates (language : LanguageDef.Source) (context : List (String × TypeExpr)) (source target : Pattern) :
    List TypeExpr :=
  (rootCandidates language context source ++ rootCandidates language context target).eraseDups

/-- The readings of a step premise under a context: both endpoints at each candidate sort, and nothing recorded when
no root determines one. -/
def stepReadings (language : LanguageDef.Source) (context : List (String × TypeExpr)) (source target : Pattern) :
    List (Except SortInferenceError (List Occurrence)) :=
  match stepCandidates language context source target with
  | [] => [.ok []]
  | type :: types => (type :: types).map fun sort => .ok (pairOccurrences language source target sort)

/-! ## The sorts of relation arguments -/

/-- **The sorts signatures give relation arguments**: those of a relation's one signature at its arity. -/
def signatureSorts (signatures : List LogicRelationDecl) (argument : RelationArgument) : Option TypeExpr :=
  (relationArgTypes? signatures argument.relation argument.arity).bind (·[argument.index]?)

/-- **Relation sorts that signatures keep**: every sort known of a relation argument is the one the signatures give
it. -/
def KeepsRelations (relationSorts : RelationArgument → Option TypeExpr) (signatures : List LogicRelationDecl) : Prop :=
  ∀ argument sort, relationSorts argument = some sort → signatureSorts signatures argument = some sort

/-- **The readings of one argument of a query** under a context: at its known sort, unless its root determines sorts
other than it, where the argument stands at two sorts; with no known sort, at each sort its root determines, and
nothing recorded when its root determines none, as an endpoint of a step premise is. -/
def argumentReading (language : LanguageDef.Source) (context : List (String × TypeExpr)) (argument : RelationArgument)
    (known : Option TypeExpr) (pattern : Pattern) : List (Except SortInferenceError (List Occurrence)) :=
  match known, (rootCandidates language context pattern).eraseDups with
  | some sort, [] => [.ok (occurrences language [] sort pattern)]
  | some sort, first :: others =>
      if sort ∈ first :: others then [.ok (occurrences language [] sort pattern)]
      else [.error (.relationIllSorted argument sort first)]
  | none, [] => [.ok []]
  | none, first :: others => (first :: others).map fun sort => .ok (occurrences language [] sort pattern)

/-- **The readings of a query's arguments** from the one at `index` on, all under one context, each argument read at
its relation argument's sort (`argumentReading`). -/
def argumentReadings (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr)
    (context : List (String × TypeExpr)) (relation : String) (arity : Nat) :
    Nat → List Pattern → List (Except SortInferenceError (List Occurrence))
  | _, [] => [.ok []]
  | index, pattern :: patterns =>
      (argumentReading language context ⟨relation, arity, index⟩ (relationSorts ⟨relation, arity, index⟩)
          pattern).flatMap fun
        | .ok found => (argumentReadings language relationSorts context relation arity (index + 1) patterns).map
            fun later => later.map (found ++ ·)
        | .error reason => [.error reason]

/-- **The occurrences of a universal premise's body, seen outside it**: those of its parameter stand at the element
sort and stay inside. -/
def closeParameter (parameter : String) (element : TypeExpr) (found : List Occurrence) :
    Except SortInferenceError (List Occurrence) :=
  match found.find? fun occurrence => occurrence.name == parameter && occurrence.sort != element with
  | some occurrence => .error (.illSorted parameter element occurrence.sort)
  | none => .ok (found.filter fun occurrence => occurrence.name != parameter)

/-- **The readings of a premise** under a context and the known sorts of relation arguments, one for each sort its
positions may be read at: a step premise at each candidate sort of its endpoints; a query with each argument at its
relation argument's sort, or at the sorts its root determines when that sort is not known (`argumentReadings`); a
universal premise over a collection the context sorts with its body read with the parameter at the element sort. A
freshness test and a universal premise over a collection the context does not sort record nothing. -/
def premiseReadings (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) :
    List (String × TypeExpr) → Premise → List (Except SortInferenceError (List Occurrence))
  | _, .freshness _ => [.ok []]
  | context, .congruence source target => stepReadings language context source target
  | context, .scopedStep step => stepReadings language context step.source step.target
  | context, .relationQuery relation arguments =>
      argumentReadings language relationSorts context relation arguments.length 0 arguments
  | context, .forAll collection parameter body =>
      match FreeTypeContext.ofList context collection with
      | some (.collection _ element) =>
          (premiseReadings language relationSorts ((parameter, element) :: context) body).map fun attempt =>
            attempt.bind (closeParameter parameter element)
      | _ => [.ok []]

/-- **The readings of a schema's premises in order**, after the occurrences `found`: each premise is read under the
context the occurrences before it give. -/
def premisesReadings (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema) :
    List Occurrence → List Premise → List (Except SortInferenceError (List Occurrence))
  | found, [] => [.ok found]
  | found, premise :: premises =>
      (premiseReadings language relationSorts (readingContext schema found) premise).flatMap fun
        | .ok more => premisesReadings language relationSorts schema (found ++ more) premises
        | .error reason => [.error reason]

/-! ## Readings and inference -/

/-- **A reading, checked**: it holds when every occurrence stands at the sort its context gives its variable, and every
variable of the schema has a sort. -/
def checkReading (schema : Schema) (found : List Occurrence) :
    Except SortInferenceError (List (String × TypeExpr)) :=
  match found.find? fun occurrence =>
      FreeTypeContext.ofList (readingContext schema found) occurrence.name != some occurrence.sort with
  | some occurrence =>
      match FreeTypeContext.ofList (readingContext schema found) occurrence.name with
      | some first => .error (.illSorted occurrence.name first occurrence.sort)
      | none => .error (.undetermined occurrence.name)
  | none =>
      match schema.variables.find? fun name =>
          (FreeTypeContext.ofList (readingContext schema found) name).isNone with
      | some name => .error (.undetermined name)
      | none => .ok (readingContext schema found)

/-- **The readings of a schema at a sort**: both sides there, then its premises in order, each reading checked. -/
def readingsAt (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema)
    (type : TypeExpr) : List (Except SortInferenceError (List (String × TypeExpr))) :=
  (premisesReadings language relationSorts schema (pairOccurrences language schema.left schema.right type)
    schema.premises).map fun attempt => attempt.bind (checkReading schema)

/-- The readings of a schema at its candidate sorts, in order. -/
def attempts (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema)
    (candidates : List TypeExpr) : List (Except SortInferenceError (List (String × TypeExpr))) :=
  candidates.flatMap (readingsAt language relationSorts schema)

/-- The contexts of the readings that hold at a schema's candidate sorts, in order. -/
def readings (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema)
    (candidates : List TypeExpr) : List (List (String × TypeExpr)) :=
  (attempts language relationSorts schema candidates).filterMap Except.toOption

/-- **The sorts of a schema's variables**, inferred from their positions at the schema's candidate sorts, under the
known sorts of relation arguments: the one context its readings give. Different contexts are refused; with no
reading, the first failure is reported; with no candidate, the declarations stand when they cover every variable. -/
def inferTypeContext (language : LanguageDef.Source) (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema)
    (candidates : List TypeExpr) : Except SortInferenceError (List (String × TypeExpr)) :=
  match readings language relationSorts schema candidates with
  | reading :: others =>
      match others.find? (· != reading) with
      | some other => .error (.ambiguous reading other)
      | none => .ok reading
  | [] =>
      match attempts language relationSorts schema candidates with
      | attempt :: _ => attempt
      | [] =>
          match schema.variables.find? fun name => (FreeTypeContext.ofList schema.typeContext name).isNone with
          | some name => .error (.undetermined name)
          | none => .ok schema.typeContext

/-- **The sorts of an equation's variables**: inferred at the sorts the roots of its two sides determine, its
queries read at the signatures' argument sorts. -/
def inferEquationTypeContext (language : LanguageDef.Source) (signatures : List LogicRelationDecl) (equation : Equation) :
    Except SortInferenceError (List (String × TypeExpr)) :=
  inferTypeContext language (signatureSorts signatures) (Schema.ofEquation equation) (candidates language equation)

/-- **The candidate sorts of a rewrite rule**: those the root of its left side determines, the sort of its redexes. -/
def ruleCandidates (language : LanguageDef.Source) (rule : RewriteRule) : List TypeExpr :=
  ((rootSorts language rule.typeContext rule.left).getD []).eraseDups

/-- **The sorts of a rewrite rule's variables**: inferred at the sort the root of its left side determines, its
queries read at the signatures' argument sorts. -/
def inferRuleTypeContext (language : LanguageDef.Source) (signatures : List LogicRelationDecl) (rule : RewriteRule) :
    Except SortInferenceError (List (String × TypeExpr)) :=
  inferTypeContext language (signatureSorts signatures) (Schema.ofRule rule) (ruleCandidates language rule)

/-! ## Anchored variables -/

/-- The variables of a pattern that its positions are sure to record: all of them when it holds no explicit
substitution, none otherwise. -/
def plainVariables (pattern : Pattern) : List String :=
  if noExplicitSubst pattern then pattern.freeFvarNames else []

/-- Whether every variable a root reads is among the known names. -/
def rootKnown (known : List String) (pattern : Pattern) : Bool :=
  match rootVariables pattern with
  | some names => names.all (· ∈ known)
  | none => false

/-- The variables a query's arguments anchor from the one at `index` on, given the names anchored before them: those of
each argument whose relation argument's sort is known or whose root reads only known names. -/
def argumentAnchors (relationSorts : RelationArgument → Option TypeExpr) (known : List String) (relation : String)
    (arity : Nat) : Nat → List Pattern → List String
  | _, [] => []
  | index, pattern :: patterns =>
      (if (relationSorts ⟨relation, arity, index⟩).isSome || rootKnown known pattern then plainVariables pattern
        else []) ++ argumentAnchors relationSorts known relation arity (index + 1) patterns

/-- **The variables a premise's positions anchor**, given the names anchored before it: both endpoints of a step
premise one of whose roots reads only known names, the arguments of a query whose sort is known or whose root reads
only known names, and the body of a universal premise over a known collection, its parameter known inside. Only
patterns free of explicit substitutions anchor. -/
def premiseAnchors (relationSorts : RelationArgument → Option TypeExpr) : List String → Premise → List String
  | _, .freshness _ => []
  | known, .congruence source target =>
      if rootKnown known source || rootKnown known target then plainVariables source ++ plainVariables target
      else []
  | known, .scopedStep step =>
      if rootKnown known step.source || rootKnown known step.target then
        plainVariables step.source ++ plainVariables step.target
      else []
  | known, .relationQuery relation arguments =>
      argumentAnchors relationSorts known relation arguments.length 0 arguments
  | known, .forAll collection parameter body =>
      if collection ∈ known then
        (premiseAnchors relationSorts (parameter :: known) body).filter fun name => name != parameter
      else []

/-- The names anchored after a list of premises, from the names anchored before them. -/
def premisesAnchors (relationSorts : RelationArgument → Option TypeExpr) : List String → List Premise → List String
  | known, [] => known
  | known, premise :: premises =>
      premisesAnchors relationSorts (known ++ premiseAnchors relationSorts known premise) premises

/-- **The anchored variables of a schema**: its declared variables, those of its sides free of explicit
substitutions, and those its premises anchor in order. -/
def Schema.anchored (relationSorts : RelationArgument → Option TypeExpr) (schema : Schema) : List String :=
  premisesAnchors relationSorts
    (schema.typeContext.map Prod.fst ++ plainVariables schema.left ++ plainVariables schema.right) schema.premises

/-! ## Typings of schemas -/

/-- A metavariable context answers only the sorts a context gives. -/
def Answers (metaContext : MetaContext) (context : List (String × TypeExpr)) : Prop :=
  ∀ bound name sort, metaContext bound name = some sort → FreeTypeContext.ofList context name = some sort

/-- **A typing of a schema at a sort** over a context: each side is typed at the sort in a metavariable context that
answers only the context's sorts, and every premise is typed in one scope over the context. -/
structure SchemaTyping (language : LanguageDef.Source) (signatures : List LogicRelationDecl) (schema : Schema)
    (context : List (String × TypeExpr)) (type : TypeExpr) : Prop where
  left : ∃ metaContext, Answers metaContext context ∧ ScopedHasType language metaContext [] schema.left type
  right : ∃ metaContext, Answers metaContext context ∧ ScopedHasType language metaContext [] schema.right type
  premises : ∃ scope, ∀ premise ∈ schema.premises, ∃ binders,
    PremiseTyping language signatures scope context binders premise

/-- Every occurrence stands at the sort a context gives its variable. -/
def Sorted (context : List (String × TypeExpr)) (found : List Occurrence) : Prop :=
  ∀ occurrence ∈ found, FreeTypeContext.ofList context occurrence.name = some occurrence.sort

theorem Sorted.append {context : List (String × TypeExpr)} {first second : List Occurrence}
    (left : Sorted context first) (right : Sorted context second) : Sorted context (first ++ second) :=
  fun occurrence member => (List.mem_append.mp member).elim (left occurrence) (right occurrence)

/-! ## The descent at another binder context -/

/-- An occurrence under further binders, outside those above it. -/
def underBinders (outer : List TypeExpr) (occurrence : Occurrence) : Occurrence :=
  { occurrence with binders := occurrence.binders ++ outer }

mutual
  /-- **The descent under further binders** records the same occurrences, each under them. -/
  theorem occurrences_append (language : LanguageDef.Source) (outer : List TypeExpr) :
      ∀ (pattern : Pattern) (bound : List TypeExpr) (expected : TypeExpr),
        occurrences language (bound ++ outer) expected pattern =
          (occurrences language bound expected pattern).map (underBinders outer)
    | .bvar _, _, _ => by simp [occurrences]
    | .fvar _, _, _ => by simp [occurrences, underBinders]
    | .apply label arguments, bound, _ => by
        simp only [occurrences]
        split
        · exact argumentOccurrences_append language outer arguments _ bound
        · rfl
    | .lambda _ body, bound, expected => by
        simp only [occurrences]
        split
        · exact occurrences_append language outer body (_ :: bound) _
        · rfl
    | .multiLambda _ _ body, bound, expected => by
        simp only [occurrences]
        split
        · rw [← List.append_assoc]
          exact occurrences_append language outer body _ _
        · rfl
    | .subst _ _, _, _ => by simp [occurrences]
    | .collection _ elements rest, bound, _ => by
        simp only [occurrences]
        split
        · rw [elementOccurrences_append language outer elements bound, List.map_append, List.map_map]
          rfl
        · rfl

  theorem argumentOccurrences_append (language : LanguageDef.Source) (outer : List TypeExpr) :
      ∀ (arguments : List Pattern) (parameters : List TermParam) (bound : List TypeExpr),
        argumentOccurrences language (bound ++ outer) arguments parameters =
          (argumentOccurrences language bound arguments parameters).map (underBinders outer)
    | [], _, _ => by simp [argumentOccurrences]
    | _ :: _, [], _ => by simp [argumentOccurrences]
    | argument :: arguments, parameter :: parameters, bound => by
        simp only [argumentOccurrences, List.map_append,
          argumentOccurrences_append language outer arguments parameters bound]
        cases parameterType? parameter with
        | none => rfl
        | some expected => simp only [occurrences_append language outer argument bound expected]

  theorem elementOccurrences_append (language : LanguageDef.Source) (outer : List TypeExpr) :
      ∀ (elements : List Pattern) (bound : List TypeExpr) (element : TypeExpr),
        elementOccurrences language (bound ++ outer) element elements =
          (elementOccurrences language bound element elements).map (underBinders outer)
    | [], _, _ => by simp [elementOccurrences]
    | first :: others, bound, element => by
        simp only [elementOccurrences, List.map_append, occurrences_append language outer first bound element,
          elementOccurrences_append language outer others bound element]
end

section Descent

variable {language : LanguageDef.Source} {metaContext : MetaContext}

mutual
  /-- **The descent of a typed schema records only what the typing's context answers**, explicit substitutions
  included, whose occurrences it does not record. -/
  theorem occurrences_sound (valid : language.validate = []) (choice : CollectionChoiceDeterministic language) :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        ScopedHasType language metaContext bound pattern type →
        ∀ occurrence ∈ occurrences language bound type pattern,
          metaContext occurrence.binders occurrence.name = some occurrence.sort
    | _, _, _, .bvar _ => by simp [occurrences]
    | _, .fvar _, _, .fvar lookup => by
        intro occurrence member
        simp only [occurrences, List.mem_singleton] at member
        subst member
        exact lookup
    | _, _, _, .constructor member _ arguments => by
        simp only [occurrences, constructorRule?_eq valid member]
        exact argumentOccurrences_sound valid choice arguments
    | _, _, _, .lambda body => by
        simpa only [occurrences] using occurrences_sound valid choice body
    | _, _, _, .multiLambda body => by
        simpa only [occurrences] using occurrences_sound valid choice body
    | _, _, _, .subst _ _ => by simp [occurrences]
    | bound, _, _, @ScopedHasType.collection _ _ _ kind _ rest _ elements restTyped => by
        simp only [occurrences, collectionSort?_collection]
        intro occurrence member
        rcases List.mem_append.mp member with inElements | inRest
        · exact elementOccurrences_sound valid choice elements occurrence inElements
        · cases rest with
          | none => simp at inRest
          | some name =>
              simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
              subst inRest
              exact restTyped
    | bound, _, _, @ScopedHasType.collectionConstructor _ _ _ rule _ kind _ rest _ member shape elements
        restTyped => by
        simp only [occurrences, collectionSort?_eq choice member shape]
        intro occurrence inside
        rcases List.mem_append.mp inside with inElements | inRest
        · exact elementOccurrences_sound valid choice elements occurrence inElements
        · cases rest with
          | none => simp at inRest
          | some name =>
              simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
              subst inRest
              exact restTyped

  theorem argumentOccurrences_sound (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ScopedArgumentsHaveTypes language metaContext bound arguments parameters →
        ∀ occurrence ∈ argumentOccurrences language bound arguments parameters,
          metaContext occurrence.binders occurrence.name = some occurrence.sort
    | _, _, _, .nil => by simp [argumentOccurrences]
    | _, _, _, .cons _ expected argument arguments => by
        intro occurrence member
        simp only [argumentOccurrences, expected, List.mem_append] at member
        rcases member with here | later
        · exact occurrences_sound valid choice argument occurrence here
        · exact argumentOccurrences_sound valid choice arguments occurrence later

  theorem elementOccurrences_sound (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {element : TypeExpr},
        ScopedElementsHaveType language metaContext bound elements element →
        ∀ occurrence ∈ elementOccurrences language bound element elements,
          metaContext occurrence.binders occurrence.name = some occurrence.sort
    | _, _, _, .nil _ _ => by simp [elementOccurrences]
    | _, _, _, .cons first others => by
        intro occurrence member
        simp only [elementOccurrences, List.mem_append] at member
        rcases member with here | later
        · exact occurrences_sound valid choice first occurrence here
        · exact elementOccurrences_sound valid choice others occurrence later
end

/-- **The descent from the root of a typed pattern**, under no binders, records the typing's sorts, and every variable
of the pattern when it holds no explicit substitution, whatever binders the typing reads it under. -/
theorem occurrences_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {context : List (String × TypeExpr)} (answers : Answers metaContext context) {bound : List TypeExpr}
    {pattern : Pattern} {type : TypeExpr} (typed : ScopedHasType language metaContext bound pattern type) :
    Sorted context (occurrences language [] type pattern) ∧
      ∀ name ∈ plainVariables pattern, ∃ occurrence ∈ occurrences language [] type pattern,
        occurrence.name = name := by
  have shifted : occurrences language bound type pattern =
      (occurrences language [] type pattern).map (underBinders bound) :=
    occurrences_append language bound pattern [] type
  refine ⟨fun occurrence member => ?_, fun name member => ?_⟩
  · have recorded : underBinders bound occurrence ∈ occurrences language bound type pattern := by
      rw [shifted]
      exact List.mem_map_of_mem member
    exact answers _ _ _ (occurrences_sound valid choice typed (underBinders bound occurrence) recorded)
  · unfold plainVariables at member
    split at member
    · rename_i plain
      obtain ⟨recorded, inside, named⟩ := (occurrences_recorded valid choice typed plain).2 name member
      rw [shifted] at inside
      obtain ⟨occurrence, found, rfl⟩ := List.mem_map.mp inside
      exact ⟨occurrence, found, named⟩
    · cases member

end Descent

/-! ## Roots -/

theorem rootVariables_subset :
    ∀ (pattern : Pattern) {names : List String}, rootVariables pattern = some names →
      ∀ name ∈ names, name ∈ pattern.freeFvarNames := by
  intro pattern
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ found; simp [rootVariables] at found
  | hfvar name =>
      intro names found
      simp only [rootVariables, Option.some.injEq] at found
      subst found
      simp [Pattern.freeFvarNames]
  | happly _ _ _ =>
      intro names found
      simp only [rootVariables, Option.some.injEq] at found
      subst found
      simp
  | hlambda _ _ _ => intro _ found; simp [rootVariables] at found
  | hmultiLambda _ _ _ _ => intro _ found; simp [rootVariables] at found
  | hsubst _ _ _ _ => intro _ found; simp [rootVariables] at found
  | hcollection kind elements rest recurse =>
      intro names found name member
      rw [rootVariables.eq_def] at found
      simp only [Pattern.freeFvarNames, List.mem_append]
      cases rest with
      | some rest =>
          simp only [Option.some.injEq] at found
          subst found
          simp only [List.mem_singleton] at member
          subst member
          simp
      | none =>
          cases elements with
          | nil => simp at found
          | cons element others =>
              refine .inl ?_
              simp only [Pattern.freeFvarNamesList, List.mem_append]
              exact .inl (recurse element List.mem_cons_self found name member)

/-- **A root's sorts read only its root variables.** -/
theorem rootSorts_congr {language : LanguageDef.Source} {first second : List (String × TypeExpr)} :
    ∀ (pattern : Pattern) {names : List String}, rootVariables pattern = some names →
      (∀ name ∈ names, FreeTypeContext.ofList first name = FreeTypeContext.ofList second name) →
      rootSorts language first pattern = rootSorts language second pattern := by
  intro pattern
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ found; simp [rootVariables] at found
  | hfvar name =>
      intro names found agree
      simp only [rootVariables, Option.some.injEq] at found
      subst found
      simp [rootSorts, agree name (List.mem_singleton_self _)]
  | happly _ _ _ => intro _ _ _; rfl
  | hlambda _ _ _ => intro _ found; simp [rootVariables] at found
  | hmultiLambda _ _ _ _ => intro _ found; simp [rootVariables] at found
  | hsubst _ _ _ _ => intro _ found; simp [rootVariables] at found
  | hcollection kind elements rest recurse =>
      intro names found agree
      rw [rootVariables.eq_def] at found
      rw [rootSorts.eq_def, rootSorts.eq_def]
      cases rest with
      | some rest =>
          simp only [Option.some.injEq] at found
          subst found
          simp only [agree rest (List.mem_singleton_self _)]
      | none =>
          cases elements with
          | nil => simp at found
          | cons element others =>
              simp only
              rw [recurse element List.mem_cons_self found agree]

/-- A root that reads variables determines sorts. -/
theorem rootSorts_isSome {language : LanguageDef.Source} {context : List (String × TypeExpr)} :
    ∀ (pattern : Pattern) {names : List String}, rootVariables pattern = some names →
      (rootSorts language context pattern).isSome = true := by
  intro pattern
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ found; simp [rootVariables] at found
  | hfvar _ => intro _ _; rfl
  | happly _ _ _ => intro _ _; rfl
  | hlambda _ _ _ => intro _ found; simp [rootVariables] at found
  | hmultiLambda _ _ _ _ => intro _ found; simp [rootVariables] at found
  | hsubst _ _ _ _ => intro _ found; simp [rootVariables] at found
  | hcollection kind elements rest recurse =>
      intro names found
      rw [rootVariables.eq_def] at found
      rw [rootSorts.eq_def]
      cases rest with
      | some rest => rfl
      | none =>
          cases elements with
          | nil => simp at found
          | cons element others =>
              simp only [Option.isSome_map]
              exact recurse element List.mem_cons_self found

/-- **A typed root that a context sorts determines the typing's sort there**, when the context agrees with the
typing's on the pattern's variables. -/
theorem mem_rootSorts {language : LanguageDef.Source} {metaContext : MetaContext}
    {context reading : List (String × TypeExpr)} (answers : Answers metaContext context) {bound : List TypeExpr}
    {pattern : Pattern} {type : TypeExpr} (typed : ScopedHasType language metaContext bound pattern type)
    (sorted : rootSorted reading pattern = true)
    (agree : ∀ name ∈ pattern.freeFvarNames, ∀ sort,
      FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort) :
    type ∈ (rootSorts language reading pattern).getD [] := by
  unfold rootSorted at sorted
  split at sorted
  · rename_i names found
    have same : rootSorts language reading pattern = rootSorts language context pattern := by
      refine rootSorts_congr pattern found fun name member => ?_
      have present := List.all_eq_true.mp sorted name member
      obtain ⟨sort, lookup⟩ := Option.isSome_iff_exists.mp present
      rw [lookup, agree name (rootVariables_subset pattern found name member) sort lookup]
    obtain ⟨sorts, computed⟩ := Option.isSome_iff_exists.mp
      (rootSorts_isSome (language := language) (context := context) pattern found)
    rw [same, computed, Option.getD_some]
    exact rootSorts_complete answers pattern typed computed
  · cases sorted

/-- **A typed root that a context sorts has the typing's sort among its candidates**, when the context agrees with
the typing's on the pattern's variables. -/
theorem mem_rootCandidates {language : LanguageDef.Source} {metaContext : MetaContext}
    {context reading : List (String × TypeExpr)} (answers : Answers metaContext context) {bound : List TypeExpr}
    {pattern : Pattern} {type : TypeExpr} (typed : ScopedHasType language metaContext bound pattern type)
    (sorted : rootSorted reading pattern = true)
    (agree : ∀ name ∈ pattern.freeFvarNames, ∀ sort,
      FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort) :
    type ∈ rootCandidates language reading pattern := by
  unfold rootCandidates
  rw [ite_eq_left sorted]
  exact mem_rootSorts answers typed sorted agree

/-- A root with a candidate sort is sorted. -/
theorem rootSorted_of_rootCandidates {language : LanguageDef.Source} {reading : List (String × TypeExpr)}
    {pattern : Pattern} (nonempty : rootCandidates language reading pattern ≠ []) :
    rootSorted reading pattern = true := by
  unfold rootCandidates at nonempty
  cases sorted : rootSorted reading pattern with
  | true => rfl
  | false => simp [sorted] at nonempty

/-- **A typed step premise is read at its sort** when the context sorts one of its roots. -/
theorem mem_stepCandidates {language : LanguageDef.Source} {first second : MetaContext}
    {context reading : List (String × TypeExpr)} (firstAnswers : Answers first context)
    (secondAnswers : Answers second context) {bound : List TypeExpr} {source target : Pattern} {type : TypeExpr}
    (sourceTyped : ScopedHasType language first bound source type)
    (targetTyped : ScopedHasType language second bound target type)
    (agree : ∀ name ∈ source.freeFvarNames ++ target.freeFvarNames, ∀ sort,
      FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort)
    (sorted : rootSorted reading source = true ∨ rootSorted reading target = true) :
    type ∈ stepCandidates language reading source target := by
  unfold stepCandidates rootCandidates
  rw [List.mem_eraseDups]
  rcases sorted with sourceSorted | targetSorted
  · refine List.mem_append_left _ ?_
    rw [ite_eq_left sourceSorted]
    exact mem_rootSorts firstAnswers sourceTyped sourceSorted fun name member =>
      agree name (List.mem_append_left _ member)
  · refine List.mem_append_right _ ?_
    rw [ite_eq_left targetSorted]
    exact mem_rootSorts secondAnswers targetTyped targetSorted fun name member =>
      agree name (List.mem_append_right _ member)

/-- With neither root sorted, a step premise has no candidate sort. -/
theorem stepCandidates_eq_nil {language : LanguageDef.Source} {reading : List (String × TypeExpr)}
    {source target : Pattern} (sourceUnsorted : rootSorted reading source = false)
    (targetUnsorted : rootSorted reading target = false) :
    stepCandidates language reading source target = [] := by
  simp [stepCandidates, rootCandidates, sourceUnsorted, targetUnsorted]

theorem mem_stepReadings {language : LanguageDef.Source} {reading : List (String × TypeExpr)} {source target : Pattern}
    {type : TypeExpr} (candidate : type ∈ stepCandidates language reading source target) :
    .ok (pairOccurrences language source target type) ∈ stepReadings language reading source target := by
  unfold stepReadings
  split
  · rename_i empty
    rw [empty] at candidate
    cases candidate
  · rename_i first others shape
    rw [shape] at candidate
    exact List.mem_map.mpr ⟨type, candidate, rfl⟩

/-- A root whose variables are known names is sorted by a context that sorts every known name. -/
theorem rootSorted_of_rootKnown {known : List String} {reading : List (String × TypeExpr)}
    (knownSorted : ∀ name ∈ known, (FreeTypeContext.ofList reading name).isSome = true) {pattern : Pattern}
    (anchored : rootKnown known pattern = true) : rootSorted reading pattern = true := by
  unfold rootKnown at anchored
  unfold rootSorted
  split at anchored
  · exact List.all_eq_true.mpr fun name member =>
      knownSorted name (by simpa using List.all_eq_true.mp anchored name member)
  · cases anchored

/-! ## Lookups in a reading -/

section Lookups

variable {schema : Schema} {found : List Occurrence} {name : String}

theorem readingContext_declared {declared : TypeExpr}
    (lookup : FreeTypeContext.ofList schema.typeContext name = some declared) :
    FreeTypeContext.ofList (readingContext schema found) name = some declared := by
  simp [readingContext, ofList_append, lookup]

theorem readingContext_undeclared (undeclared : FreeTypeContext.ofList schema.typeContext name = none)
    (member : name ∈ schema.variables) :
    FreeTypeContext.ofList (readingContext schema found) name = firstSort found name := by
  simp [readingContext, ofList_append, undeclared, FreeTypeContext.ofList_entriesOn, member]

theorem firstSort_sorted {context : List (String × TypeExpr)} (sorted : Sorted context found) {sort : TypeExpr}
    (first : firstSort found name = some sort) : FreeTypeContext.ofList context name = some sort := by
  unfold firstSort at first
  obtain ⟨occurrence, found', rfl⟩ := Option.map_eq_some_iff.mp first
  have key : occurrence.name = name := by simpa using List.find?_some found'
  rw [← key]
  exact sorted occurrence (List.mem_of_find?_eq_some found')

theorem firstSort_isSome (present : ∃ occurrence ∈ found, occurrence.name = name) :
    (firstSort found name).isSome = true := by
  obtain ⟨occurrence, member, named⟩ := present
  unfold firstSort
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨occurrence, member, by simp [named]⟩

/-- **A reading's context agrees with every typing whose context keeps the declarations and answers the
occurrences.** -/
theorem readingContext_sorted {context : List (String × TypeExpr)}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    (sorted : Sorted context found) (member : name ∈ schema.variables) {sort : TypeExpr}
    (lookup : FreeTypeContext.ofList (readingContext schema found) name = some sort) :
    FreeTypeContext.ofList context name = some sort := by
  cases declared : FreeTypeContext.ofList schema.typeContext name with
  | some declaredSort =>
      rw [readingContext_declared declared] at lookup
      cases lookup
      exact keeps name member _ declared
  | none =>
      rw [readingContext_undeclared declared member] at lookup
      exact firstSort_sorted sorted lookup

/-- A reading's context sorts every declared variable and every variable that occurs. -/
theorem readingContext_isSome (member : name ∈ schema.variables)
    (present : (FreeTypeContext.ofList schema.typeContext name).isSome = true ∨
      ∃ occurrence ∈ found, occurrence.name = name) :
    (FreeTypeContext.ofList (readingContext schema found) name).isSome = true := by
  cases declared : FreeTypeContext.ofList schema.typeContext name with
  | some declaredSort => rw [readingContext_declared declared]; rfl
  | none =>
      rw [readingContext_undeclared declared member]
      rcases present with isDeclared | occurs
      · rw [declared] at isDeclared; cases isDeclared
      · exact firstSort_isSome occurs

end Lookups

theorem ofList_isSome_of_mem {context : List (String × TypeExpr)} {name : String}
    (member : name ∈ context.map Prod.fst) : (FreeTypeContext.ofList context name).isSome = true := by
  induction context with
  | nil => cases member
  | cons entry rest inductionHypothesis =>
      obtain ⟨key, value⟩ := entry
      by_cases same : key = name
      · simp [FreeTypeContext.ofList, same]
      · simp only [List.map_cons, List.mem_cons] at member
        rcases member with here | later
        · exact absurd here.symm same
        · simpa [FreeTypeContext.ofList, same] using inductionHypothesis later

/-! ## Checking a reading -/

/-- What a reading that holds is. -/
theorem checkReading_eq_ok {schema : Schema} {found : List Occurrence} {reading : List (String × TypeExpr)}
    (checked : checkReading schema found = .ok reading) :
    reading = readingContext schema found ∧
      (∀ occurrence ∈ found, FreeTypeContext.ofList reading occurrence.name = some occurrence.sort) ∧
      ∀ name ∈ schema.variables, (FreeTypeContext.ofList reading name).isSome = true := by
  unfold checkReading at checked
  split at checked
  · split at checked <;> cases checked
  · rename_i noConflict
    split at checked
    · cases checked
    · rename_i noGap
      cases checked
      refine ⟨rfl, fun occurrence member => ?_, fun name member => ?_⟩
      · rw [List.find?_eq_none] at noConflict
        simpa using noConflict occurrence member
      · rw [List.find?_eq_none] at noGap
        simpa [Option.isNone_iff_eq_none, ← Option.ne_none_iff_isSome] using noGap name member

/-- **A reading holds** when its occurrences agree with a typing's context that keeps the declarations, and its
context sorts every variable. -/
theorem checkReading_of_sorted {schema : Schema} {found : List Occurrence} {context : List (String × TypeExpr)}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    (sorted : Sorted context found) (named : ∀ occurrence ∈ found, occurrence.name ∈ schema.variables)
    (complete : ∀ name ∈ schema.variables, (FreeTypeContext.ofList (readingContext schema found) name).isSome = true) :
    checkReading schema found = .ok (readingContext schema found) := by
  have noConflict : (found.find? fun occurrence =>
      FreeTypeContext.ofList (readingContext schema found) occurrence.name != some occurrence.sort) = none := by
    rw [List.find?_eq_none]
    intro occurrence member
    obtain ⟨sort, lookup⟩ := Option.isSome_iff_exists.mp (complete _ (named occurrence member))
    have same := readingContext_sorted keeps sorted (named occurrence member) lookup
    rw [sorted occurrence member, Option.some.injEq] at same
    simp [lookup, same]
  have noGap : (schema.variables.find? fun name =>
      (FreeTypeContext.ofList (readingContext schema found) name).isNone) = none := by
    rw [List.find?_eq_none]
    intro name member
    have present := complete name member
    simp only [Bool.not_eq_true]
    cases lookup : FreeTypeContext.ofList (readingContext schema found) name with
    | none => rw [lookup] at present; cases present
    | some _ => rfl
  unfold checkReading
  rw [noConflict]
  simp only
  rw [noGap]

/-! ## A typing is a reading -/

theorem premiseTypedVariables_subset {schema : Schema} {premise : Premise} (member : premise ∈ schema.premises)
    {name : String} (inside : name ∈ premiseTypedVariables premise) : name ∈ schema.variables := by
  unfold Schema.variables
  rw [List.mem_eraseDups]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨premise, member, inside⟩)

section Typings

variable {language : LanguageDef.Source} {signatures : List LogicRelationDecl}
  {relationSorts : RelationArgument → Option TypeExpr}

/-- **A typed query argument is one of its readings**, when its known sort, if any, is the typing's: it records the
typing's sorts, every variable it holds when its sort is known or its root reads known names, and only those. -/
theorem argumentReading_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {metaContext : MetaContext} {context reading : List (String × TypeExpr)} (answers : Answers metaContext context)
    {argument : RelationArgument} {known : Option TypeExpr} {pattern : Pattern} {type : TypeExpr}
    (typed : ScopedHasType language metaContext [] pattern type) (knownType : ∀ sort, known = some sort → sort = type)
    (agree : ∀ name ∈ pattern.freeFvarNames, ∀ sort,
      FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort)
    {knownNames : List String}
    (knownSorted : ∀ name ∈ knownNames, (FreeTypeContext.ofList reading name).isSome = true) :
    ∃ found, .ok found ∈ argumentReading language reading argument known pattern ∧ Sorted context found ∧
      ((known.isSome || rootKnown knownNames pattern) = true →
        ∀ name ∈ plainVariables pattern, ∃ occurrence ∈ found, occurrence.name = name) ∧
      ∀ occurrence ∈ found, occurrence.name ∈ pattern.freeFvarNames := by
  obtain ⟨sorted, covers⟩ := occurrences_typed valid choice answers typed
  have names : ∀ occurrence ∈ occurrences language [] type pattern, occurrence.name ∈ pattern.freeFvarNames :=
    occurrences_names language pattern
  have candidate : ∀ {candidates : List TypeExpr},
      (rootCandidates language reading pattern).eraseDups = candidates → candidates ≠ [] → type ∈ candidates := by
    intro candidates computed nonempty
    subst computed
    have present : rootCandidates language reading pattern ≠ [] := fun empty => nonempty (by rw [empty]; rfl)
    exact List.mem_eraseDups.mpr (mem_rootCandidates answers typed (rootSorted_of_rootCandidates present) agree)
  cases known with
  | some sort =>
      obtain rfl := knownType sort rfl
      refine ⟨occurrences language [] sort pattern, ?_, sorted, fun _ => covers, names⟩
      cases computed : (rootCandidates language reading pattern).eraseDups with
      | nil => simp [argumentReading, computed]
      | cons first others =>
          simp only [argumentReading, computed]
          rw [ite_eq_left (candidate computed (List.cons_ne_nil _ _))]
          exact List.mem_singleton_self _
  | none =>
      cases computed : (rootCandidates language reading pattern).eraseDups with
      | nil =>
          refine ⟨[], by simp [argumentReading, computed], fun _ member => (nomatch member), fun anchored => ?_,
            fun _ member => (nomatch member)⟩
          exfalso
          have rootIsKnown : rootKnown knownNames pattern = true := by simpa using anchored
          have present := mem_rootCandidates answers typed (rootSorted_of_rootKnown knownSorted rootIsKnown) agree
          rw [← List.mem_eraseDups, computed] at present
          cases present
      | cons first others =>
          refine ⟨occurrences language [] type pattern, ?_, sorted, fun _ => covers, names⟩
          simp only [argumentReading, computed]
          exact List.mem_map.mpr ⟨type, candidate computed (List.cons_ne_nil _ _), rfl⟩

/-- **Typed query arguments are one of their readings**, from the one at `index` on, when every known sort of their
relation's arguments is the typing's. -/
theorem argumentReadings_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {metaContext : MetaContext} {context reading : List (String × TypeExpr)} (answers : Answers metaContext context)
    {relation : String}
    {arity : Nat} {knownNames : List String}
    (knownSorted : ∀ name ∈ knownNames, (FreeTypeContext.ofList reading name).isSome = true) :
    ∀ {index : Nat} {patterns : List Pattern} {types : List TypeExpr},
      List.Forall₂ (ScopedHasType language metaContext []) patterns types →
      (∀ offset sort, relationSorts ⟨relation, arity, index + offset⟩ = some sort → types[offset]? = some sort) →
      (∀ name ∈ Pattern.freeFvarNamesList patterns, ∀ sort,
        FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort) →
      ∃ more, .ok more ∈ argumentReadings language relationSorts reading relation arity index patterns ∧
        Sorted context more ∧
        (∀ name ∈ argumentAnchors relationSorts knownNames relation arity index patterns,
          ∃ occurrence ∈ more, occurrence.name = name) ∧
        ∀ occurrence ∈ more, occurrence.name ∈ Pattern.freeFvarNamesList patterns
  | _, [], [], .nil, _, _ => ⟨[], List.mem_singleton_self _, fun _ member => (nomatch member),
      fun _ member => (nomatch member), fun _ member => (nomatch member)⟩
  | index, pattern :: patterns, type :: types, .cons head tail, known, agree => by
      have headAgree : ∀ name ∈ pattern.freeFvarNames, ∀ sort,
          FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort :=
        fun name member => agree name (by
          simp only [Pattern.freeFvarNamesList, List.mem_append]
          exact .inl member)
      obtain ⟨found, read, sorted, covers, names⟩ := argumentReading_typed valid choice answers
        (argument := ⟨relation, arity, index⟩) head
        (fun sort lookup => by
          have atHead := known 0 sort (by simpa using lookup)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at atHead
          exact atHead.symm) headAgree knownSorted
      obtain ⟨later, readLater, sortedLater, coversLater, namesLater⟩ :=
        argumentReadings_typed valid choice answers knownSorted (index := index + 1) tail
          (fun offset sort lookup => by
            have shifted := known (offset + 1) sort (by rwa [show index + (offset + 1) = index + 1 + offset by omega])
            simpa using shifted)
          (fun name member => agree name (by
            simp only [Pattern.freeFvarNamesList, List.mem_append]
            exact .inr member))
      refine ⟨found ++ later, ?_, sorted.append sortedLater, fun name member => ?_, fun occurrence member => ?_⟩
      · simp only [argumentReadings]
        exact List.mem_flatMap.mpr ⟨.ok found, read, List.mem_map.mpr ⟨.ok later, readLater, rfl⟩⟩
      · simp only [argumentAnchors, List.mem_append] at member
        rcases member with here | there
        · split at here
          · rename_i anchored
            obtain ⟨occurrence, recorded, named⟩ := covers anchored name here
            exact ⟨occurrence, List.mem_append_left _ recorded, named⟩
          · cases here
        · obtain ⟨occurrence, recorded, named⟩ := coversLater name there
          exact ⟨occurrence, List.mem_append_right _ recorded, named⟩
      · simp only [Pattern.freeFvarNamesList, List.mem_append] at member ⊢
        rcases member with here | there
        · exact .inl (names occurrence here)
        · exact .inr (namesLater occurrence there)

/-- **A typed step premise is one of its readings**: at the typing's sort when the context sorts one of its roots,
and recording nothing otherwise. -/
theorem stepReadings_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {scope : BinderScope} {context : List (String × TypeExpr)} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} (stepTyped : StepPremiseTyping language scope context bound type source target)
    {reading : List (String × TypeExpr)} {known : List String}
    (agree : ∀ name ∈ source.freeFvarNames ++ target.freeFvarNames, ∀ sort,
      FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort)
    (knownSorted : ∀ name ∈ known, (FreeTypeContext.ofList reading name).isSome = true) :
    ∃ more, .ok more ∈ stepReadings language reading source target ∧ Sorted context more ∧
      ((rootKnown known source || rootKnown known target) = true →
        ∀ name ∈ plainVariables source ++ plainVariables target, ∃ occurrence ∈ more, occurrence.name = name) ∧
      ∀ occurrence ∈ more, occurrence.name ∈ source.freeFvarNames ++ target.freeFvarNames := by
  obtain ⟨sourceSorted, sourceCovers⟩ := occurrences_typed valid choice captureContext_sound stepTyped.sourceTyped
  obtain ⟨targetSorted, targetCovers⟩ := occurrences_typed valid choice captureContext_sound stepTyped.targetTyped
  by_cases sorted : rootSorted reading source = true ∨ rootSorted reading target = true
  · refine ⟨pairOccurrences language source target type,
      mem_stepReadings (mem_stepCandidates captureContext_sound captureContext_sound stepTyped.sourceTyped
        stepTyped.targetTyped agree sorted), sourceSorted.append targetSorted, fun _ name member => ?_,
      fun occurrence member => ?_⟩
    · rcases List.mem_append.mp member with inSource | inTarget
      · obtain ⟨occurrence, found, named⟩ := sourceCovers name inSource
        exact ⟨occurrence, List.mem_append_left _ found, named⟩
      · obtain ⟨occurrence, found, named⟩ := targetCovers name inTarget
        exact ⟨occurrence, List.mem_append_right _ found, named⟩
    · rcases List.mem_append.mp member with inSource | inTarget
      · exact List.mem_append_left _ (occurrences_names language source occurrence inSource)
      · exact List.mem_append_right _ (occurrences_names language target occurrence inTarget)
  · simp only [not_or, Bool.not_eq_true] at sorted
    refine ⟨[], ?_, fun _ member => (nomatch member), fun anchored => ?_, fun _ member => (nomatch member)⟩
    · simp [stepReadings, stepCandidates_eq_nil (language := language) sorted.1 sorted.2]
    · exfalso
      rcases Bool.or_eq_true_iff.mp anchored with known | known
      · rw [rootSorted_of_rootKnown knownSorted known] at sorted
        cases sorted.1
      · rw [rootSorted_of_rootKnown knownSorted known] at sorted
        cases sorted.2

/-- **A typed premise is one of its readings**, under any context that agrees with the typing's on the premise's
variables: its occurrences stand at the typing's sorts, it records every variable its positions anchor from names the
context sorts, and it records only variables of the premise. -/
theorem premiseReadings_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (keepsRelations : KeepsRelations relationSorts signatures) {scope : BinderScope} :
    ∀ {context : List (String × TypeExpr)} {binders : List TypeExpr} {premise : Premise},
      PremiseTyping language signatures scope context binders premise →
      ∀ {reading : List (String × TypeExpr)} {known : List String},
        (∀ name ∈ premiseTypedVariables premise, ∀ sort,
          FreeTypeContext.ofList reading name = some sort → FreeTypeContext.ofList context name = some sort) →
        (∀ name ∈ known, (FreeTypeContext.ofList reading name).isSome = true) →
        ∃ more, .ok more ∈ premiseReadings language relationSorts reading premise ∧ Sorted context more ∧
          (∀ name ∈ premiseAnchors relationSorts known premise, ∃ occurrence ∈ more, occurrence.name = name) ∧
          ∀ occurrence ∈ more, occurrence.name ∈ premiseTypedVariables premise := by
  intro context binders premise typed
  induction typed with
  | @congruence typeContext bound source target type stepTyped =>
      intro reading known agree knownSorted
      obtain ⟨more, member, sorted, covers, names⟩ := stepReadings_typed valid choice stepTyped agree knownSorted
      refine ⟨more, by simpa only [premiseReadings] using member, sorted, fun name inside => ?_, names⟩
      simp only [premiseAnchors] at inside
      split at inside
      · exact covers ‹_› name inside
      · cases inside
  | scopedStep stepTyped =>
      intro reading known agree knownSorted
      obtain ⟨more, member, sorted, covers, names⟩ := stepReadings_typed valid choice stepTyped agree knownSorted
      refine ⟨more, by simpa only [premiseReadings] using member, sorted, fun name inside => ?_, names⟩
      simp only [premiseAnchors] at inside
      split at inside
      · exact covers ‹_› name inside
      · cases inside
  | @relationQuery typeContext bound relation arguments argTypes found argumentsTyped =>
      intro reading known agree knownSorted
      obtain ⟨more, read, sorted, covers, names⟩ := argumentReadings_typed valid choice captureContext_sound
        knownSorted (index := 0) argumentsTyped
        (fun offset sort lookup => by
          have declared := keepsRelations ⟨relation, arguments.length, 0 + offset⟩ sort lookup
          simpa only [signatureSorts, found, Option.bind_some, Nat.zero_add] using declared)
        agree
      exact ⟨more, by simpa only [premiseReadings] using read, sorted,
        fun name member => covers name (by simpa only [premiseAnchors] using member), names⟩
  | freshness =>
      intro reading known agree knownSorted
      exact ⟨[], by simp [premiseReadings], fun _ member => (nomatch member),
        fun _ member => (by simp [premiseAnchors] at member), fun _ member => (nomatch member)⟩
  | @forAll typeContext bound collection parameter body kind elementType declared _ _ bodyHypothesis =>
      intro reading known agree knownSorted
      cases lookup : FreeTypeContext.ofList reading collection with
      | none =>
          refine ⟨[], by simp [premiseReadings, lookup], fun _ member => (nomatch member), fun name member => ?_,
            fun _ member => (nomatch member)⟩
          simp only [premiseAnchors] at member
          split at member
          · rename_i isKnown
            have present := knownSorted collection isKnown
            rw [lookup] at present
            cases present
          · cases member
      | some sort =>
          have same := agree collection List.mem_cons_self sort lookup
          rw [declared, Option.some.injEq] at same
          subst same
          have bodyAgree : ∀ name ∈ premiseTypedVariables body, ∀ sort,
              FreeTypeContext.ofList ((parameter, elementType) :: reading) name = some sort →
                FreeTypeContext.ofList ((parameter, elementType) :: typeContext) name = some sort := by
            intro name member sort found
            by_cases bound : parameter = name
            · subst bound
              simpa [FreeTypeContext.ofList] using found
            · simp only [FreeTypeContext.ofList, bound, ite_false] at found ⊢
              exact agree name (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨member, by simpa using Ne.symm bound⟩))
                sort found
          have bodyKnown : ∀ name ∈ parameter :: known,
              (FreeTypeContext.ofList ((parameter, elementType) :: reading) name).isSome = true := by
            intro name member
            by_cases bound : parameter = name
            · simp [FreeTypeContext.ofList, bound]
            · rcases List.mem_cons.mp member with here | later
              · exact absurd here.symm bound
              · simpa [FreeTypeContext.ofList, bound] using knownSorted name later
          obtain ⟨found, member, sorted, covers, names⟩ := bodyHypothesis bodyAgree bodyKnown
          have closed : closeParameter parameter elementType found =
              .ok (found.filter fun occurrence => occurrence.name != parameter) := by
            have none : (found.find? fun occurrence =>
                occurrence.name == parameter && occurrence.sort != elementType) = none := by
              rw [List.find?_eq_none]
              intro occurrence inside
              have lookupParameter := sorted occurrence inside
              by_cases named : occurrence.name = parameter
              · rw [named] at lookupParameter
                simp only [FreeTypeContext.ofList, ite_true, Option.some.injEq] at lookupParameter
                simp [named, lookupParameter]
              · simp [named]
            simp only [closeParameter, none]
          refine ⟨found.filter fun occurrence => occurrence.name != parameter, ?_, ?_, ?_, ?_⟩
          · simp only [premiseReadings, lookup]
            exact List.mem_map.mpr ⟨.ok found, member, by simp only [Except.bind, closed]⟩
          · intro occurrence inside
            obtain ⟨recorded, other⟩ := List.mem_filter.mp inside
            have lookupOther := sorted occurrence recorded
            have distinct : parameter ≠ occurrence.name := fun same => by simp [same] at other
            simpa [FreeTypeContext.ofList, distinct] using lookupOther
          · intro name inside
            simp only [premiseAnchors] at inside
            split at inside
            · obtain ⟨anchored, other⟩ := List.mem_filter.mp inside
              obtain ⟨occurrence, recorded, named⟩ := covers name anchored
              exact ⟨occurrence, List.mem_filter.mpr ⟨recorded, by simpa [named] using other⟩, named⟩
            · cases inside
          · intro occurrence inside
            obtain ⟨recorded, other⟩ := List.mem_filter.mp inside
            exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨names occurrence recorded, other⟩)

/-- **Typed premises are one of their readings in order**, after occurrences that stand at the typing's sorts: each
premise is read under the context the occurrences before it give, which agrees with the typing's on the schema's
variables. Every name anchored by the end is declared or recorded. -/
theorem premisesReadings_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (keepsRelations : KeepsRelations relationSorts signatures) {schema : Schema} {context : List (String × TypeExpr)} {scope : BinderScope}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort) :
    ∀ {premises : List Premise} {found : List Occurrence} {known : List String},
      (∀ premise ∈ premises, premise ∈ schema.premises ∧
        ∃ binders, PremiseTyping language signatures scope context binders premise) →
      Sorted context found → (∀ occurrence ∈ found, occurrence.name ∈ schema.variables) →
      (∀ name ∈ known, (FreeTypeContext.ofList schema.typeContext name).isSome = true ∨
        ∃ occurrence ∈ found, occurrence.name = name) →
      ∃ final, .ok final ∈ premisesReadings language relationSorts schema found premises ∧ Sorted context final ∧
        (∀ occurrence ∈ final, occurrence.name ∈ schema.variables) ∧
        ∀ name ∈ premisesAnchors relationSorts known premises,
          (FreeTypeContext.ofList schema.typeContext name).isSome = true ∨
            ∃ occurrence ∈ final, occurrence.name = name
  | [], found, _, _, sorted, named, present => ⟨found, by simp [premisesReadings], sorted, named, present⟩
  | premise :: premises, found, known, typed, sorted, named, present => by
      obtain ⟨member, binders, premiseTyped⟩ := typed premise List.mem_cons_self
      have agree : ∀ name ∈ premiseTypedVariables premise, ∀ sort,
          FreeTypeContext.ofList (readingContext schema found) name = some sort →
            FreeTypeContext.ofList context name = some sort := fun name inside _ lookup =>
        readingContext_sorted keeps sorted (premiseTypedVariables_subset member inside) lookup
      have knownSorted : ∀ name ∈ known,
          (FreeTypeContext.ofList (readingContext schema found) name).isSome = true := by
        intro name inside
        rcases present name inside with declared | ⟨occurrence, recorded, rfl⟩
        · obtain ⟨sort, lookup⟩ := Option.isSome_iff_exists.mp declared
          rw [readingContext_declared lookup]
          rfl
        · exact readingContext_isSome (named occurrence recorded) (.inr ⟨occurrence, recorded, rfl⟩)
      obtain ⟨more, read, moreSorted, covers, moreNamed⟩ :=
        premiseReadings_typed valid choice keepsRelations premiseTyped agree knownSorted
      obtain ⟨final, rest, finalSorted, finalNamed, finalPresent⟩ :=
        premisesReadings_typed valid choice keepsRelations keeps (premises := premises) (found := found ++ more)
          (known := known ++ premiseAnchors relationSorts known premise)
          (fun other inside => typed other (List.mem_cons_of_mem _ inside)) (sorted.append moreSorted)
          (fun occurrence inside => (List.mem_append.mp inside).elim (named occurrence)
            fun later => premiseTypedVariables_subset member (moreNamed occurrence later))
          (fun name inside => by
            rcases List.mem_append.mp inside with old | new
            · rcases present name old with declared | ⟨occurrence, recorded, isNamed⟩
              · exact .inl declared
              · exact .inr ⟨occurrence, List.mem_append_left _ recorded, isNamed⟩
            · obtain ⟨occurrence, recorded, isNamed⟩ := covers name new
              exact .inr ⟨occurrence, List.mem_append_right _ recorded, isNamed⟩)
      refine ⟨final, ?_, finalSorted, finalNamed, finalPresent⟩
      simp only [premisesReadings]
      exact List.mem_flatMap.mpr ⟨.ok more, read, rest⟩

/-- **A typing of a schema is a partial reading at its sort**, for any context that keeps the declarations: its sides
and premises, read in order, record only the typing's sorts and only the schema's variables, and every anchored name
is declared or recorded. -/
theorem schemaReading_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (keepsRelations : KeepsRelations relationSorts signatures) {schema : Schema}
    {context : List (String × TypeExpr)}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    {type : TypeExpr} (typed : SchemaTyping language signatures schema context type) :
    ∃ found, .ok found ∈ premisesReadings language relationSorts schema
        (pairOccurrences language schema.left schema.right type) schema.premises ∧
      Sorted context found ∧ (∀ occurrence ∈ found, occurrence.name ∈ schema.variables) ∧
      ∀ name ∈ schema.anchored relationSorts, (FreeTypeContext.ofList schema.typeContext name).isSome = true ∨
        ∃ occurrence ∈ found, occurrence.name = name := by
  obtain ⟨leftContext, leftAnswers, leftTyped⟩ := typed.left
  obtain ⟨rightContext, rightAnswers, rightTyped⟩ := typed.right
  obtain ⟨scope, premisesTyped⟩ := typed.premises
  obtain ⟨leftSorted, leftCovers⟩ := occurrences_typed valid choice leftAnswers leftTyped
  obtain ⟨rightSorted, rightCovers⟩ := occurrences_typed valid choice rightAnswers rightTyped
  have sidesNamed : ∀ occurrence ∈ pairOccurrences language schema.left schema.right type,
      occurrence.name ∈ schema.variables := by
    intro occurrence member
    unfold Schema.variables
    rw [List.mem_eraseDups]
    rcases List.mem_append.mp member with inLeft | inRight
    · exact List.mem_append_left _ (List.mem_append_left _ (occurrences_names language _ occurrence inLeft))
    · exact List.mem_append_left _ (List.mem_append_right _ (occurrences_names language _ occurrence inRight))
  exact premisesReadings_typed valid choice keepsRelations keeps
    (premises := schema.premises) (found := pairOccurrences language schema.left schema.right type)
    (known := schema.typeContext.map Prod.fst ++ plainVariables schema.left ++ plainVariables schema.right)
    (fun premise member => ⟨member, premisesTyped premise member⟩) (leftSorted.append rightSorted) sidesNamed
    (fun name inside => by
      rcases List.mem_append.mp inside with declaredOrLeft | inRight
      · rcases List.mem_append.mp declaredOrLeft with declared | inLeft
        · exact .inl (ofList_isSome_of_mem declared)
        · obtain ⟨occurrence, recorded, isNamed⟩ := leftCovers name inLeft
          exact .inr ⟨occurrence, List.mem_append_left _ recorded, isNamed⟩
      · obtain ⟨occurrence, recorded, isNamed⟩ := rightCovers name inRight
        exact .inr ⟨occurrence, List.mem_append_right _ recorded, isNamed⟩)

/-- **A typing of a schema is a reading at its sort**, for any context that keeps the declarations, when its positions
anchor every variable: the reading's context agrees with the typing's on every variable. -/
theorem readingsAt_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (keepsRelations : KeepsRelations relationSorts signatures) {schema : Schema}
    (covered : ∀ name ∈ schema.variables, name ∈ schema.anchored relationSorts)
    {context : List (String × TypeExpr)}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    {type : TypeExpr} (typed : SchemaTyping language signatures schema context type) :
    ∃ reading, .ok reading ∈ readingsAt language relationSorts schema type ∧
      ∀ name ∈ schema.variables, FreeTypeContext.ofList context name = FreeTypeContext.ofList reading name := by
  obtain ⟨final, read, sorted, named, present⟩ := schemaReading_typed valid choice keepsRelations keeps typed
  have complete : ∀ name ∈ schema.variables,
      (FreeTypeContext.ofList (readingContext schema final) name).isSome = true := fun name member =>
    readingContext_isSome member (present name (covered name member))
  refine ⟨readingContext schema final, ?_, fun name member => ?_⟩
  · refine List.mem_map.mpr ⟨.ok final, read, ?_⟩
    simp only [Except.bind, checkReading_of_sorted keeps sorted named complete]
  · obtain ⟨sort, lookup⟩ := Option.isSome_iff_exists.mp (complete name member)
    rw [lookup, readingContext_sorted keeps sorted member lookup]

/-! ## What inference returns -/

theorem mem_readingsAt {schema : Schema} {type : TypeExpr} {reading : List (String × TypeExpr)} :
    .ok reading ∈ readingsAt language relationSorts schema type ↔
      ∃ found, .ok found ∈ premisesReadings language relationSorts schema
          (pairOccurrences language schema.left schema.right type) schema.premises ∧
        checkReading schema found = .ok reading := by
  unfold readingsAt
  constructor
  · intro member
    obtain ⟨attempt, attempted, checked⟩ := List.mem_map.mp member
    cases attempt with
    | error _ => cases checked
    | ok found => exact ⟨found, attempted, checked⟩
  · rintro ⟨found, attempted, checked⟩
    exact List.mem_map.mpr ⟨.ok found, attempted, checked⟩

theorem mem_readings_iff {schema : Schema} {candidates : List TypeExpr} {reading : List (String × TypeExpr)} :
    reading ∈ readings language relationSorts schema candidates ↔
      ∃ type ∈ candidates, .ok reading ∈ readingsAt language relationSorts schema type := by
  unfold readings attempts
  constructor
  · intro member
    obtain ⟨attempt, attempted, isReading⟩ := List.mem_filterMap.mp member
    obtain ⟨type, candidate, inside⟩ := List.mem_flatMap.mp attempted
    cases attempt with
    | error _ => simp [Except.toOption] at isReading
    | ok value =>
        simp only [Except.toOption, Option.some.injEq] at isReading
        subst isReading
        exact ⟨type, candidate, inside⟩
  · rintro ⟨type, candidate, inside⟩
    exact List.mem_filterMap.mpr ⟨.ok reading, List.mem_flatMap.mpr ⟨type, candidate, inside⟩, rfl⟩

/-- **An inferred context is the context of every reading at a candidate.** -/
theorem inferTypeContext_reading {schema : Schema} {candidates : List TypeExpr}
    {inferred : List (String × TypeExpr)}
    (computed : inferTypeContext language relationSorts schema candidates = .ok inferred) {type : TypeExpr}
    (candidate : type ∈ candidates) {reading : List (String × TypeExpr)}
    (read : .ok reading ∈ readingsAt language relationSorts schema type) : reading = inferred := by
  have member := mem_readings_iff.mpr ⟨type, candidate, read⟩
  unfold inferTypeContext at computed
  cases listed : readings language relationSorts schema candidates with
  | nil =>
      rw [listed] at member
      cases member
  | cons first others =>
      rw [listed] at member
      simp only [listed] at computed
      cases agreeing : others.find? (· != first) with
      | some other =>
          rw [agreeing] at computed
          cases computed
      | none =>
          rw [agreeing] at computed
          cases computed
          rcases List.mem_cons.mp member with same | later
          · exact same
          · rw [List.find?_eq_none] at agreeing
            simpa using agreeing reading later

/-- **What an inferred context is**: it keeps the declarations, gives every variable a sort, and is the context of
every reading at a candidate; when a reading holds, it is that reading's context, at whose sorts its occurrences
stand. -/
theorem inferTypeContext_sorted {schema : Schema} {candidates : List TypeExpr}
    {inferred : List (String × TypeExpr)}
    (computed : inferTypeContext language relationSorts schema candidates = .ok inferred) :
    (∀ name declared, FreeTypeContext.ofList schema.typeContext name = some declared →
      FreeTypeContext.ofList inferred name = some declared) ∧
    (∀ name ∈ schema.variables, (FreeTypeContext.ofList inferred name).isSome = true) ∧
    (∀ type ∈ candidates, ∀ reading, .ok reading ∈ readingsAt language relationSorts schema type →
      reading = inferred) ∧
    (readings language relationSorts schema candidates ≠ [] → ∃ type ∈ candidates, ∃ found,
      .ok found ∈ premisesReadings language relationSorts schema
          (pairOccurrences language schema.left schema.right type) schema.premises ∧
        inferred = readingContext schema found ∧ Sorted inferred found) := by
  have agree : ∀ type ∈ candidates, ∀ reading, .ok reading ∈ readingsAt language relationSorts schema type →
      reading = inferred := fun _ candidate _ read => inferTypeContext_reading computed candidate read
  cases listed : readings language relationSorts schema candidates with
  | cons first others =>
      obtain ⟨type, candidate, read⟩ := mem_readings_iff.mp (show first ∈ readings language relationSorts schema
        candidates by rw [listed]; exact List.mem_cons_self)
      obtain rfl := agree type candidate first read
      obtain ⟨found, attempted, checked⟩ := mem_readingsAt.mp read
      obtain ⟨rfl, sorted, complete⟩ := checkReading_eq_ok checked
      exact ⟨fun _ _ declared => readingContext_declared declared, complete, agree,
        fun _ => ⟨type, candidate, found, attempted, rfl, sorted⟩⟩
  | nil =>
      have unfolded := computed
      unfold inferTypeContext at unfolded
      simp only [listed] at unfolded
      cases tried : attempts language relationSorts schema candidates with
      | cons attempt others =>
          simp only [tried] at unfolded
          have member : inferred ∈ readings language relationSorts schema candidates := by
            unfold readings
            rw [tried]
            exact List.mem_filterMap.mpr ⟨attempt, List.mem_cons_self, by rw [unfolded]; rfl⟩
          rw [listed] at member
          cases member
      | nil =>
          rw [tried] at unfolded
          simp only at unfolded
          cases covered : schema.variables.find? fun name =>
              (FreeTypeContext.ofList schema.typeContext name).isNone with
          | some name =>
              rw [covered] at unfolded
              cases unfolded
          | none =>
              rw [covered] at unfolded
              cases unfolded
              refine ⟨fun _ _ declared => declared, fun name member => ?_, agree, fun nonempty => absurd rfl nonempty⟩
              rw [List.find?_eq_none] at covered
              have present := covered name member
              cases lookup : FreeTypeContext.ofList schema.typeContext name with
              | none => rw [lookup] at present; simp at present
              | some _ => rfl

/-- **The inferred context is principal at the candidates**: a typing at a candidate, with any context that keeps the
declarations, agrees with the inferred context on every variable, when its positions anchor every variable. -/
theorem inferTypeContext_principal (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) (keepsRelations : KeepsRelations relationSorts signatures)
    {schema : Schema} (covered : ∀ name ∈ schema.variables, name ∈ schema.anchored relationSorts)
    {candidates : List TypeExpr}
    {inferred : List (String × TypeExpr)}
    (computed : inferTypeContext language relationSorts schema candidates = .ok inferred)
    {context : List (String × TypeExpr)}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    {type : TypeExpr} (candidate : type ∈ candidates)
    (typed : SchemaTyping language signatures schema context type) :
    ∀ name ∈ schema.variables, FreeTypeContext.ofList context name = FreeTypeContext.ofList inferred name := by
  obtain ⟨reading, read, agree⟩ := readingsAt_typed valid choice keepsRelations covered keeps typed
  rw [← inferTypeContext_reading computed candidate read]
  exact agree

/-- **A schema refused as ill-sorted or undetermined has no typing at a candidate**, with any context that keeps the
declarations, when its positions anchor every variable. -/
theorem inferTypeContext_untyped (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) (keepsRelations : KeepsRelations relationSorts signatures)
    {schema : Schema} (covered : ∀ name ∈ schema.variables, name ∈ schema.anchored relationSorts)
    {candidates : List TypeExpr}
    {reason : SortInferenceError}
    (refused : inferTypeContext language relationSorts schema candidates = .error reason)
    (notAmbiguous : ∀ first second, reason ≠ .ambiguous first second) {context : List (String × TypeExpr)}
    (keeps : ∀ name ∈ schema.variables, ∀ sort,
      FreeTypeContext.ofList schema.typeContext name = some sort → FreeTypeContext.ofList context name = some sort)
    {type : TypeExpr} (candidate : type ∈ candidates) :
    ¬ SchemaTyping language signatures schema context type := by
  intro typed
  obtain ⟨reading, read, _⟩ := readingsAt_typed valid choice keepsRelations covered keeps typed
  have member := mem_readings_iff.mpr ⟨type, candidate, read⟩
  unfold inferTypeContext at refused
  cases listed : readings language relationSorts schema candidates with
  | nil =>
      rw [listed] at member
      cases member
  | cons first others =>
      simp only [listed] at refused
      cases agreeing : others.find? (· != first) with
      | some other =>
          rw [agreeing] at refused
          cases refused
          exact notAmbiguous first other rfl
      | none =>
          rw [agreeing] at refused
          cases refused

/-! ## Transport of typings along agreeing contexts -/

/-- **A step premise's typing reads its context only at its endpoints' variables.** -/
theorem stepPremiseTyping_congr {scope : BinderScope} {first second : List (String × TypeExpr)}
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (typed : StepPremiseTyping language scope first bound type source target)
    (agree : ∀ name ∈ source.freeFvarNames ++ target.freeFvarNames,
      FreeTypeContext.ofList second name = FreeTypeContext.ofList first name) :
    StepPremiseTyping language scope second bound type source target where
  sourceTyped := scopedHasType_congr typed.sourceTyped fun name member _ => by
    simp only [captureContext, agree name (List.mem_append_left _ member)]
  sourceCanonical := typed.sourceCanonical
  targetTyped := scopedHasType_congr typed.targetTyped fun name member _ => by
    simp only [captureContext, agree name (List.mem_append_right _ member)]

theorem queryTyping_congr {scope : BinderScope} {first second : List (String × TypeExpr)} :
    ∀ {arguments : List Pattern} {types : List TypeExpr},
      List.Forall₂ (ScopedHasType language (captureContext scope first) []) arguments types →
      (∀ name ∈ Pattern.freeFvarNamesList arguments,
        FreeTypeContext.ofList second name = FreeTypeContext.ofList first name) →
      List.Forall₂ (ScopedHasType language (captureContext scope second) []) arguments types
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons head tail, agree =>
      .cons (scopedHasType_congr head fun name member _ => by
          simp only [captureContext, agree name (by
            simp only [Pattern.freeFvarNamesList, List.mem_append]
            exact .inl member)])
        (queryTyping_congr tail fun name member => agree name (by
          simp only [Pattern.freeFvarNamesList, List.mem_append]
          exact .inr member))

/-- **A premise's typing reads its context only at the premise's variables.** -/
theorem premiseTyping_congr {scope : BinderScope} :
    ∀ {first : List (String × TypeExpr)} {binders : List TypeExpr} {premise : Premise},
      PremiseTyping language signatures scope first binders premise →
      ∀ {second : List (String × TypeExpr)},
        (∀ name ∈ premiseTypedVariables premise,
          FreeTypeContext.ofList second name = FreeTypeContext.ofList first name) →
        PremiseTyping language signatures scope second binders premise := by
  intro first binders premise typed
  induction typed with
  | congruence stepTyped =>
      intro second agree
      exact .congruence (stepPremiseTyping_congr stepTyped agree)
  | scopedStep stepTyped =>
      intro second agree
      exact .scopedStep (stepPremiseTyping_congr stepTyped agree)
  | relationQuery found argumentsTyped =>
      intro second agree
      exact .relationQuery found (queryTyping_congr argumentsTyped agree)
  | freshness =>
      intro second _
      exact .freshness
  | @forAll typeContext bound collection parameter body kind elementType declared sameScope _ bodyHypothesis =>
      intro second agree
      refine PremiseTyping.forAll (kind := kind) (elementType := elementType) ?_ sameScope
        (bodyHypothesis (second := (parameter, elementType) :: second) fun name member => ?_)
      · rw [agree collection List.mem_cons_self]
        exact declared
      · by_cases isParameter : parameter = name
        · subst isParameter
          simp [FreeTypeContext.ofList]
        · simp only [FreeTypeContext.ofList, isParameter, ite_false]
          exact agree name (List.mem_cons_of_mem _
            (List.mem_filter.mpr ⟨member, by simpa using Ne.symm isParameter⟩))

/-! ## Equations -/

/-- An equation's typing, with its premises typed in its scope, is a typing of its schema. -/
theorem schemaTyping_of_equationTyping {equation : Equation} {context : List (String × TypeExpr)}
    {scope : BinderScope} {type : TypeExpr}
    (typed : EquationTyping language { equation with typeContext := context } scope type)
    (premisesTyped : ∀ premise ∈ equation.premises, ∃ binders,
      PremiseTyping language signatures scope context binders premise) :
    SchemaTyping language signatures (Schema.ofEquation equation) context type :=
  ⟨⟨_, weakeningContext_sound, typed.left⟩, ⟨_, weakeningContext_sound, typed.right⟩, ⟨scope, premisesTyped⟩⟩

theorem mem_variables_of_side {schema : Schema} {name : String}
    (member : name ∈ schema.left.freeFvarNames ++ schema.right.freeFvarNames) : name ∈ schema.variables := by
  unfold Schema.variables
  rw [List.mem_eraseDups]
  exact List.mem_append_left _ member

/-- **The inferred sorts of an equation are principal at its candidates**: a typing at a candidate, its premises typed
in its scope, with any context that keeps the declarations, agrees with the inferred context on every variable, and
the inferred context types the equation there at the same scope, its premises at the same binders. -/
theorem inferEquationTypeContext_principal (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {equation : Equation}
    (covered : ∀ name ∈ (Schema.ofEquation equation).variables,
      name ∈ (Schema.ofEquation equation).anchored (signatureSorts signatures))
    {inferred : List (String × TypeExpr)}
    (computed : inferEquationTypeContext language signatures equation = .ok inferred)
    {context : List (String × TypeExpr)}
    (keeps : ∀ name declared, FreeTypeContext.ofList equation.typeContext name = some declared →
      FreeTypeContext.ofList context name = some declared)
    {scope : BinderScope} {type : TypeExpr} (candidate : type ∈ candidates language equation)
    (typed : EquationTyping language { equation with typeContext := context } scope type)
    (premisesTyped : ∀ premise ∈ equation.premises, ∃ binders,
      PremiseTyping language signatures scope context binders premise) :
    (∀ name ∈ (Schema.ofEquation equation).variables,
        FreeTypeContext.ofList context name = FreeTypeContext.ofList inferred name) ∧
      EquationTyping language { equation with typeContext := inferred } scope type ∧
      ∀ premise ∈ equation.premises, ∀ binders,
        PremiseTyping language signatures scope context binders premise →
          PremiseTyping language signatures scope inferred binders premise := by
  have agree := inferTypeContext_principal valid choice (fun _ _ lookup => lookup) covered computed
    (fun name _ sort lookup => keeps name sort lookup) candidate (schemaTyping_of_equationTyping typed premisesTyped)
  refine ⟨agree, equationTyping_congr (fun name member => (agree name (mem_variables_of_side
      (mem_sideVariables.mp member))).symm) typed,
    fun premise member _ premiseTyped => premiseTyping_congr premiseTyped fun name inside =>
      (agree name (premiseTypedVariables_subset member inside)).symm⟩

/-- **An equation refused as ill-sorted or undetermined has no typing at a candidate**, its premises typed in its
scope, with any context that keeps the declarations. -/
theorem inferEquationTypeContext_untyped (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {equation : Equation}
    (covered : ∀ name ∈ (Schema.ofEquation equation).variables,
      name ∈ (Schema.ofEquation equation).anchored (signatureSorts signatures))
    {reason : SortInferenceError} (refused : inferEquationTypeContext language signatures equation = .error reason)
    (notAmbiguous : ∀ first second, reason ≠ .ambiguous first second) {context : List (String × TypeExpr)}
    (keeps : ∀ name declared, FreeTypeContext.ofList equation.typeContext name = some declared →
      FreeTypeContext.ofList context name = some declared)
    {scope : BinderScope} {type : TypeExpr} (candidate : type ∈ candidates language equation) :
    ¬ (EquationTyping language { equation with typeContext := context } scope type ∧
      ∀ premise ∈ equation.premises, ∃ binders, PremiseTyping language signatures scope context binders premise) :=
  fun ⟨typed, premisesTyped⟩ => inferTypeContext_untyped valid choice (fun _ _ lookup => lookup) covered refused
    notAmbiguous (fun name _ sort lookup => keeps name sort lookup) candidate
    (schemaTyping_of_equationTyping typed premisesTyped)

/-! ## Rewrite rules -/

/-- A rule's typing, with its premises typed in its scope over the variables of its premises, is a typing of its
schema over those variables, which hold the variables of its instances. -/
theorem schemaTyping_of_ruleTyping {rule : RewriteRule} {context : List (String × TypeExpr)}
    {scope : BinderScope} {type : TypeExpr} (typed : RuleTyping language { rule with typeContext := context } scope type)
    (premisesTyped : ∀ premise ∈ rule.premises, ∃ binders,
      PremiseTyping language signatures scope (premiseContext { rule with typeContext := context }) binders premise) :
    SchemaTyping language signatures (Schema.ofRule rule) (premiseContext { rule with typeContext := context }) type :=
  ⟨⟨_, fun bound name sort lookup => instanceContext_premiseContext (captureContext_sound bound name sort lookup),
      typed.left⟩,
    ⟨_, fun bound name sort lookup => instanceContext_premiseContext (ruleUseContext_sound bound name sort lookup),
      typed.right⟩,
    ⟨scope, premisesTyped⟩⟩

/-- **A rule's typing reads its context only at the variables of its sides.** -/
theorem ruleTyping_congr {rule : RewriteRule} {first second : List (String × TypeExpr)} {scope : BinderScope}
    {type : TypeExpr} (typed : RuleTyping language { rule with typeContext := first } scope type)
    (agree : ∀ name ∈ rule.left.freeFvarNames ++ rule.right.freeFvarNames,
      FreeTypeContext.ofList (instanceContext { rule with typeContext := second }) name =
        FreeTypeContext.ofList (instanceContext { rule with typeContext := first }) name) :
    RuleTyping language { rule with typeContext := second } scope type where
  left := scopedHasType_congr typed.left fun name member _ => by
    simp only [captureContext, agree name (List.mem_append_left _ member)]
  right := scopedHasType_congr typed.right fun name member _ => by
    simp only [ruleUseContext, agree name (List.mem_append_right _ member)]
  canonical := typed.canonical

/-- **When the left side's root is a constructor application, every typing of a rule is at a candidate**: an
application's root sorts do not read the declarations. -/
theorem mem_ruleCandidates {rule : RewriteRule} {context : List (String × TypeExpr)}
    (applied : ∃ label arguments, rule.left = .apply label arguments) {scope : BinderScope} {type : TypeExpr}
    (typed : RuleTyping language { rule with typeContext := context } scope type) :
    type ∈ ruleCandidates language rule := by
  obtain ⟨label, arguments, shape⟩ := applied
  unfold ruleCandidates
  rw [List.mem_eraseDups]
  have computed : rootSorts language (instanceContext { rule with typeContext := context }) rule.left =
      rootSorts language rule.typeContext rule.left := by
    rw [shape]
    rfl
  obtain ⟨sorts, found⟩ : ∃ sorts,
      rootSorts language (instanceContext { rule with typeContext := context }) rule.left = some sorts := by
    rw [shape]
    exact ⟨_, rfl⟩
  rw [← computed, found, Option.getD_some]
  exact rootSorts_complete captureContext_sound rule.left typed.left found

section Rules

variable {rule : RewriteRule}
  (covered : ∀ name ∈ (Schema.ofRule rule).variables, name ∈ (Schema.ofRule rule).anchored (signatureSorts signatures))
  (quantified : ∀ name ∈ (Schema.ofRule rule).variables,
    name ∉ rule.premises.flatMap LanguageDef.Source.premiseForAllParams)
include covered quantified

/-- **The inferred sorts of a rule are principal at its candidates**: a typing at a candidate, its premises typed in
its scope over the variables of its premises, with any context that keeps the declarations, agrees with the inferred
context on every variable, those local to quantified bodies too. -/
theorem inferRuleTypeContext_principal (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {inferred : List (String × TypeExpr)}
    (computed : inferRuleTypeContext language signatures rule = .ok inferred)
    {context : List (String × TypeExpr)}
    (keeps : ∀ name declared, FreeTypeContext.ofList rule.typeContext name = some declared →
      FreeTypeContext.ofList context name = some declared)
    {scope : BinderScope} {type : TypeExpr} (candidate : type ∈ ruleCandidates language rule)
    (typed : RuleTyping language { rule with typeContext := context } scope type)
    (premisesTyped : ∀ premise ∈ rule.premises, ∃ binders,
      PremiseTyping language signatures scope (premiseContext { rule with typeContext := context }) binders premise) :
    ∀ name ∈ (Schema.ofRule rule).variables,
      FreeTypeContext.ofList context name = FreeTypeContext.ofList inferred name := by
  have agree := inferTypeContext_principal valid choice (fun _ _ lookup => lookup) covered computed
    (context := premiseContext { rule with typeContext := context })
    (fun name member sort lookup => by
      rw [ofList_premiseContext (rule := { rule with typeContext := context }) (quantified name member)]
      exact keeps name sort lookup)
    candidate (schemaTyping_of_ruleTyping typed premisesTyped)
  intro name member
  rw [← ofList_premiseContext (rule := { rule with typeContext := context }) (quantified name member)]
  exact agree name member

/-- **The inferred sorts type a rule wherever it is typable**: a typing at a candidate, its premises typed in its
scope over the variables of its premises, with any context that keeps the declarations, is a typing with the
inferred context, at the same scope and sort, its premises at the same binders. -/
theorem inferRuleTypeContext_sound (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {inferred : List (String × TypeExpr)}
    (computed : inferRuleTypeContext language signatures rule = .ok inferred)
    {context : List (String × TypeExpr)}
    (keeps : ∀ name declared, FreeTypeContext.ofList rule.typeContext name = some declared →
      FreeTypeContext.ofList context name = some declared)
    {scope : BinderScope} {type : TypeExpr} (candidate : type ∈ ruleCandidates language rule)
    (typed : RuleTyping language { rule with typeContext := context } scope type)
    (premisesTyped : ∀ premise ∈ rule.premises, ∃ binders,
      PremiseTyping language signatures scope (premiseContext { rule with typeContext := context }) binders premise) :
    RuleTyping language { rule with typeContext := inferred } scope type ∧
      ∀ premise ∈ rule.premises, ∀ binders,
        PremiseTyping language signatures scope (premiseContext { rule with typeContext := context }) binders
            premise →
          PremiseTyping language signatures scope (premiseContext { rule with typeContext := inferred }) binders
            premise := by
  have agree := inferRuleTypeContext_principal covered quantified valid choice computed keeps candidate typed
    premisesTyped
  have premiseAgree : ∀ name ∈ (Schema.ofRule rule).variables,
      FreeTypeContext.ofList (premiseContext { rule with typeContext := inferred }) name =
        FreeTypeContext.ofList (premiseContext { rule with typeContext := context }) name := by
    intro name member
    rw [ofList_premiseContext (rule := { rule with typeContext := inferred }) (quantified name member),
      ofList_premiseContext (rule := { rule with typeContext := context }) (quantified name member)]
    exact (agree name member).symm
  refine ⟨ruleTyping_congr typed fun name member => ?_,
    fun premise member _ premiseTyped => premiseTyping_congr premiseTyped fun name inside =>
      premiseAgree name (premiseTypedVariables_subset member inside)⟩
  rw [ofList_instanceContext_of_side (rule := { rule with typeContext := inferred }) member,
    ofList_instanceContext_of_side (rule := { rule with typeContext := context }) member]
  exact premiseAgree name (mem_variables_of_side member)

/-- **A rule refused as ill-sorted or undetermined has no typing at a candidate**, its premises typed in its scope over
the variables of its instances, with any context that keeps the declarations: such a typing types the premises over
the variables of the premises too (`PremiseTyping.mono`). -/
theorem inferRuleTypeContext_untyped (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {reason : SortInferenceError}
    (refused : inferRuleTypeContext language signatures rule = .error reason)
    (notAmbiguous : ∀ first second, reason ≠ .ambiguous first second) {context : List (String × TypeExpr)}
    (keeps : ∀ name declared, FreeTypeContext.ofList rule.typeContext name = some declared →
      FreeTypeContext.ofList context name = some declared)
    {scope : BinderScope} {type : TypeExpr} (candidate : type ∈ ruleCandidates language rule) :
    ¬ (RuleTyping language { rule with typeContext := context } scope type ∧
      ∀ premise ∈ rule.premises, ∃ binders,
        PremiseTyping language signatures scope (instanceContext { rule with typeContext := context }) binders
          premise) :=
  fun ⟨typed, premisesTyped⟩ => inferTypeContext_untyped valid choice (fun _ _ lookup => lookup) covered refused
    notAmbiguous (context := premiseContext { rule with typeContext := context })
    (fun name member sort lookup => by
      rw [ofList_premiseContext (rule := { rule with typeContext := context }) (quantified name member)]
      exact keeps name sort lookup)
    candidate (schemaTyping_of_ruleTyping typed fun premise member =>
      (premisesTyped premise member).imp fun _ premiseTyped =>
        premiseTyped.mono fun _ _ => instanceContext_premiseContext)

end Rules

/-- **What a rule's inferred context is**: it keeps the declarations and gives every variable of the rule a sort; at
its candidate sort, it is the context of every reading. -/
theorem inferRuleTypeContext_sorted {rule : RewriteRule} {inferred : List (String × TypeExpr)}
    (computed : inferRuleTypeContext language signatures rule = .ok inferred) :
    (∀ name declared, FreeTypeContext.ofList rule.typeContext name = some declared →
      FreeTypeContext.ofList inferred name = some declared) ∧
    (∀ name ∈ (Schema.ofRule rule).variables, (FreeTypeContext.ofList inferred name).isSome = true) ∧
    ∀ type ∈ ruleCandidates language rule, ∀ reading,
      .ok reading ∈ readingsAt language (signatureSorts signatures) (Schema.ofRule rule) type → reading = inferred :=
  let ⟨keeps, sorted, readings, _⟩ := inferTypeContext_sorted computed
  ⟨keeps, sorted, readings⟩

end Typings

end Mettapedia.GSLT.LanguageDef.SchemaSortInference

#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.schemaReading_typed
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.readingsAt_typed
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferTypeContext_principal
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferTypeContext_untyped
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferTypeContext_sorted
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferEquationTypeContext_principal
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferEquationTypeContext_untyped
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferRuleTypeContext_principal
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferRuleTypeContext_sound
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferRuleTypeContext_untyped
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.mem_ruleCandidates
#print axioms Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferRuleTypeContext_sorted
