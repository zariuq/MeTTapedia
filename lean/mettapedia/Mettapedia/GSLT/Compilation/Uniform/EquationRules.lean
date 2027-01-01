module

public import Mettapedia.GSLT.Compilation.Uniform.DemandRules
public import Mettapedia.GSLT.Compilation.Uniform.CollectionLaws
public import Mettapedia.GSLT.Compilation.Uniform.ObjectClauses
public import Mettapedia.GSLT.Compilation.Uniform.EquationSorts
public import Mettapedia.GSLT.Compilation.Uniform.DeclaredTriples
public import Mettapedia.GSLT.LanguageDef.EquationSemantics
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation

/-!
# Equations as clauses at typed places

Many-sorted equational logic replaces only at a position of the equation's sort. The compiled relation of one equation
step reads a **place** — a binder context, a type, and a term at them (`placeRow`) — beside the relation of steps:

* **congruence** (`congruenceClauses`): one clause per typed parameter of each constructor carries an equation step into
  that argument at the parameter's type and the application's binder context (`argumentClause`). A bare collection
  clause asks for a move at the selected element's type (`carrierClause`). Readback of this erased row relies on
  the unique element sort at its kind and category. The body of a binder is at the binder's domain before the
  context, and an element of a collection of a collection type is at its element type (`frameClauses`). There is no
  clause for an explicit substitution: object terms have none. The congruence reads the encoding of terms, so it is the
  grammar's, for every language;
* **generators at sorts** (`equationClauses`): each orientation of an equation is a triple, like a rule, which
  instantiates the produced side by the capture convention, lifting a value captured outside a binder to its use under
  it, and has its converse, which reads an instance of the produced side back, lowering what the triple lifted. Each orientation
  is read only at the sorts at which it, read as a rule, is typed (`EquationSorts.orientationSorts`), and only when it
  binds every variable of its instances (`EquationSorts.bindsDeclared`): an orientation that leaves one unbound has no
  instance whose values are object terms. An orientation that would move a value out from under a binder is typed
  nowhere; its direction is the other orientation's converse, whose lowering fails exactly when the value uses the bound
  index. A triple keeps the binder representation of what it replaces (`sortedTriple`). Taken back, the names of the
  matched side that the other side lacks are chosen over a supply of labels, and the term read back is guarded to be an
  object term of the place (`sortedConverse`, `ObjectClauses.placedObject_iff`): so a chosen value is an object term of
  its declared type at its scope over the place's context. An equation neither of whose sides determines its sort is
  refused (`Refusal.equationSort`), an equation no orientation of which is typed at the sorts its sides determine is
  refused (`Refusal.equationUntyped`), and so is an equation each typed orientation of which leaves a variable unbound
  (`Refusal.equationUnbound`): every equation of a compiled language is typed (`clausesOf_typed`) and has a generator
  clause in the program (`clausesOf_generates`). Only the orientations with clauses (`orientationEmitted`) are read,
  so the shape of an orientation typed nowhere, or leaving a variable unbound, is never checked;
* **laws at sorts** (`lawStepClause`): the laws of bags and sets hold at every type, those of a collection algebra only
  at the algebra's category (`CollectionLaws.law_sound`, `CollectionLaws.law_complete`).

A run moves along one relation (`moves`), a step or an equation step of the term at its place, staying at the place
(`derives_move_iff`).

The structural theorems here are the congruence read both ways: a derivation at a place is a generator clause at a typed
place of the term (`derivesAt_inContext`), and a derivation at a typed place is one at every place above it in an object
term (`complete_inContext`). What the generator clauses derive at their places, and so what the relation and the run
derive on object terms, is in `TypedEquations`: exactly the typed-place sorted equation steps either way, and the moves
of the sorted GSLT.

**Which theory the compiler implements.** The compiled relation implements the typed-place theory
(`EquationSemantics.SortedEquationContextStep`), not the permissive equation theory of unsorted presentations
(`ReferenceStep.EquationStep`), which places a generator wherever one of its sides matches. The permissive theory stays
the reference for unsorted presentations, but no compiled program implements it: its steps leave the carrier of object
terms (`TypedEquationsControls`), and an equation of an untyped presentation has no sort, so the compiler refuses
it. The correspondence on data of the permissive theory is restated on the typed carrier, in `TypedEquations`.

Rules and equations may hold binders, their other sides instantiated by the capture convention, and quantified
premises, whose clauses the program holds beside them (`quantifiedPremiseClauses`, `equationQuantifiedClauses`).
Premises are read as the source reads them, at the names bound before each: a name nothing has bound yet stands for
itself, in a step premise's source, a freshness condition, a query's request and a quantified premise's collection, and
in a rule's right side. A query asks for the rows of its arguments read so, a bag or set rest nothing has bound yet left
open in the request and one bound before spliced in, and matches its arguments against the row it gets, bags and sets
in any order; a step premise's target is matched so against what its source steps to. Controls of rules:
`literalStep_needs_the_name`, `unboundFresh_steps`, `unboundFresh_reads_the_name`, `everyUnbound_never_fires`,
`calling_steps`, `calling_needs_the_guard`, `bounding_steps`, `stripping_steps`, `unboundEq_unlawful`, `taking_steps`,
`taking_needs_the_element`. Controls of laws at a place: `souping_reorders`, `parallel_absorbs`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.EquationRules

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel matchPattern_sound matchPattern_iff_matchRel)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar BindingsValued)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines (unknowns)
open RuleSyntax.ComputedConditions (Relations RuleWithCondition Condition relationGraph programSystem specialized
  rows relationCorrespondence)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step StepValid PremisesValid PremiseValid)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness EquationStep
  AuthoredEquation Generator captureSitesOf stepDepth stepEndpoints applyBindingsMoved? bodySites)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.PatternCode (collectionCode)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RuleTyping)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (DeclaredTyping)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (rootSorts orientationScope)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance readsRaw
  no_derivedInstance_of_no_derived_laws)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType ElementsHaveType ArgumentsHaveTypes TypedAt parameterType?
  isObjectPattern MatchesParameterRepresentation UsesBareCollection matchesParameterRepresentation_abstractionNamed_iff
  matchesParameterRepresentation_multiAbstractionNamed_iff
  CollectionChoiceDeterministic FreeTypeContext hasType_apply_inversion hasType_collection_inversion)
open RootRewritesOnTheStep (labelCode symTerm appTerm encode encodeList optionRow namesRow numeral unknowns_appTerm
  unknowns_symTerm)
open OrderedMatching (isData isDataList isDataList_iff names)
open OrderedRows (lower? lowerThen? unknowns_lower unknowns_lowerThen)
open QueryPremises (DataRows)
open StepPremises (Flows Hold TripleShape triple_data OpenRows openQueries SplicesClose TripleCloses kindedRests)
open MatchesAndInstances (vectorRests)
open DemandTransformation (Goal Clause goalHolds goalInputs goalUnknowns boundAt DerivesAt Derives derives_of_clause
  runRules AtRow Moves bagSystem pick)
open DemandRules (premiseRelations stepRelation tripleClause tripleClause_relation converseClause
  converseClause_relation premiseGoals premiseGoal tripleChecked tripleChecked_spec ruleClauses ruleClauses_spec
  RuleClauses Refusal triple_sound triple_complete converse_sound converse_complete step_of_derivesAt
  derives_step_iff ForAllClauses QuantifiedPresent premisesQuantified derivesAt_unfolds quantifiedPremiseClauses
  quantifiedPremiseClauses_relation quantifiedClauses quantifiedClauses_present quantifiedClauses_moded
  quantifiedClauses_origin quantified_relation TripleWithin freeNames)
open CollectionMatching (CollectionProgram pickClauses wrapClauses insertClauses unwrapClauses pickRelation
  wrapRelation insertRelation unwrapRelation)
open CollectionLaws (lawRelation LawProgram derivedInstance_data)
open TypingClauses (typeRow contextRow typeRowTerm constRowTerm arrowRowTerm binderRowTerm collectionRowTerm
  replicateRelation)
open PatternRows (encode_apply_inv encode_lambda_inv encode_multiLambda_inv encode_subst_inv encode_collection_inv
  encodeList_cons_inv)

/-! ## Places -/

/-- **The row of a term at a place**: the place's binder context, its type, and the term. -/
def placeRow (bound : List TypeExpr) (type : TypeExpr) (term : Pattern) : Expr :=
  .app (contextRow bound) (.app (typeRow type) (encode term))

/-- The row of the elements of a collection at the place of each element. -/
def placeListRow (bound : List TypeExpr) (type : TypeExpr) (terms : List Pattern) : Expr :=
  .app (contextRow bound) (.app (typeRow type) (encodeList terms))

/-- The row pattern of a term at a place. -/
def placeTerm (context type term : Tm) : Tm := appTerm context (appTerm type term)

@[simp] theorem inst_placeTerm (θ : ℕ → Expr) (context type term : Tm) :
    inst θ (placeTerm context type term) = .app (inst θ context) (.app (inst θ type) (inst θ term)) := by
  simp [placeTerm]

@[simp] theorem unknowns_placeTerm (context type term : Tm) :
    unknowns (placeTerm context type term) = unknowns context ++ (unknowns type ++ unknowns term) := by
  simp [placeTerm]

theorem placeRow_inj {bound bound' : List TypeExpr} {type type' : TypeExpr} {term term' : Pattern}
    (same : placeRow bound type term = placeRow bound' type' term') :
    bound = bound' ∧ type = type' ∧ term = term' := by
  simp only [placeRow, Expr.app.injEq] at same
  exact ⟨TypingClauses.contextRow_injective same.1, TypingClauses.typeRow_injective same.2.1,
    RootRewritesOnTheStep.encode_injective same.2.2⟩

/-! ## Types as row patterns -/

@[simp] theorem inst_typeRowTerm_eq (θ : ℕ → Expr) (type : TypeExpr) : inst θ (typeRowTerm type) = typeRow type := by
  simp [TypingClauses.typeRow]

@[simp] theorem inst_constRowTerm (θ : ℕ → Expr) (name : String) :
    inst θ (constRowTerm name) = .app (.sym 1) (.sym (labelCode name)) := by
  simp [constRowTerm]

@[simp] theorem inst_arrowRowTerm (θ : ℕ → Expr) (domain codomain : Tm) :
    inst θ (arrowRowTerm domain codomain) =
      .app (.sym 2) (.app (.sym 3) (.app (inst θ domain) (.app (inst θ codomain) (.sym 0)))) := by
  simp [arrowRowTerm]

@[simp] theorem inst_binderRowTerm (θ : ℕ → Expr) (body : Tm) :
    inst θ (binderRowTerm body) = .app (.sym 2) (.app (.sym 4) (.app (inst θ body) (.sym 0))) := by
  simp [binderRowTerm]

@[simp] theorem inst_collectionRowTerm (θ : ℕ → Expr) (kind element : Tm) :
    inst θ (collectionRowTerm kind element) =
      .app (.sym 2) (.app (inst θ kind) (.app (inst θ element) (.sym 0))) := by
  simp [collectionRowTerm]

@[simp] theorem unknowns_constRowTerm (name : String) : unknowns (constRowTerm name) = [] := by
  simp [constRowTerm]

/-! ## The clauses -/

/-- The relation of one equation step at a place: from a term at a place to a term. -/
def equationRelation : ℕ := 1

/-- The relation of one equation step in one element of a list, at the place of the elements. -/
def elementRelation : ℕ := 2

/-- The relation a run moves along: from a term at a place to a term at the same place. -/
def moveRelation : ℕ := 45

/-- The row pattern of a list of row patterns. -/
def listTerm : List Tm → Tm
  | [] => symTerm 0
  | t :: ts => appTerm t (listTerm ts)

/-- The row pattern of the arguments of an application with `arity` arguments, at the unknowns `0, …, arity - 1`,
the one at `index` replaced by `replacement`. -/
def argumentsTerm (arity index : ℕ) (replacement : Tm) : Tm :=
  listTerm ((List.range arity).map fun position => if position = index then replacement else .var position)

/-- **The row pattern of an argument of a parameter**, its body at `body`: the argument itself for a simple parameter;
for an abstraction, a binder without a name; for an abstraction of several names, a binder without names whose arity
is at `arity`. -/
def representationTerm : TermParam → Tm → Tm → Tm
  | .simple _ _, _, body => body
  | .abstractionNamed _ _ _, _, body => appTerm (symTerm 3) (appTerm (symTerm 0) body)
  | .multiAbstractionNamed _ _ _, arity, body => appTerm (symTerm 4) (appTerm arity (appTerm (symTerm 0) body))

/-- **The clause of one equation step in an argument of a constructor**: the argument at `index` of an application of
`label`, which has `arity` arguments and the sort `category`, is at the application's binder context and at the type
`expected` of its parameter `parameter`, and is replaced by an argument of the parameter's representation. -/
def argumentClause (label category : String) (arity index : ℕ) (parameter : TermParam) (expected : TypeExpr) :
    Clause :=
  { relation := equationRelation,
    input := placeTerm (.var arity) (constRowTerm category)
      (appTerm (symTerm 2) (appTerm (symTerm (labelCode label)) (argumentsTerm arity arity (.var arity)))),
    output := appTerm (symTerm 2) (appTerm (symTerm (labelCode label))
      (argumentsTerm arity index (representationTerm parameter (.var (arity + 2)) (.var (arity + 1))))),
    body := [.ask equationRelation (placeTerm (.var arity) (typeRowTerm expected) (.var index))
      (representationTerm parameter (.var (arity + 2)) (.var (arity + 1)))] }

/-- The clauses of the arguments of a constructor rule: one for each parameter that has a type. -/
def argumentClauses (rule : GrammarRule) : List Clause :=
  (List.range rule.params.length).filterMap fun index =>
    rule.params[index]?.bind fun parameter =>
      (parameterType? parameter).map (argumentClause rule.label rule.category rule.params.length index parameter)

/-- Ask for an equation step at the selected element's type. The collection
row supplies its category and kind. Typing of the other elements comes from
the placement proof's assumption about the unique element type. -/
def carrierClause (kind : CollType) (element : TypeExpr) (category : String) : Clause :=
  { relation := equationRelation,
    input := placeTerm (.var 0) (constRowTerm category)
      (appTerm (symTerm 6) (appTerm (symTerm (collectionCode kind)) (appTerm (.var 1) (.var 2)))),
    output := appTerm (symTerm 6) (appTerm (symTerm (collectionCode kind)) (appTerm (.var 3) (.var 2))),
    body := [.ask elementRelation (placeTerm (.var 0) (typeRowTerm element) (.var 1)) (.var 3)] }

/-- The congruence clauses of a grammar rule: its bare collection's elements, or its typed parameters. -/
def ruleCongruenceClauses (rule : GrammarRule) : List Clause :=
  match TypingClauses.bareCarrier? rule with
  | some (kind, element) => [carrierClause kind element rule.category]
  | none => argumentClauses rule

/-- The clause of one equation step in the body of a binder, at the binder's domain before the context. -/
def lambdaClause : Clause :=
  { relation := equationRelation,
    input := placeTerm (.var 0) (arrowRowTerm (.var 1) (.var 2)) (appTerm (symTerm 3) (appTerm (.var 3) (.var 4))),
    output := appTerm (symTerm 3) (appTerm (.var 3) (.var 5)),
    body := [.ask equationRelation (placeTerm (appTerm (.var 1) (.var 0)) (.var 2) (.var 4)) (.var 5)] }

/-- The clause of one equation step in the body of a binder of several names, at as many copies of its domain before
the context. -/
def multiLambdaClause : Clause :=
  { relation := equationRelation,
    input := placeTerm (.var 0) (arrowRowTerm (binderRowTerm (.var 1)) (.var 2))
      (appTerm (symTerm 4) (appTerm (.var 3) (appTerm (.var 4) (.var 5)))),
    output := appTerm (symTerm 4) (appTerm (.var 3) (appTerm (.var 4) (.var 7))),
    body := [.ask replicateRelation (UnificationClauses.triple (.var 3) (.var 1) (.var 0)) (.var 6),
      .ask equationRelation (placeTerm (.var 6) (.var 2) (.var 5)) (.var 7)] }

/-- The clause of one equation step in an element of a collection of a collection type, at its element type. -/
def collectionClause : Clause :=
  { relation := equationRelation,
    input := placeTerm (.var 0) (collectionRowTerm (.var 1) (.var 2))
      (appTerm (symTerm 6) (appTerm (.var 1) (appTerm (.var 3) (.var 4)))),
    output := appTerm (symTerm 6) (appTerm (.var 1) (appTerm (.var 5) (.var 4))),
    body := [.ask elementRelation (placeTerm (.var 0) (.var 2) (.var 3)) (.var 5)] }

/-- The clause of one equation step in the first element of a list. -/
def headClause : Clause :=
  { relation := elementRelation, input := placeTerm (.var 0) (.var 1) (appTerm (.var 2) (.var 3)),
    output := appTerm (.var 4) (.var 3),
    body := [.ask equationRelation (placeTerm (.var 0) (.var 1) (.var 2)) (.var 4)] }

/-- The clause of one equation step in a later element of a list. -/
def tailClause : Clause :=
  { relation := elementRelation, input := placeTerm (.var 0) (.var 1) (appTerm (.var 2) (.var 3)),
    output := appTerm (.var 2) (.var 4),
    body := [.ask elementRelation (placeTerm (.var 0) (.var 1) (.var 3)) (.var 4)] }

/-- The congruence clauses of binders, collections of a collection type, and lists. -/
def frameClauses : List Clause := [lambdaClause, multiLambdaClause, collectionClause, headClause, tailClause]

/-- **The congruence clauses of a language**: one equation step in the body of a binder, in an element of a collection,
and in each typed parameter of each constructor, each at the place its grammar gives it. -/
def congruenceClauses (language : LanguageDef.Source) : List Clause :=
  frameClauses ++ language.terms.flatMap ruleCongruenceClauses

/-- An unknown that a clause does not use. -/
def freshUnknown (c : Clause) : ℕ :=
  (unknowns c.input ++ unknowns c.output ++ c.body.flatMap goalUnknowns).foldr max 0 + 1

/-- **A clause read at a sort**: its input is read at a place of the sort, the place's binder context at an unknown
the clause does not use, and the goals `guards`, which may read that unknown, follow its own. -/
def atSort (type : TypeExpr) (c : Clause) (guards : ℕ → List Goal) : Clause :=
  { relation := c.relation, input := placeTerm (.var (freshUnknown c)) (typeRowTerm type) c.input,
    output := c.output, body := c.body ++ guards (freshUnknown c) }

/-- The goal that a replacement keeps the binder representation of the term it replaces. -/
def compatibleGoal (redex contractum : Tm) : Goal :=
  .ask ObjectClauses.compatibleRelation (appTerm redex contractum) (symTerm 0)

/-- **An orientation at a sort**: its triple, guarded so that the replacement keeps the binder representation. -/
def sortedTriple (type : TypeExpr) (c : Clause) : Clause :=
  atSort type c fun _ => [compatibleGoal c.input c.output]

/-- **An orientation taken back at a sort**: its converse, guarded so that the term it reads back, whose chosen values
are not read off the instance, is an object term of the place, and is replaced keeping the binder representation. -/
def sortedConverse (type : TypeExpr) (c : Clause) : Clause :=
  atSort type c fun context =>
    [compatibleGoal c.output c.input,
      .ask ObjectClauses.objectRelation (appTerm (.var context) c.output) (symTerm 0),
      .ask TypingClauses.typedRelation (appTerm (.var context) (appTerm c.output (typeRowTerm type))) (symTerm 0)]

/-- **Whether an orientation of an equation has clauses**: it binds the variables of its instances and is typed at a
sort its sides determine. An orientation that leaves a variable unbound has no instance whose values are object terms,
and one typed nowhere has no sorted instance; the compiler reads neither. -/
def orientationEmitted (language : LanguageDef.Source) (equation : Equation) (orientation : Orientation) : Bool :=
  EquationSorts.bindsDeclared (orientedRule equation orientation) &&
    !(EquationSorts.orientationSorts language equation orientation).isEmpty

theorem orientationEmitted_of {language : LanguageDef.Source} {equation : Equation} {orientation : Orientation}
    {type : TypeExpr} (binds : EquationSorts.bindsDeclared (orientedRule equation orientation) = true)
    (member : type ∈ EquationSorts.orientationSorts language equation orientation) :
    orientationEmitted language equation orientation = true := by
  simp only [orientationEmitted, binds, Bool.true_and, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact List.ne_nil_of_mem member

/-- **The triple of an orientation of an equation**: for an equation the ordinary matcher reads, its clause by the
capture convention; for one with a binding declaration, its clause under the declaration. -/
def orientationTriple (equation : Equation) (orientation : Orientation) : Option Clause :=
  if readsRaw equation then
    tripleClause equationRelation (orientedRule equation orientation).left (orientedRule equation orientation).right
      equation.premises
  else
    match (orientedRule equation orientation).bindings with
    | some spec => DeclaredTriples.declaredTriple equationRelation (orientedRule equation orientation) spec
    | none => none

/-- **The converse of an orientation of an equation**: for an equation the ordinary matcher reads, its converse clause
by the capture convention; for one with a binding declaration, its converse clause under the declaration. -/
def orientationConverse (equation : Equation) (orientation : Orientation) : Option Clause :=
  if readsRaw equation then
    converseClause equationRelation (orientedRule equation orientation).left (orientedRule equation orientation).right
      equation.premises
  else
    match (orientedRule equation orientation).bindings with
    | some spec => DeclaredTriples.declaredConverse equationRelation (orientedRule equation orientation) spec
    | none => none

/-- **Whether the clauses under its binding declaration read an orientation** (`DeclaredTriples.declaredReads`). -/
def orientationDeclaredReads (equation : Equation) (orientation : Orientation) : Bool :=
  match (orientedRule equation orientation).bindings with
  | some spec => DirectLeftMatching.admits (orientedRule equation orientation) &&
      DeclaredTriples.declaredReads (orientedRule equation orientation) spec
  | none => false

/-- **The clauses of one orientation of an equation, read as its rule, at its sorts**: its triple and its converse
at each sort at which the orientation is typed, for an equation the ordinary matcher reads checked for the shapes the
compiler reads them in, for one with a binding declaration read under it when its clauses read it
(`orientationDeclaredReads`), refused by name (`declaredBinding`) otherwise; none for an orientation without clauses
(`orientationEmitted`), whose shape is not read. -/
def orientationClauses (language : LanguageDef.Source) (equation : Equation) (orientation : Orientation) :
    Except Refusal (List Clause) :=
  if orientationEmitted language equation orientation then
    if readsRaw equation then
      match tripleChecked tripleClause equationRelation equation.name (orientedRule equation orientation).left
          (orientedRule equation orientation).right equation.premises,
        tripleChecked converseClause equationRelation equation.name (orientedRule equation orientation).left
          (orientedRule equation orientation).right equation.premises with
      | .ok triple, .ok converse => .ok ((EquationSorts.orientationSorts language equation orientation).flatMap
          fun type => [sortedTriple type triple, sortedConverse type converse])
      | .error reason, _ => .error reason
      | .ok _, .error reason => .error reason
    else if orientationDeclaredReads equation orientation then
      match orientationTriple equation orientation, orientationConverse equation orientation with
      | some triple, some converse => .ok ((EquationSorts.orientationSorts language equation orientation).flatMap
          fun type => [sortedTriple type triple, sortedConverse type converse])
      | _, _ => .error (.declaredBinding equation.name)
    else .error (.declaredBinding equation.name)
  else .ok []

/-- **The clauses of an equation**: each orientation is a triple, matching one side and instantiating the other
by the capture convention, with its converse, which reads the instance back; both are read at each sort at which the orientation
is typed. Read by the capture convention, a value captured outside a binder is lifted under it, and the converse lowers
what the triple lifted and chooses over the supply what the instance does not determine; an orientation that would move
a value out from under a binder is typed nowhere, and the other orientation's converse reads it, through the lowering,
which holds exactly when the value does not use the bound index. Read under a binding declaration, each occurrence of a
metavariable is the renaming of its value its arguments give, and the converse reads the value back as a preimage.
Refused by the equation's name when neither side determines its sort, when no orientation is typed at the sorts its
sides determine, when the shape of an orientation with clauses is outside the compiler, or when each typed orientation
leaves a variable of its instances unbound: no equation is compiled to no generator. -/
def equationClauses (language : LanguageDef.Source) (equation : Equation) : Except Refusal (List Clause) :=
  if (rootSorts language equation.typeContext equation.left).isNone &&
      (rootSorts language equation.typeContext equation.right).isNone then .error (.equationSort equation.name)
  else if (EquationSorts.orientationSorts language equation .forward).isEmpty &&
      (EquationSorts.orientationSorts language equation .reverse).isEmpty then
    .error (.equationUntyped equation.name)
  else
    match orientationClauses language equation .forward, orientationClauses language equation .reverse with
    | .ok forward, .ok reverse =>
        match forward ++ reverse with
        | [] => .error (.equationUnbound equation.name)
        | c :: cs => .ok (c :: cs)
    | .error reason, _ => .error reason
    | .ok _, .error reason => .error reason

/-- The clauses of some equations, in their order. -/
def allEquationClauses (language : LanguageDef.Source) : List Equation → Except Refusal (List Clause)
  | [] => .ok []
  | equation :: equations =>
      match equationClauses language equation, allEquationClauses language equations with
      | .ok here, .ok later => .ok (here ++ later)
      | .error reason, _ => .error reason
      | .ok _, .error reason => .error reason

/-- **The clause of the laws**: an instance of a law at the type of the place, in either direction, is one equation
step. -/
def lawStepClause : Clause :=
  { relation := equationRelation, input := placeTerm (.var 0) (.var 1) (.var 2), output := .var 3,
    body := [.ask lawRelation (appTerm (.var 1) (.var 2)) (.var 3)] }

/-- **The clauses that decide the laws**: typing (with unification and telling unknowns apart), the guards of bags
and sets, lists, and the laws themselves. -/
def lawProgramClauses (language : LanguageDef.Source) : List Clause :=
  TypingClauses.typingClauses ++ TypingClauses.grammarClauses language ++ UnificationClauses.unificationClauses ++
    TypingClauses.differClauses ++ [TypingClauses.typedClause] ++ CollectionLaws.guardClauses language ++
    CollectionLaws.listClauses ++ CollectionLaws.lawClauses language

/-- The move of a run by a step: the term at a place steps, and stays at the place. -/
def stepMoveClause : Clause :=
  { relation := moveRelation, input := placeTerm (.var 0) (.var 1) (.var 2),
    output := placeTerm (.var 0) (.var 1) (.var 3), body := [.ask stepRelation (.var 2) (.var 3)] }

/-- The move of a run by an equation step at the place. -/
def equationMoveClause : Clause :=
  { relation := moveRelation, input := placeTerm (.var 0) (.var 1) (.var 2),
    output := placeTerm (.var 0) (.var 1) (.var 3),
    body := [.ask equationRelation (placeTerm (.var 0) (.var 1) (.var 2)) (.var 3)] }

/-- The clauses of the moves of a run. -/
def moveClauses : List Clause := [stepMoveClause, equationMoveClause]

/-- The clauses of collections: picking, wrapping, inserting, unwrapping. -/
def collectionClauses : List Clause := pickClauses ++ wrapClauses ++ insertClauses ++ unwrapClauses

/-- The clauses of the quantified premises of equations, in each orientation that has clauses. -/
def equationQuantifiedClauses (language : LanguageDef.Source) (equations : List Equation) : List Clause :=
  equations.flatMap fun e =>
    (if orientationEmitted language e .forward then quantifiedClauses e.left e.premises else []) ++
      (if orientationEmitted language e .reverse then quantifiedClauses e.right e.premises else [])

theorem mem_equationQuantifiedClauses {language : LanguageDef.Source} {equations : List Equation} {c : Clause} :
    c ∈ equationQuantifiedClauses language equations ↔ ∃ e ∈ equations, ∃ orientation,
      orientationEmitted language e orientation = true ∧
        c ∈ quantifiedClauses (orientedRule e orientation).left e.premises := by
  simp only [equationQuantifiedClauses, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨e, eIn, forward | backward⟩
    · split at forward
      · exact ⟨e, eIn, .forward, ‹_›, forward⟩
      · exact absurd forward List.not_mem_nil
    · split at backward
      · exact ⟨e, eIn, .reverse, ‹_›, backward⟩
      · exact absurd backward List.not_mem_nil
  · rintro ⟨e, eIn, orientation, emitted, inside⟩
    cases orientation
    · exact ⟨e, eIn, .inl (by rw [ite_eq_left emitted]; exact inside)⟩
    · exact ⟨e, eIn, .inr (by rw [ite_eq_left emitted]; exact inside)⟩

/-- **The clauses of a language**: its rules, the clauses of collections, of scopes, of lowering, of quantified
premises, of data over a supply and of the moves of a run; and when its presentation has equations or laws, the
orientations of the equations at their sorts, the congruence clauses of its grammar, the clause of the laws, the clauses
that decide them, those of object terms, and those of renamings, which the orientations under binding declarations
ask. The supply is given with a run; it does not change what the compiler
refuses. -/
def clausesOf (language : LanguageDef.Source) (supply : List String) : Except Refusal (List Clause) :=
  match ruleClauses language.rewrites, allEquationClauses language language.equations with
  | .ok rules, .ok equations =>
      .ok (rules ++ collectionClauses ++ ScopeClauses.scopeClauses ++
        (ScopeClauses.lowerClauses ++ ScopeClauses.abstractClauses) ++
        (quantifiedPremiseClauses language.rewrites ++ equationQuantifiedClauses language language.equations) ++
        (DataClauses.dataClauses ++ DataClauses.supplyClauses supply) ++ moveClauses ++
        if language.isEquationFree then [] else
          equations ++ congruenceClauses language ++ lawStepClause :: lawProgramClauses language ++
            ObjectClauses.objectClauses ++ RenamingClauses.renamingClauses)
  | .error reason, _ => .error reason
  | .ok _, .error reason => .error reason

/-- The relations a run moves along. -/
def moves : List ℕ := [moveRelation]

/-- **The compiler**: the run of the clauses of the language's canonical presentation, whose binders carry no display
names (`LanguageDef.Source.eraseBinderMetadata`). -/
def compile (language : LanguageDef.Source) (supply : List String) :
    Except Refusal (List (RuleWithCondition ℕ Tm)) :=
  (clausesOf language.eraseBinderMetadata supply).map fun program => runRules program moves

/-! ## Modes and relations of the clauses -/

theorem inst_listTerm (θ : ℕ → Expr) : ∀ ts : List Tm, inst θ (listTerm ts) = UnificationClauses.listRow (ts.map (inst θ))
  | [] => rfl
  | t :: ts => by simp [listTerm, UnificationClauses.listRow, inst_listTerm θ ts]

theorem unknowns_listTerm : ∀ ts : List Tm, unknowns (listTerm ts) = ts.flatMap unknowns
  | [] => rfl
  | t :: ts => by simp [listTerm, unknowns_listTerm ts]

theorem mem_unknowns_argumentsTerm {arity index x : ℕ} {replacement : Tm} :
    x ∈ unknowns (argumentsTerm arity index replacement) ↔
      ∃ position < arity, (position = index ∧ x ∈ unknowns replacement) ∨ (position ≠ index ∧ x = position) := by
  simp only [argumentsTerm, unknowns_listTerm, List.flatMap_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨position, below, inside⟩
    refine ⟨position, below, ?_⟩
    by_cases same : position = index
    · exact .inl ⟨same, by simpa [same] using inside⟩
    · exact .inr ⟨same, by simpa [same, RuleSyntax.Machines.unknowns] using inside⟩
  · rintro ⟨position, below, ⟨same, inside⟩ | ⟨other, rfl⟩⟩
    · exact ⟨position, below, by simpa [same] using inside⟩
    · exact ⟨x, below, by simp [other]⟩

theorem unknowns_representationTerm (parameter : TermParam) (arity body : ℕ) :
    ∀ x ∈ unknowns (representationTerm parameter (.var arity) (.var body)), x = arity ∨ x = body := by
  intro x inside
  cases parameter <;> simp [representationTerm, RuleSyntax.Machines.unknowns] at inside <;> omega

theorem argumentClause_moded (label category : String) {arity index : ℕ} (inside : index < arity)
    (parameter : TermParam) (expected : TypeExpr) :
    DemandTransformation.Moded (argumentClause label category arity index parameter expected) := by
  have inputHas : ∀ position < arity,
      position ∈ unknowns (argumentClause label category arity index parameter expected).input := by
    intro position below
    simp only [argumentClause, unknowns_placeTerm, unknowns_appTerm, unknowns_symTerm, List.nil_append,
      List.mem_append]
    exact .inr (.inr (mem_unknowns_argumentsTerm.mpr ⟨position, below, .inr ⟨by omega, rfl⟩⟩))
  refine DemandTransformation.moded_of_inputsBound (.cons ?_ (.nil _)) ?_
  · intro x member
    simp only [DemandTransformation.goalInputs, unknowns_placeTerm, TypingClauses.unknowns_typeRowTerm,
      List.nil_append, List.mem_append] at member
    rcases member with same | same
    · have : x = arity := by simpa [RuleSyntax.Machines.unknowns] using same
      subst this
      simp [argumentClause, RuleSyntax.Machines.unknowns]
    · have : x = index := by simpa [RuleSyntax.Machines.unknowns] using same
      subst this
      exact inputHas x inside
  · intro x member
    simp only [argumentClause, unknowns_appTerm, unknowns_symTerm, List.nil_append] at member
    obtain ⟨position, below, ⟨-, inRepresentation⟩ | ⟨-, rfl⟩⟩ := mem_unknowns_argumentsTerm.mp member
    · refine List.mem_append_right _ ?_
      simp only [argumentClause, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        DemandTransformation.goalUnknowns, List.mem_append]
      exact .inr inRepresentation
    · exact List.mem_append_left _ (inputHas x below)

theorem mem_argumentClauses {rule : GrammarRule} {c : Clause} :
    c ∈ argumentClauses rule ↔ ∃ index parameter expected, rule.params[index]? = some parameter ∧
      parameterType? parameter = some expected ∧
        c = argumentClause rule.label rule.category rule.params.length index parameter expected := by
  simp only [argumentClauses, List.mem_filterMap, List.mem_range, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨index, -, parameter, found, expected, typed, rfl⟩
    exact ⟨index, parameter, expected, found, typed, rfl⟩
  · rintro ⟨index, parameter, expected, found, typed, rfl⟩
    exact ⟨index, (List.getElem?_eq_some_iff.mp found).1, parameter, found, expected, typed, rfl⟩

theorem carrierClause_moded (kind : CollType) (element : TypeExpr) (category : String) :
    DemandTransformation.Moded (carrierClause kind element category) :=
  DemandTransformation.moded_of_inputsBound
    (.cons (by simp [carrierClause, DemandTransformation.goalInputs]) (.nil _))
    (by simp [carrierClause, DemandTransformation.goalUnknowns])

theorem frameClauses_moded : ∀ c ∈ frameClauses, DemandTransformation.Moded c := by
  intro c inside
  simp only [frameClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl <;> exact DemandTransformation.moded_of_check (by decide)

theorem congruenceClauses_moded (language : LanguageDef.Source) :
    ∀ c ∈ congruenceClauses language, DemandTransformation.Moded c := by
  intro c inside
  rcases List.mem_append.mp inside with inFrames | inRules
  · exact frameClauses_moded c inFrames
  · obtain ⟨rule, -, member⟩ := List.mem_flatMap.mp inRules
    unfold ruleCongruenceClauses at member
    split at member
    · rename_i kind element _
      rw [List.mem_singleton.mp member]
      exact carrierClause_moded kind element rule.category
    · obtain ⟨index, parameter, expected, found, -, rfl⟩ := mem_argumentClauses.mp member
      exact argumentClause_moded rule.label rule.category (List.getElem?_eq_some_iff.mp found).1 parameter expected

theorem congruenceClauses_relation {language : LanguageDef.Source} {c : Clause} (inside : c ∈ congruenceClauses language) :
    c.relation = equationRelation ∨ c.relation = elementRelation := by
  rcases List.mem_append.mp inside with inFrames | inRules
  · simp only [frameClauses, List.mem_cons, List.not_mem_nil, or_false] at inFrames
    rcases inFrames with rfl | rfl | rfl | rfl | rfl <;> simp [lambdaClause, multiLambdaClause, collectionClause,
      headClause, tailClause]
  · obtain ⟨rule, -, member⟩ := List.mem_flatMap.mp inRules
    unfold ruleCongruenceClauses at member
    split at member
    · rw [List.mem_singleton.mp member]
      exact .inl rfl
    · obtain ⟨_, _, _, _, -, rfl⟩ := mem_argumentClauses.mp member
      exact .inl rfl

theorem freshUnknown_input {c : Clause} {x : ℕ} (inside : x ∈ unknowns c.input) : x < freshUnknown c := by
  have bounded : ∀ (list : List ℕ), x ∈ list → x ≤ list.foldr max 0 := by
    intro list member
    induction list with
    | nil => exact absurd member List.not_mem_nil
    | cons y ys ih =>
        rcases List.mem_cons.mp member with rfl | later
        · exact le_max_left _ _
        · exact (ih later).trans (le_max_right _ _)
  exact Nat.lt_succ_of_le (bounded _ (List.mem_append_left _ (List.mem_append_left _ inside)))

theorem freshUnknown_output {c : Clause} {x : ℕ} (inside : x ∈ unknowns c.output) : x < freshUnknown c := by
  have bounded : ∀ (list : List ℕ), x ∈ list → x ≤ list.foldr max 0 := by
    intro list member
    induction list with
    | nil => exact absurd member List.not_mem_nil
    | cons y ys ih =>
        rcases List.mem_cons.mp member with rfl | later
        · exact le_max_left _ _
        · exact (ih later).trans (le_max_right _ _)
  exact Nat.lt_succ_of_le (bounded _ (List.mem_append_left _ (List.mem_append_right _ inside)))

theorem freshUnknown_body {c : Clause} {g : Goal} (member : g ∈ c.body) {x : ℕ} (inside : x ∈ goalUnknowns g) :
    x < freshUnknown c := by
  have bounded : ∀ (list : List ℕ), x ∈ list → x ≤ list.foldr max 0 := by
    intro list member
    induction list with
    | nil => exact absurd member List.not_mem_nil
    | cons y ys ih =>
        rcases List.mem_cons.mp member with rfl | later
        · exact le_max_left _ _
        · exact (ih later).trans (le_max_right _ _)
  exact Nat.lt_succ_of_le (bounded _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, member, inside⟩)))

/-- **A moded clause read at a sort is moded**, when each guard reads only what the clause has bound at its end, and
the unknown of the place's binder context. -/
theorem atSort_moded {type : TypeExpr} {c : Clause} {guards : ℕ → List Goal} (moded : DemandTransformation.Moded c)
    (guarded : ∀ g ∈ guards (freshUnknown c), ∀ x ∈ goalInputs g,
      x = freshUnknown c ∨ x ∈ DemandTransformation.boundAt c c.body.length) :
    DemandTransformation.Moded (atSort type c guards) := by
  have inputIs : unknowns (atSort type c guards).input = freshUnknown c :: unknowns c.input := by
    simp [atSort, RuleSyntax.Machines.unknowns]
  have early : ∀ passed, passed ≤ c.body.length → ∀ x ∈ DemandTransformation.boundAt c passed,
      x ∈ DemandTransformation.boundAt (atSort type c guards) passed := by
    intro passed short x member
    simp only [DemandTransformation.boundAt, List.mem_append] at member ⊢
    rw [inputIs]
    rcases member with inInput | inBody
    · exact .inl (List.mem_cons_of_mem _ inInput)
    · refine .inr ?_
      simpa [atSort, List.take_append_of_le_length short] using inBody
  refine ⟨fun passed g found x inside => ?_, fun x inside => ?_⟩
  · by_cases short : passed < c.body.length
    · have found' : c.body[passed]? = some g := by
        simpa [atSort, List.getElem?_append_left short] using found
      exact early passed short.le x (moded.1 passed g found' x inside)
    · have guard : g ∈ guards (freshUnknown c) := by
        simp only [atSort, List.getElem?_append_right (Nat.le_of_not_lt short)] at found
        exact List.mem_of_getElem? found
      rcases guarded g guard x inside with same | bound
      · simp [DemandTransformation.boundAt, inputIs, same]
      · have widened := early c.body.length le_rfl x bound
        simp only [DemandTransformation.boundAt, List.mem_append, List.mem_flatMap] at widened ⊢
        rcases widened with inInput | ⟨g', inTake, inG'⟩
        · exact .inl inInput
        · refine .inr ⟨g', ?_, inG'⟩
          have shorter : (atSort type c guards).body.take c.body.length =
              ((atSort type c guards).body.take passed).take c.body.length := by
            simp [List.take_take, Nat.min_eq_left (Nat.le_of_not_lt short)]
          rw [shorter] at inTake
          exact List.mem_of_mem_take inTake
  · have here := early c.body.length le_rfl x (moded.2 x inside)
    simp only [DemandTransformation.boundAt, List.mem_append, List.mem_flatMap] at here ⊢
    rcases here with inInput | ⟨g', inTake, inG'⟩
    · exact .inl inInput
    · refine .inr ⟨g', ?_, inG'⟩
      have shorter : (atSort type c guards).body.take c.body.length =
          ((atSort type c guards).body.take (atSort type c guards).body.length).take c.body.length := by
        simp [List.take_take, atSort]
      rw [shorter] at inTake
      exact List.mem_of_mem_take inTake

theorem sortedTriple_moded (type : TypeExpr) {c : Clause} (moded : DemandTransformation.Moded c) :
    DemandTransformation.Moded (sortedTriple type c) := by
  refine atSort_moded moded fun g inside x member => .inr ?_
  simp only [List.mem_singleton] at inside
  subst inside
  simp only [compatibleGoal, DemandTransformation.goalInputs, unknowns_appTerm, List.mem_append] at member
  rcases member with inInput | inOutput
  · exact DemandTransformation.input_bound c _ x inInput
  · exact moded.2 x inOutput

theorem sortedConverse_moded (type : TypeExpr) {c : Clause} (moded : DemandTransformation.Moded c) :
    DemandTransformation.Moded (sortedConverse type c) := by
  refine atSort_moded moded fun g inside x member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl
  · simp only [compatibleGoal, DemandTransformation.goalInputs, unknowns_appTerm, List.mem_append] at member
    rcases member with inOutput | inInput
    · exact .inr (moded.2 x inOutput)
    · exact .inr (DemandTransformation.input_bound c _ x inInput)
  · simp only [DemandTransformation.goalInputs, unknowns_appTerm, List.mem_append] at member
    rcases member with same | inOutput
    · exact .inl (by simpa [RuleSyntax.Machines.unknowns] using same)
    · exact .inr (moded.2 x inOutput)
  · simp only [DemandTransformation.goalInputs, unknowns_appTerm, TypingClauses.unknowns_typeRowTerm,
      List.append_nil, List.mem_append] at member
    rcases member with same | inOutput
    · exact .inl (by simpa [RuleSyntax.Machines.unknowns] using same)
    · exact .inr (moded.2 x inOutput)

theorem lawStepClause_moded : DemandTransformation.Moded lawStepClause :=
  DemandTransformation.moded_of_check (by decide)

theorem moveClauses_moded : ∀ c ∈ moveClauses, DemandTransformation.Moded c := by
  intro c inside
  simp only [moveClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl <;> exact DemandTransformation.moded_of_check (by decide)

/-! ## What the compiler checked -/

/-- **A clause of an orientation of an equation**: its triple or its converse at a sort of the orientation, for an
orientation that binds the variables of its instances. -/
def OrientationClause (language : LanguageDef.Source) (equation : Equation) (c : Clause) : Prop :=
  ∃ orientation, EquationSorts.bindsDeclared (orientedRule equation orientation) = true ∧
    ∃ type ∈ EquationSorts.orientationSorts language equation orientation,
      (∃ triple, orientationTriple equation orientation = some triple ∧ c = sortedTriple type triple) ∨
      (∃ converse, orientationConverse equation orientation = some converse ∧ c = sortedConverse type converse)

/-- The triple of an orientation is a clause of the equation relation. -/
theorem orientationTriple_relation {equation : Equation} {orientation : Orientation} {c : Clause}
    (lowered : orientationTriple equation orientation = some c) : c.relation = equationRelation := by
  unfold orientationTriple at lowered
  split at lowered
  · exact tripleClause_relation lowered
  · split at lowered
    · exact DeclaredTriples.declaredTriple_relation lowered
    · cases lowered

/-- The converse of an orientation is a clause of the equation relation. -/
theorem orientationConverse_relation {equation : Equation} {orientation : Orientation} {c : Clause}
    (lowered : orientationConverse equation orientation = some c) : c.relation = equationRelation := by
  unfold orientationConverse at lowered
  split at lowered
  · exact converseClause_relation lowered
  · split at lowered
    · exact DeclaredTriples.declaredConverse_relation lowered
    · cases lowered

/-- **An orientation its clauses under its declaration read** has a declaration they read. -/
theorem orientationDeclaredReads_spec {equation : Equation} {orientation : Orientation}
    (reads : orientationDeclaredReads equation orientation = true) :
    ∃ spec, (orientedRule equation orientation).bindings = some spec ∧
      DeclaredTriples.declaredReads (orientedRule equation orientation) spec = true := by
  unfold orientationDeclaredReads at reads
  split at reads
  · exact ⟨_, ‹_›, (Bool.and_eq_true_iff.mp reads).2⟩
  · cases reads

/-- The selected orientation may match its left side with the ordinary row
matcher. Its produced side retains its own declared renaming. -/
theorem orientation_match_eq {equation : Equation} {orientation : Orientation}
    (reads : orientationDeclaredReads equation orientation = true) (source : Pattern) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule (orientedRule equation orientation) source =
      matchPattern (orientedRule equation orientation).left source := by
  apply DirectLeftMatching.matchRule_eq_matchPattern
  unfold orientationDeclaredReads at reads
  split at reads
  · exact (Bool.and_eq_true_iff.mp reads).1
  · cases reads

/-- **A generator clause**: a clause of an orientation of an equation, or the clause of the laws. -/
def GeneratorClause (language : LanguageDef.Source) (c : Clause) : Prop :=
  (∃ e ∈ language.equations, OrientationClause language e c) ∨ (c = lawStepClause ∧ language.isEquationFree = false)

theorem GeneratorClause.relation {language : LanguageDef.Source} {c : Clause} (generator : GeneratorClause language c) :
    c.relation = equationRelation := by
  rcases generator with ⟨e, -, orientation, -, type, -, ⟨triple, lowered, rfl⟩ | ⟨converse, lowered, rfl⟩⟩ |
    ⟨rfl, -⟩
  · exact (orientationTriple_relation lowered : triple.relation = _)
  · exact (orientationConverse_relation lowered : converse.relation = _)
  · rfl

/-- **The triple of an orientation is moded**, of the shape the compiler reads by the capture convention or read under
its declaration. -/
theorem orientationTriple_moded {equation : Equation} {orientation : Orientation} {c : Clause}
    (shape : readsRaw equation = true →
      TripleShape (orientedRule equation orientation).left (orientedRule equation orientation).right
        equation.premises)
    (declared : readsRaw equation = false → orientationDeclaredReads equation orientation = true)
    (lowered : orientationTriple equation orientation = some c) : DemandTransformation.Moded c := by
  unfold orientationTriple at lowered
  split at lowered
  · rename_i raw
    exact DemandRules.tripleClause_moded (shape raw) lowered
  · rename_i notRaw
    obtain ⟨spec, declaredIs, reads⟩ := orientationDeclaredReads_spec (declared (by simpa using notRaw))
    rw [declaredIs] at lowered
    exact DeclaredTriples.declaredTriple_moded reads lowered

/-- **The converse of an orientation is moded**, of the shape the compiler reads by the capture convention or read
under its declaration. -/
theorem orientationConverse_moded {equation : Equation} {orientation : Orientation} {c : Clause}
    (shape : readsRaw equation = true →
      TripleShape (orientedRule equation orientation).left (orientedRule equation orientation).right
        equation.premises)
    (declared : readsRaw equation = false → orientationDeclaredReads equation orientation = true)
    (lowered : orientationConverse equation orientation = some c) : DemandTransformation.Moded c := by
  unfold orientationConverse at lowered
  split at lowered
  · rename_i raw
    exact DemandRules.converseClause_moded (shape raw) lowered
  · rename_i notRaw
    obtain ⟨spec, declaredIs, reads⟩ := orientationDeclaredReads_spec (declared (by simpa using notRaw))
    rw [declaredIs] at lowered
    exact DeclaredTriples.declaredConverse_moded reads lowered

theorem orientationClauses_spec {language : LanguageDef.Source} {equation : Equation} {orientation : Orientation}
    {cs : List Clause} (computed : orientationClauses language equation orientation = .ok cs) :
    (orientationEmitted language equation orientation = true →
      (readsRaw equation = true →
        TripleShape (orientedRule equation orientation).left (orientedRule equation orientation).right
          equation.premises) ∧
      (readsRaw equation = false → orientationDeclaredReads equation orientation = true) ∧
        ∃ triple converse, orientationTriple equation orientation = some triple ∧
          orientationConverse equation orientation = some converse ∧
          cs = (EquationSorts.orientationSorts language equation orientation).flatMap
            fun type => [sortedTriple type triple, sortedConverse type converse]) ∧
      (orientationEmitted language equation orientation = false → cs = []) := by
  unfold orientationClauses at computed
  split at computed
  · rename_i emitted
    split at computed
    · rename_i raw
      split at computed
      · rename_i triple converse tripleOk converseOk
        cases computed
        obtain ⟨shape, tripleLowered⟩ := tripleChecked_spec tripleOk
        obtain ⟨-, converseLowered⟩ := tripleChecked_spec converseOk
        refine ⟨fun _ => ⟨fun _ => shape, fun notRaw => absurd raw (by simp [notRaw]), triple, converse, ?_, ?_,
          rfl⟩, fun notEmitted => absurd emitted (by simp [notEmitted])⟩
        · simp only [orientationTriple, raw, ite_true]
          exact tripleLowered
        · simp only [orientationConverse, raw, ite_true]
          exact converseLowered
      · cases computed
      · cases computed
    · rename_i notRaw
      split at computed
      · rename_i reads
        split at computed
        · rename_i triple converse tripleLowered converseLowered
          cases computed
          exact ⟨fun _ => ⟨fun raw => absurd raw notRaw, fun _ => reads, triple, converse, tripleLowered,
            converseLowered, rfl⟩, fun notEmitted => absurd emitted (by simp [notEmitted])⟩
        · cases computed
      · cases computed
  · rename_i notEmitted
    cases computed
    exact ⟨fun emitted => absurd emitted notEmitted, fun _ => rfl⟩

/-- **Where a clause of an orientation comes from**: its triple or its converse at one of its sorts. -/
theorem orientationClauses_origin {language : LanguageDef.Source} {equation : Equation} {orientation : Orientation}
    {cs : List Clause} (computed : orientationClauses language equation orientation = .ok cs) {c : Clause}
    (member : c ∈ cs) : OrientationClause language equation c := by
  cases emitted : orientationEmitted language equation orientation with
  | false =>
      rw [(orientationClauses_spec computed).2 emitted] at member
      exact absurd member List.not_mem_nil
  | true =>
      obtain ⟨-, -, triple, converse, tripleLowered, converseLowered, rfl⟩ :=
        (orientationClauses_spec computed).1 emitted
      have binds : EquationSorts.bindsDeclared (orientedRule equation orientation) = true := by
        simp only [orientationEmitted, Bool.and_eq_true] at emitted
        exact emitted.1
      obtain ⟨type, typeIn, isOne⟩ := List.mem_flatMap.mp member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at isOne
      rcases isOne with rfl | rfl
      · exact ⟨orientation, binds, type, typeIn, .inl ⟨triple, tripleLowered, rfl⟩⟩
      · exact ⟨orientation, binds, type, typeIn, .inr ⟨converse, converseLowered, rfl⟩⟩

/-- **The clauses of a language's equations** in a program. -/
structure EquationClauses (language : LanguageDef.Source) (program : List Clause) : Prop where
  shape : ∀ e ∈ language.equations, ∀ orientation, readsRaw e = true →
    orientationEmitted language e orientation = true →
      TripleShape (orientedRule e orientation).left (orientedRule e orientation).right e.premises
  declared : ∀ e ∈ language.equations, ∀ orientation, readsRaw e = false →
    orientationEmitted language e orientation = true → orientationDeclaredReads e orientation = true
  sorted : ∀ e ∈ language.equations,
    ((rootSorts language e.typeContext e.left).isNone && (rootSorts language e.typeContext e.right).isNone) = false ∧
    ∀ orientation, EquationSorts.bindsDeclared (orientedRule e orientation) = true →
      ∀ type ∈ EquationSorts.orientationSorts language e orientation,
        (∃ triple, orientationTriple e orientation = some triple ∧ sortedTriple type triple ∈ program) ∧
        (∃ converse, orientationConverse e orientation = some converse ∧ sortedConverse type converse ∈ program)
  quantified : ∀ e ∈ language.equations, ∀ orientation, orientationEmitted language e orientation = true →
    QuantifiedPresent program
      (premisesQuantified (vectorRests (orientedRule e orientation).left)
        (captureSitesOf (orientedRule e orientation).left e.premises) (names (orientedRule e orientation).left)
        e.premises)
  converses : Instantiation.ConverseClauses program
  congruence : language.isEquationFree = false → ∀ c ∈ congruenceClauses language, c ∈ program
  lawStep : language.isEquationFree = false → lawStepClause ∈ program
  laws : language.isEquationFree = false → ∀ R : Relations,
    (∀ x y : String, R 0 [encode (.fvar x), encode (.fvar y)] (.sym 0) ↔ x ≠ y) → LawProgram language R program
  objects : language.isEquationFree = false → ObjectClauses.ObjectProgram program
  renames : language.isEquationFree = false → RenamingClauses.RenamingProgram program
  moves : ∀ c ∈ moveClauses, c ∈ program
  onlyMoves : ∀ c ∈ program, c.relation = moveRelation → c ∈ moveClauses
  onlyThese : ∀ c ∈ program, c.relation = equationRelation ∨ c.relation = elementRelation →
    GeneratorClause language c ∨ (c ∈ congruenceClauses language ∧ language.isEquationFree = false)

theorem equationClauses_spec {language : LanguageDef.Source} {equation : Equation} {cs : List Clause}
    (computed : equationClauses language equation = .ok cs) :
    ((rootSorts language equation.typeContext equation.left).isNone &&
          (rootSorts language equation.typeContext equation.right).isNone) = false ∧
      (EquationSorts.orientationSorts language equation .forward ≠ [] ∨
        EquationSorts.orientationSorts language equation .reverse ≠ []) ∧
      (∃ forward reverse, orientationClauses language equation .forward = .ok forward ∧
        orientationClauses language equation .reverse = .ok reverse ∧ cs = forward ++ reverse) ∧ cs ≠ [] := by
  unfold equationClauses at computed
  split at computed
  · cases computed
  · rename_i determined
    split at computed
    · cases computed
    · rename_i typedSomewhere
      split at computed
      · rename_i forward reverse forwardOk reverseOk
        generalize clausesIs : forward ++ reverse = clauses at computed
        cases clauses with
        | nil => cases computed
        | cons c cs =>
          cases computed
          refine ⟨Bool.eq_false_iff.mpr determined, ?_, ⟨forward, reverse, forwardOk, reverseOk,
            clausesIs.symm⟩, List.cons_ne_nil _ _⟩
          by_contra both
          simp only [ne_eq, not_or, Decidable.not_not] at both
          exact typedSomewhere (by simp [both.1, both.2])
      all_goals cases computed

/-- What the compiler checked of each equation, read off its clauses. -/
theorem equationClauses_checked {language : LanguageDef.Source} {equation : Equation} {cs : List Clause}
    (computed : equationClauses language equation = .ok cs) :
    (∀ orientation, readsRaw equation = true → orientationEmitted language equation orientation = true →
        TripleShape (orientedRule equation orientation).left (orientedRule equation orientation).right
          equation.premises) ∧
      (∀ orientation, readsRaw equation = false → orientationEmitted language equation orientation = true →
        orientationDeclaredReads equation orientation = true) ∧
      (((rootSorts language equation.typeContext equation.left).isNone &&
          (rootSorts language equation.typeContext equation.right).isNone) = false ∧
        ∀ orientation, EquationSorts.bindsDeclared (orientedRule equation orientation) = true →
          ∀ type ∈ EquationSorts.orientationSorts language equation orientation,
            (∃ triple, orientationTriple equation orientation = some triple ∧ sortedTriple type triple ∈ cs) ∧
            (∃ converse, orientationConverse equation orientation = some converse ∧
              sortedConverse type converse ∈ cs)) ∧
      cs ≠ [] ∧ ∀ c ∈ cs, OrientationClause language equation c := by
  obtain ⟨determined, -, ⟨forward, reverse, forwardOk, reverseOk, rfl⟩, nonempty⟩ :=
    equationClauses_spec computed
  have orientationOk : ∀ orientation, ∃ part, orientationClauses language equation orientation = .ok part ∧
      ∀ c ∈ part, c ∈ forward ++ reverse := by
    intro orientation
    cases orientation
    · exact ⟨forward, forwardOk, fun c inside => List.mem_append_left _ inside⟩
    · exact ⟨reverse, reverseOk, fun c inside => List.mem_append_right _ inside⟩
  refine ⟨fun orientation raw emitted => ?_, fun orientation notRaw emitted => ?_,
    ⟨determined, fun orientation binds type inside => ?_⟩, nonempty, fun c member => ?_⟩
  · obtain ⟨part, partOk, -⟩ := orientationOk orientation
    exact ((orientationClauses_spec partOk).1 emitted).1 raw
  · obtain ⟨part, partOk, -⟩ := orientationOk orientation
    exact ((orientationClauses_spec partOk).1 emitted).2.1 notRaw
  · obtain ⟨part, partOk, partIn⟩ := orientationOk orientation
    obtain ⟨-, -, triple, converse, tripleLowered, converseLowered, rfl⟩ :=
      (orientationClauses_spec partOk).1 (orientationEmitted_of binds inside)
    exact ⟨⟨triple, tripleLowered, partIn _ (List.mem_flatMap.mpr ⟨type, inside, by simp⟩)⟩,
      ⟨converse, converseLowered, partIn _ (List.mem_flatMap.mpr ⟨type, inside, by simp⟩)⟩⟩
  · rcases List.mem_append.mp member with inForward | inReverse
    · exact orientationClauses_origin forwardOk inForward
    · exact orientationClauses_origin reverseOk inReverse

theorem allEquationClauses_spec {language : LanguageDef.Source} : ∀ {equations : List Equation} {cs : List Clause},
    allEquationClauses language equations = .ok cs →
      (∀ e ∈ equations,
        (∀ orientation, readsRaw e = true → orientationEmitted language e orientation = true →
          TripleShape (orientedRule e orientation).left (orientedRule e orientation).right e.premises) ∧
        (∀ orientation, readsRaw e = false → orientationEmitted language e orientation = true →
          orientationDeclaredReads e orientation = true) ∧
        ((rootSorts language e.typeContext e.left).isNone && (rootSorts language e.typeContext e.right).isNone) =
            false ∧
          ∀ orientation, EquationSorts.bindsDeclared (orientedRule e orientation) = true →
            ∀ type ∈ EquationSorts.orientationSorts language e orientation,
              (∃ triple, orientationTriple e orientation = some triple ∧ sortedTriple type triple ∈ cs) ∧
              (∃ converse, orientationConverse e orientation = some converse ∧ sortedConverse type converse ∈ cs)) ∧
      ∀ c ∈ cs, ∃ e ∈ equations, OrientationClause language e c
  | [], cs, computed => by
      simp only [allEquationClauses, Except.ok.injEq] at computed
      subst computed
      exact ⟨fun _ inside => absurd inside List.not_mem_nil, fun _ inside => absurd inside List.not_mem_nil⟩
  | equation :: equations, cs, computed => by
      unfold allEquationClauses at computed
      split at computed
      · rename_i here later hereComputed laterComputed
        cases computed
        obtain ⟨shapes, declared, ⟨determined, present⟩, -, origin⟩ := equationClauses_checked hereComputed
        obtain ⟨laterEquations, laterClauses⟩ := allEquationClauses_spec laterComputed
        refine ⟨fun e inside => ?_, fun c inside => ?_⟩
        · rcases List.mem_cons.mp inside with rfl | inLater
          · refine ⟨shapes, declared, determined, fun orientation binds type member => ?_⟩
            obtain ⟨⟨triple, lowered, tripleIn⟩, ⟨converse, converseLowered, converseIn⟩⟩ :=
              present orientation binds type member
            exact ⟨⟨triple, lowered, List.mem_append_left _ tripleIn⟩,
              ⟨converse, converseLowered, List.mem_append_left _ converseIn⟩⟩
          · obtain ⟨eShapes, eDeclared, eDetermined, ePresent⟩ := laterEquations e inLater
            refine ⟨eShapes, eDeclared, eDetermined, fun orientation binds type member => ?_⟩
            obtain ⟨⟨triple, lowered, tripleIn⟩, ⟨converse, converseLowered, converseIn⟩⟩ :=
              ePresent orientation binds type member
            exact ⟨⟨triple, lowered, List.mem_append_right _ tripleIn⟩,
              ⟨converse, converseLowered, List.mem_append_right _ converseIn⟩⟩
        · rcases List.mem_append.mp inside with inHere | inLater
          · exact ⟨equation, List.mem_cons_self, origin c inHere⟩
          · obtain ⟨e, eIn, isOf⟩ := laterClauses c inLater
            exact ⟨e, List.mem_cons_of_mem _ eIn, isOf⟩
      · cases computed
      · cases computed

/-! ## Presentations with equations -/

section Presentations

variable {language : LanguageDef.Source}

/-- A presentation with an equation is not free of equations. -/
theorem notFree_of_equation {e : Equation} (member : e ∈ language.equations) : language.isEquationFree = false := by
  have nonempty : language.equations.isEmpty = false := by
    cases equationsIs : language.equations with
    | nil => rw [equationsIs] at member; cases member
    | cons _ _ => rfl
  simp [LanguageDef.Source.isEquationFree, nonempty]

/-- A presentation with an instance of a law is not free of equations. -/
theorem notFree_of_derived {s t : Pattern} (derived : DerivedInstance language s t) :
    language.isEquationFree = false := by
  cases free : language.isEquationFree with
  | false => rfl
  | true =>
      simp only [LanguageDef.Source.isEquationFree, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at free
      exact absurd derived (no_derivedInstance_of_no_derived_laws free.1.1.2 free.1.2 free.2 s t)

/-- **The source's freshness check tells two names apart.** -/
theorem premiseRelations_names (relEnv : RelationEnv) (language : LanguageDef.Source) (x y : String) :
    premiseRelations relEnv language 0 [encode (.fvar x), encode (.fvar y)] (.sym 0) ↔ x ≠ y := by
  constructor
  · rintro (⟨_, _, _, -, many, -⟩ | ⟨name, term, same, -, fresh⟩)
    · simp at many
    · simp only [List.cons.injEq, and_true] at same
      obtain ⟨nameIs, termIs⟩ := same
      obtain rfl := Pattern.fvar.inj (RootRewritesOnTheStep.encode_injective nameIs)
      obtain rfl := RootRewritesOnTheStep.encode_injective termIs
      intro same
      subst same
      simp [Mettapedia.OSLF.MeTTaIL.Substitution.checkFreshness, Mettapedia.OSLF.MeTTaIL.Substitution.isFresh,
        Mettapedia.OSLF.MeTTaIL.Substitution.freeVars] at fresh
  · intro differ
    refine .inr ⟨x, .fvar y, rfl, rfl, ?_⟩
    by_contra notFresh
    apply differ
    simp [Mettapedia.OSLF.MeTTaIL.Substitution.checkFreshness, Mettapedia.OSLF.MeTTaIL.Substitution.isFresh,
      Mettapedia.OSLF.MeTTaIL.Substitution.freeVars] at notFresh
    exact notFresh

end Presentations

/-! ## The compiler -/

theorem stepRelation_ne_equation : stepRelation ≠ equationRelation := by decide

theorem stepRelation_ne_element : stepRelation ≠ elementRelation := by decide

theorem relation_ne_element_equation : elementRelation ≠ equationRelation := by decide

theorem collectionClauses_relation {c : Clause} (inside : c ∈ collectionClauses) :
    (c ∈ pickClauses ∧ c.relation = pickRelation) ∨ (c ∈ wrapClauses ∧ c.relation = wrapRelation) ∨
      (c ∈ insertClauses ∧ c.relation = insertRelation) ∨ (c ∈ unwrapClauses ∧ c.relation = unwrapRelation) := by
  simp only [collectionClauses, List.mem_append] at inside
  rcases inside with ((inPick | inWrap) | inInsert) | inUnwrap
  · refine .inl ⟨inPick, ?_⟩
    simp only [pickClauses, List.mem_cons, List.not_mem_nil, or_false] at inPick
    rcases inPick with rfl | rfl <;> rfl
  · refine .inr (.inl ⟨inWrap, ?_⟩)
    obtain ⟨_, rfl⟩ := CollectionMatching.mem_wrapClauses.mp inWrap
    rfl
  · refine .inr (.inr (.inl ⟨inInsert, ?_⟩))
    simp only [insertClauses, List.mem_cons, List.not_mem_nil, or_false] at inInsert
    rcases inInsert with rfl | rfl <;> rfl
  · refine .inr (.inr (.inr ⟨inUnwrap, ?_⟩))
    obtain ⟨_, rfl⟩ := CollectionMatching.mem_unwrapClauses.mp inUnwrap
    rfl

theorem collectionClauses_moded : ∀ c ∈ collectionClauses, DemandTransformation.Moded c := by
  intro c inside
  simp only [collectionClauses, pickClauses, wrapClauses, insertClauses, unwrapClauses, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with (((rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl)) | (rfl | rfl | rfl) <;>
    exact DemandTransformation.moded_of_check (by decide)

/-- **A program with the collection clauses, whose other clauses have other relations, has exactly them for its
collection relations.** -/
theorem collectionProgram_of {program : List Clause} (included : ∀ c ∈ collectionClauses, c ∈ program)
    (relations : ∀ c ∈ program, c ∈ collectionClauses ∨ c.relation < 3 ∨ 6 < c.relation) :
    CollectionProgram program := by
  have sub : ∀ {cs : List Clause}, (∀ c ∈ cs, c ∈ collectionClauses) → ∀ c ∈ cs, c ∈ program :=
    fun within c inside => included c (within c inside)
  have only : ∀ {cs : List Clause} {r : ℕ}, (∀ c ∈ collectionClauses, c.relation = r → c ∈ cs) →
      3 ≤ r → r ≤ 6 → ∀ c ∈ program, c.relation = r → c ∈ cs := by
    intro cs r within low high c inside isR
    rcases relations c inside with inCollection | below | above
    · exact within c inCollection isR
    · omega
    · omega
  refine ⟨sub fun c inside => by simp [collectionClauses, inside], sub fun c inside => by simp [collectionClauses, inside],
    sub fun c inside => by simp [collectionClauses, inside], sub fun c inside => by simp [collectionClauses, inside],
    only (fun c inside isR => ?_) (by decide) (by decide),
    only (fun c inside isR => ?_) (by decide) (by decide),
    only (fun c inside isR => ?_) (by decide) (by decide),
    only (fun c inside isR => ?_) (by decide) (by decide)⟩
  all_goals
    rcases collectionClauses_relation inside with ⟨member, same⟩ | ⟨member, same⟩ | ⟨member, same⟩ |
        ⟨member, same⟩ <;>
      first
      | exact member
      | exact absurd (same.symm.trans isR) (by decide)

/-- The relations of the clauses that decide the laws. -/
theorem lawProgramClauses_relation {language : LanguageDef.Source} {c : Clause} (inside : c ∈ lawProgramClauses language) :
    (c ∈ TypingClauses.typingClauses ∧ 17 ≤ c.relation ∧ c.relation ≤ 21) ∨
    (c ∈ TypingClauses.grammarClauses language ∧ c.relation = 17) ∨
    (c ∈ UnificationClauses.unificationClauses ∧ 7 ≤ c.relation ∧ c.relation ≤ 13) ∨
    (c ∈ TypingClauses.differClauses ∧ 14 ≤ c.relation ∧ c.relation ≤ 16) ∨
    (c = TypingClauses.typedClause ∧ c.relation = 22) ∨
    (c ∈ CollectionLaws.guardClauses language ∧ c.relation = 24) ∨
    (c ∈ CollectionLaws.listClauses ∧ 25 ≤ c.relation ∧ c.relation ≤ 27) ∨
    (c ∈ CollectionLaws.lawClauses language ∧ c.relation = 23) := by
  simp only [lawProgramClauses, List.mem_append, List.mem_singleton] at inside
  rcases inside with ((((((inTyping | inGrammar) | inUnification) | inDiffer) | rfl) | inGuards) | inLists) | inLaws
  · exact .inl ⟨inTyping, TypingClauses.typingClauses_relation c inTyping⟩
  · exact .inr (.inl ⟨inGrammar, TypingClauses.grammarClauses_relation inGrammar⟩)
  · exact .inr (.inr (.inl ⟨inUnification, UnificationClauses.unificationClauses_relation c inUnification⟩))
  · exact .inr (.inr (.inr (.inl ⟨inDiffer, TypingClauses.differClauses_relation c inDiffer⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨inGuards, CollectionLaws.guardClauses_relation inGuards⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨inLists, CollectionLaws.listClauses_relation inLists⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨inLaws, CollectionLaws.lawClauses_relation inLaws⟩))))))

theorem lawProgramClauses_moded (language : LanguageDef.Source) :
    ∀ c ∈ lawProgramClauses language, DemandTransformation.Moded c := by
  intro c inside
  simp only [lawProgramClauses, List.mem_append, List.mem_singleton] at inside
  rcases inside with ((((((inTyping | inGrammar) | inUnification) | inDiffer) | rfl) | inGuards) | inLists) | inLaws
  · exact TypingClauses.typingClauses_moded c inTyping
  · exact TypingClauses.grammarClauses_moded language c inGrammar
  · exact UnificationClauses.unificationClauses_moded c inUnification
  · exact TypingClauses.differClauses_moded c inDiffer
  · exact TypingClauses.typedClause_moded
  · exact CollectionLaws.guardClauses_moded language c inGuards
  · exact CollectionLaws.listClauses_moded c inLists
  · exact CollectionLaws.lawClauses_moded language c inLaws

/-- **A program holding the clauses that decide the laws, whose other clauses have other relations, is a program of
the laws.** -/
theorem lawProgram_of {language : LanguageDef.Source} {program : List Clause} {R : Relations}
    (included : ∀ c ∈ lawProgramClauses language, c ∈ program) (collections : CollectionProgram program)
    (relations : ∀ c ∈ program, c ∈ lawProgramClauses language ∨ c.relation ≤ 6 ∨ 28 ≤ c.relation)
    (names : ∀ x y : String, R 0 [encode (.fvar x), encode (.fvar y)] (.sym 0) ↔ x ≠ y) :
    LawProgram language R program := by
  have origin : ∀ c ∈ program, 7 ≤ c.relation → c.relation ≤ 27 → c ∈ lawProgramClauses language :=
    fun c inside low high => by
      rcases relations c inside with inLaw | below | above
      · exact inLaw
      · omega
      · omega
  have sub : ∀ {cs : List Clause}, (∀ c ∈ cs, c ∈ lawProgramClauses language) → ∀ c ∈ cs, c ∈ program :=
    fun within c inside => included c (within c inside)
  refine ⟨⟨⟨sub fun c inside => ?_, sub fun c inside => ?_, fun c inside low high => ?_⟩,
      ⟨sub fun c inside => ?_, fun c inside low high => ?_, names⟩, sub fun c inside => ?_,
      fun c inside low high => ?_, included _ ?_, fun c inside isTyped => ?_⟩,
    collections.picks, collections.onlyPicks, sub fun c inside => ?_, fun c inside low high => ?_,
    sub fun c inside => ?_, fun c inside isGuard => ?_, sub fun c inside => ?_, fun c inside isLaw => ?_⟩
  · simp [lawProgramClauses, inside]
  · simp [lawProgramClauses, inside]
  · have low' : 17 ≤ c.relation := low
    have high' : c.relation ≤ 21 := high
    rcases lawProgramClauses_relation (origin c inside (by omega) (by omega)) with ⟨inT, t1, t2⟩ | ⟨inG, g⟩ | ⟨inU, u1, u2⟩ |
      ⟨inD, d1, d2⟩ | ⟨isT, tr⟩ | ⟨inGd, gd⟩ | ⟨inL, l1, l2⟩ | ⟨inW, w⟩
    · exact .inl inT
    · exact .inr ⟨g, inG⟩
    all_goals omega
  · simp [lawProgramClauses, inside]
  · have low' : 14 ≤ c.relation := low
    have high' : c.relation ≤ 16 := high
    rcases lawProgramClauses_relation (origin c inside (by omega) (by omega)) with ⟨inT, t1, t2⟩ | ⟨inG, g⟩ | ⟨inU, u1, u2⟩ |
      ⟨inD, d1, d2⟩ | ⟨isT, tr⟩ | ⟨inGd, gd⟩ | ⟨inL, l1, l2⟩ | ⟨inW, w⟩
    · omega
    · omega
    · omega
    · exact inD
    all_goals omega
  · simp [lawProgramClauses, inside]
  · have low' : 7 ≤ c.relation := low
    have high' : c.relation ≤ 13 := high
    rcases lawProgramClauses_relation (origin c inside (by omega) (by omega)) with ⟨inT, t1, t2⟩ | ⟨inG, g⟩ | ⟨inU, u1, u2⟩ |
      ⟨inD, d1, d2⟩ | ⟨isT, tr⟩ | ⟨inGd, gd⟩ | ⟨inL, l1, l2⟩ | ⟨inW, w⟩
    · omega
    · omega
    · exact inU
    all_goals omega
  · simp [lawProgramClauses]
  · have r : c.relation = 22 := isTyped
    rcases lawProgramClauses_relation (origin c inside (by omega) (by omega)) with ⟨inT, t1, t2⟩ | ⟨inG, g⟩ | ⟨inU, u1, u2⟩ |
      ⟨inD, d1, d2⟩ | ⟨isT, tr⟩ | ⟨inGd, gd⟩ | ⟨inL, l1, l2⟩ | ⟨inW, w⟩
    · omega
    · omega
    · omega
    · omega
    · exact isT
    all_goals omega
  · simp [lawProgramClauses, inside]
  · have low' : 25 ≤ c.relation := low
    have high' : c.relation ≤ 27 := high
    rcases lawProgramClauses_relation (origin c inside (by omega) (by omega)) with ⟨inT, t1, t2⟩ | ⟨inG, g⟩ | ⟨inU, u1, u2⟩ |
      ⟨inD, d1, d2⟩ | ⟨isT, tr⟩ | ⟨inGd, gd⟩ | ⟨inL, l1, l2⟩ | ⟨inW, w⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact inL
    · omega
  · simp [lawProgramClauses, inside]
  · have r : c.relation = 24 := isGuard
    rcases lawProgramClauses_relation (origin c inside (by omega) (by omega)) with ⟨inT, t1, t2⟩ | ⟨inG, g⟩ | ⟨inU, u1, u2⟩ |
      ⟨inD, d1, d2⟩ | ⟨isT, tr⟩ | ⟨inGd, gd⟩ | ⟨inL, l1, l2⟩ | ⟨inW, w⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact inGd
    all_goals omega
  · simp [lawProgramClauses, inside]
  · have r : c.relation = 23 := isLaw
    rcases lawProgramClauses_relation (origin c inside (by omega) (by omega)) with ⟨inT, t1, t2⟩ | ⟨inG, g⟩ | ⟨inU, u1, u2⟩ |
      ⟨inD, d1, d2⟩ | ⟨isT, tr⟩ | ⟨inGd, gd⟩ | ⟨inL, l1, l2⟩ | ⟨inW, w⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact inW

/-- **The program of a language**, from the clauses of its rules and of its equations. -/
def programOf (language : LanguageDef.Source) (supply : List String) (rules equations : List Clause) : List Clause :=
  rules ++ collectionClauses ++ ScopeClauses.scopeClauses ++
    (ScopeClauses.lowerClauses ++ ScopeClauses.abstractClauses) ++
    (quantifiedPremiseClauses language.rewrites ++ equationQuantifiedClauses language language.equations) ++
    (DataClauses.dataClauses ++ DataClauses.supplyClauses supply) ++ moveClauses ++
    if language.isEquationFree then [] else
      equations ++ congruenceClauses language ++ lawStepClause :: lawProgramClauses language ++
        ObjectClauses.objectClauses ++ RenamingClauses.renamingClauses

theorem clausesOf_eq {language : LanguageDef.Source} {supply : List String} {program : List Clause}
    (computed : clausesOf language supply = .ok program) :
    ∃ rules equations, ruleClauses language.rewrites = .ok rules ∧
      allEquationClauses language language.equations = .ok equations ∧
        program = programOf language supply rules equations := by
  unfold clausesOf at computed
  split at computed
  · rename_i rules equations rulesComputed equationsComputed
    cases computed
    exact ⟨rules, equations, rulesComputed, equationsComputed, rfl⟩
  · cases computed
  · cases computed

/-- **An orientation typed at a sort**, at the scope the sort gives it: for an equation the ordinary matcher reads, a
rule typing; for one with a binding declaration, a typing against the declaration. -/
def OrientationTyped (language : LanguageDef.Source) (equation : Equation) (orientation : Orientation)
    (type : TypeExpr) : Prop :=
  (readsRaw equation = true →
    RuleTyping language (orientedRule equation orientation) (orientationScope language equation orientation type)
      type) ∧
  (readsRaw equation = false → ∃ spec, (orientedRule equation orientation).bindings = some spec ∧
    DeclaredTyping language (orientedRule equation orientation) spec
      (orientationScope language equation orientation type) type)

/-- Every computed sort of an orientation types it. -/
theorem orientationTyped_of_mem {language : LanguageDef.Source} {equation : Equation} {orientation : Orientation}
    {type : TypeExpr} (member : type ∈ EquationSorts.orientationSorts language equation orientation) :
    OrientationTyped language equation orientation type :=
  ⟨fun raw => EquationSorts.orientationSorts_sound member raw,
    fun notRaw => EquationSorts.orientationSorts_declared_sound member notRaw⟩

/-- The clauses of an equation are computed only for an equation an orientation of which is typed at one of its
sorts. -/
theorem equationClauses_typed {language : LanguageDef.Source} {equation : Equation} {cs : List Clause}
    (computed : equationClauses language equation = .ok cs) :
    ∃ orientation, ∃ type ∈ EquationSorts.orientationSorts language equation orientation,
      OrientationTyped language equation orientation type := by
  obtain ⟨-, typedSomewhere, -, -⟩ := equationClauses_spec computed
  rcases typedSomewhere with forward | reverse
  · obtain ⟨type, member⟩ := List.exists_mem_of_ne_nil _ forward
    exact ⟨.forward, type, member, orientationTyped_of_mem member⟩
  · obtain ⟨type, member⟩ := List.exists_mem_of_ne_nil _ reverse
    exact ⟨.reverse, type, member, orientationTyped_of_mem member⟩

theorem allEquationClauses_typed {language : LanguageDef.Source} : ∀ {equations : List Equation} {cs : List Clause},
    allEquationClauses language equations = .ok cs → ∀ e ∈ equations,
      ∃ orientation, ∃ type ∈ EquationSorts.orientationSorts language e orientation,
        OrientationTyped language e orientation type
  | [], _, _ => fun _ inside => absurd inside List.not_mem_nil
  | equation :: equations, cs, computed => by
      unfold allEquationClauses at computed
      split at computed
      · rename_i here later hereComputed laterComputed
        intro e inside
        rcases List.mem_cons.mp inside with rfl | inLater
        · exact equationClauses_typed hereComputed
        · exact allEquationClauses_typed laterComputed e inLater
      · cases computed
      · cases computed

/-- **Every equation of a compiled language is typed**: an orientation of it at one of its computed sorts, at the
scope the sort gives it. A language with an equation no orientation of which is typed at the sorts its sides determine
is refused (`Refusal.equationUntyped`) rather than compiled to no generator for it. -/
theorem clausesOf_typed {language : LanguageDef.Source} {supply : List String} {program : List Clause}
    (computed : clausesOf language supply = .ok program) :
    ∀ e ∈ language.equations, ∃ orientation, ∃ type ∈ EquationSorts.orientationSorts language e orientation,
      OrientationTyped language e orientation type := by
  obtain ⟨rules, equations, rulesComputed, equationsComputed, shape⟩ := clausesOf_eq computed
  exact allEquationClauses_typed equationsComputed

/-- The clauses of an equation are computed only for an equation with an orientation that binds the variables of its
instances, at a sort of it, and they hold a generator clause of it. -/
theorem equationClauses_generates {language : LanguageDef.Source} {equation : Equation} {cs : List Clause}
    (computed : equationClauses language equation = .ok cs) : ∃ c ∈ cs, OrientationClause language equation c := by
  obtain ⟨-, -, -, nonempty, origin⟩ := equationClauses_checked computed
  obtain ⟨c, member⟩ := List.exists_mem_of_ne_nil cs nonempty
  exact ⟨c, member, origin c member⟩

theorem allEquationClauses_generates {language : LanguageDef.Source} : ∀ {equations : List Equation} {cs : List Clause},
    allEquationClauses language equations = .ok cs → ∀ e ∈ equations, ∃ c ∈ cs, OrientationClause language e c
  | [], _, _ => fun _ inside => absurd inside List.not_mem_nil
  | equation :: equations, cs, computed => by
      unfold allEquationClauses at computed
      split at computed
      · rename_i here later hereComputed laterComputed
        cases computed
        intro e inside
        rcases List.mem_cons.mp inside with rfl | inLater
        · obtain ⟨c, member, isOf⟩ := equationClauses_generates hereComputed
          exact ⟨c, List.mem_append_left _ member, isOf⟩
        · obtain ⟨c, member, isOf⟩ := allEquationClauses_generates laterComputed e inLater
          exact ⟨c, List.mem_append_right _ member, isOf⟩
      · cases computed
      · cases computed

/-- **No equation of a compiled language is dropped**: each has a generator clause in the program, an orientation of it
at one of its sorts. -/
theorem clausesOf_generates {language : LanguageDef.Source} {supply : List String} {program : List Clause}
    (computed : clausesOf language supply = .ok program) :
    ∀ e ∈ language.equations, ∃ c ∈ program, OrientationClause language e c := by
  obtain ⟨rules, equations, rulesComputed, equationsComputed, rfl⟩ := clausesOf_eq computed
  intro e member
  obtain ⟨c, inside, isOf⟩ := allEquationClauses_generates equationsComputed e member
  refine ⟨c, ?_, isOf⟩
  unfold programOf
  rw [ite_eq_right (by simp [notFree_of_equation member])]
  exact List.mem_append_right _ (by simp [inside])

/-- **Where a clause of a compiled program comes from**, with its relation. -/
theorem programOf_relation {language : LanguageDef.Source} {supply : List String} {rules equations : List Clause}
    (rulesAt : ∀ c ∈ rules, c.relation = 0) (equationsAt : ∀ c ∈ equations, c.relation = 1) {c : Clause}
    (inside : c ∈ programOf language supply rules equations) :
    (c ∈ rules ∧ c.relation = 0) ∨ (c ∈ collectionClauses ∧ 3 ≤ c.relation ∧ c.relation ≤ 6) ∨
      (c ∈ ScopeClauses.scopeClauses ∧ 28 ≤ c.relation ∧ c.relation ≤ 33) ∨
      (c ∈ ScopeClauses.lowerClauses ++ ScopeClauses.abstractClauses ∧ 36 ≤ c.relation ∧ c.relation ≤ 40) ∨
      (c ∈ quantifiedPremiseClauses language.rewrites ++ equationQuantifiedClauses language language.equations ∧
        34 ≤ c.relation ∧ c.relation ≤ 35) ∨
      (c ∈ DataClauses.dataClauses ++ DataClauses.supplyClauses supply ∧ 41 ≤ c.relation ∧ c.relation ≤ 44) ∨
      (c ∈ moveClauses ∧ c.relation = 45) ∨
      (language.isEquationFree = false ∧ ((c ∈ equations ∧ c.relation = 1) ∨
        (c ∈ congruenceClauses language ∧ 1 ≤ c.relation ∧ c.relation ≤ 2) ∨ (c = lawStepClause ∧ c.relation = 1) ∨
        (c ∈ lawProgramClauses language ∧ 7 ≤ c.relation ∧ c.relation ≤ 27) ∨
        (c ∈ ObjectClauses.objectClauses ∧ 46 ≤ c.relation ∧ c.relation ≤ 51) ∨
        (c ∈ RenamingClauses.renamingClauses ∧ 52 ≤ c.relation ∧ c.relation ≤ 57))) := by
  unfold programOf at inside
  rcases List.mem_append.mp inside with inFirst | inBlock
  · rcases List.mem_append.mp inFirst with inFirst | inMoves
    swap
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨inMoves, ?_⟩))))))
      simp only [moveClauses, List.mem_cons, List.not_mem_nil, or_false] at inMoves
      rcases inMoves with rfl | rfl <;> rfl
    rcases List.mem_append.mp inFirst with inFirst | inData
    swap
    · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨inData, ?_⟩)))))
      rcases List.mem_append.mp inData with inDataClauses | inSupply
      · rcases DataClauses.dataClauses_relation c inDataClauses with same | same | same <;> rw [same] <;> decide
      · obtain ⟨label, -, rfl⟩ := List.mem_map.mp inSupply
        exact ⟨by simp [DataClauses.supplyClause, DataClauses.supplyRelation],
          by simp [DataClauses.supplyClause, DataClauses.supplyRelation]⟩
    rcases List.mem_append.mp inFirst with inFirst' | inQuantified
    · rcases List.mem_append.mp inFirst' with inFirst'' | inLower
      · rcases List.mem_append.mp inFirst'' with inFirst''' | inScope
        · rcases List.mem_append.mp inFirst''' with inRules | inCollection
          · exact .inl ⟨inRules, rulesAt c inRules⟩
          · refine .inr (.inl ⟨inCollection, ?_⟩)
            rcases collectionClauses_relation inCollection with ⟨-, same⟩ | ⟨-, same⟩ | ⟨-, same⟩ | ⟨-, same⟩ <;>
              rw [same] <;> decide
        · exact .inr (.inr (.inl ⟨inScope, ScopeClauses.scopeClauses_relation c inScope⟩))
      · refine .inr (.inr (.inr (.inl ⟨inLower, ?_⟩)))
        rcases List.mem_append.mp inLower with inLowering | inAbstracting
        · have bounds := ScopeClauses.lowerClauses_relation c inLowering
          simp only [ScopeClauses.subtractRelation, ScopeClauses.lowerListRelation] at bounds
          exact ⟨by omega, by omega⟩
        · have bounds := ScopeClauses.abstractClauses_relation c inAbstracting
          simp only [ScopeClauses.abstractRelation, ScopeClauses.abstractListRelation] at bounds
          exact ⟨by omega, by omega⟩
    · refine .inr (.inr (.inr (.inr (.inl ⟨inQuantified, ?_⟩))))
      rcases List.mem_append.mp inQuantified with inRules | inEquations
      · rw [(quantifiedPremiseClauses_relation inRules).2]
        decide
      · obtain ⟨e, -, orientation, -, member⟩ := mem_equationQuantifiedClauses.mp inEquations
        obtain ⟨q, -, cs, clausesAre, cIn⟩ := quantifiedClauses_origin member
        rw [quantified_relation clausesAre c cIn]
        decide
  · split at inBlock
    · exact absurd inBlock List.not_mem_nil
    · rename_i notFree
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by simpa using notFree, ?_⟩))))))
      simp only [List.mem_append, List.mem_cons] at inBlock
      rcases inBlock with (((inEquations | inCongruence) | rfl | inLaw) | inObjects) | inRenaming
      · exact .inl ⟨inEquations, equationsAt c inEquations⟩
      · refine .inr (.inl ⟨inCongruence, ?_⟩)
        rcases congruenceClauses_relation inCongruence with same | same <;> rw [same] <;> decide
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · refine .inr (.inr (.inr (.inl ⟨inLaw, ?_⟩)))
        rcases lawProgramClauses_relation inLaw with ⟨-, r1, r2⟩ | ⟨-, r⟩ | ⟨-, r1, r2⟩ | ⟨-, r1, r2⟩ | ⟨-, r⟩ |
          ⟨-, r⟩ | ⟨-, r1, r2⟩ | ⟨-, r⟩ <;> omega
      · exact .inr (.inr (.inr (.inr (.inl ⟨inObjects, ObjectClauses.objectClauses_relation c inObjects⟩))))
      · have bounds := RenamingClauses.renamingClauses_relation c inRenaming
        simp only [RenamingClauses.renameRelation, RenamingClauses.preimageIndexRelation] at bounds
        exact .inr (.inr (.inr (.inr (.inr ⟨inRenaming, bounds⟩))))

/-- **What the compiler checked**: the clauses of the rules, of collections, of scopes, of lowering, of quantified
premises, of the moves, of the equations at their sorts, of congruence, of the laws and of object terms, all moded. -/
theorem clausesOf_spec {language : LanguageDef.Source} {supply : List String} {program : List Clause}
    (computed : clausesOf language supply = .ok program) :
    RuleClauses language program ∧ EquationClauses language program ∧ DataClauses.DataProgram supply program ∧
      ∀ c ∈ program, DemandTransformation.Moded c := by
  obtain ⟨ruleCs, equationCs, rulesComputed, equationsComputed, rfl⟩ := clausesOf_eq computed
  obtain ⟨rulesShape, rulesOnly⟩ := ruleClauses_spec rulesComputed
  obtain ⟨equationsChecked, equationsOnly⟩ := allEquationClauses_spec equationsComputed
  have ruleRelation : ∀ c ∈ ruleCs, c.relation = 0 := fun c inside => by
    obtain ⟨rule, -, lowered⟩ := rulesOnly c inside
    exact DemandRules.readTriple_relation lowered
  have equationRelationOf : ∀ c ∈ equationCs, c.relation = 1 := fun c inside => by
    obtain ⟨e, eIn, isOf⟩ := equationsOnly c inside
    exact GeneratorClause.relation (.inl ⟨e, eIn, isOf⟩)
  have classify := fun {c : Clause} (inside : c ∈ programOf language supply ruleCs equationCs) =>
    programOf_relation (language := language) (supply := supply) ruleRelation equationRelationOf inside
  have prefixIn : ∀ c, c ∈ ruleCs ++ collectionClauses ++ ScopeClauses.scopeClauses ++
      (ScopeClauses.lowerClauses ++ ScopeClauses.abstractClauses) ++
      (quantifiedPremiseClauses language.rewrites ++ equationQuantifiedClauses language language.equations) ++
      (DataClauses.dataClauses ++ DataClauses.supplyClauses supply) ++ moveClauses →
      c ∈ programOf language supply ruleCs equationCs :=
    fun c inside => List.mem_append_left _ inside
  have blockIn : language.isEquationFree = false → ∀ c ∈ equationCs ++ congruenceClauses language ++
      lawStepClause :: lawProgramClauses language ++ ObjectClauses.objectClauses ++ RenamingClauses.renamingClauses,
      c ∈ programOf language supply ruleCs equationCs :=
    fun notFree c inside => by
      unfold programOf
      rw [ite_eq_right (by simp [notFree])]
      exact List.mem_append_right _ inside
  have collections : CollectionProgram (programOf language supply ruleCs equationCs) := by
    refine collectionProgram_of (fun c inside => prefixIn c (by simp only [List.mem_append] at inside ⊢; tauto)) (fun c inside => ?_)
    rcases classify inside with ⟨-, r⟩ | ⟨h, -, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r⟩ |
      ⟨-, ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    · exact .inr (.inl (by omega))
    · exact .inl h
    all_goals first | exact .inr (.inl (by omega)) | exact .inr (.inr (by omega))
  have scope : ScopeClauses.ScopeProgram (programOf language supply ruleCs equationCs) := by
    refine ⟨fun c inside => prefixIn c (by simp only [List.mem_append] at inside ⊢; tauto), fun c inside low high => ?_⟩
    have low' : 28 ≤ c.relation := low
    have high' : c.relation ≤ 33 := high
    rcases classify inside with ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨h, -, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r⟩ |
      ⟨-, ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    · omega
    · omega
    · exact h
    all_goals omega
  have lowers : ScopeClauses.LowerProgram (programOf language supply ruleCs equationCs) := by
    refine ⟨scope, fun c inside => prefixIn c (by simp only [List.mem_append] at inside ⊢; tauto), fun c inside low high => ?_⟩
    have low' : 36 ≤ c.relation := low
    have high' : c.relation ≤ 38 := high
    rcases classify inside with ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨h, -, -⟩ | ⟨-, -, q2⟩ | ⟨-, r1, -⟩ | ⟨-, r⟩ |
      ⟨-, ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    · omega
    · omega
    · omega
    · rcases List.mem_append.mp h with inLowering | inAbstracting
      · exact inLowering
      · have bounds := ScopeClauses.abstractClauses_relation c inAbstracting
        simp only [ScopeClauses.abstractRelation] at bounds
        omega
    all_goals omega
  have abstracts : ScopeClauses.AbstractProgram (programOf language supply ruleCs equationCs) := by
    refine ⟨scope, fun c inside => prefixIn c (by simp only [List.mem_append] at inside ⊢; tauto), fun c inside low high => ?_⟩
    have low' : 39 ≤ c.relation := low
    have high' : c.relation ≤ 40 := high
    rcases classify inside with ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨h, -, -⟩ | ⟨-, -, q2⟩ | ⟨-, r1, -⟩ | ⟨-, r⟩ |
      ⟨-, ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    · omega
    · omega
    · omega
    · rcases List.mem_append.mp h with inLowering | inAbstracting
      · have bounds := ScopeClauses.lowerClauses_relation c inLowering
        simp only [ScopeClauses.lowerListRelation] at bounds
        omega
      · exact inAbstracting
    all_goals omega
  have forAlls : ForAllClauses (programOf language supply ruleCs equationCs) := by
    refine ⟨fun c inside isForAll => ?_⟩
    have r : c.relation = 35 := isForAll
    rcases classify inside with ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, l1, -⟩ | ⟨h, -, -⟩ | ⟨-, r1, -⟩ | ⟨-, r'⟩ |
      ⟨-, ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    · omega
    · omega
    · omega
    · omega
    · rcases List.mem_append.mp h with inRules | inEquations
      · obtain ⟨⟨rule, -, member⟩, -⟩ := quantifiedPremiseClauses_relation inRules
        obtain ⟨q, -, cs, clausesAre, cIn⟩ := quantifiedClauses_origin member
        exact ⟨q, cs, clausesAre, cIn⟩
      · obtain ⟨e, -, orientation, -, member⟩ := mem_equationQuantifiedClauses.mp inEquations
        obtain ⟨q, -, cs, clausesAre, cIn⟩ := quantifiedClauses_origin member
        exact ⟨q, cs, clausesAre, cIn⟩
    all_goals omega
  have quantifiedIn : ∀ c ∈ quantifiedPremiseClauses language.rewrites ++
      equationQuantifiedClauses language language.equations, c ∈ programOf language supply ruleCs equationCs :=
    fun c inside => prefixIn c (by simp only [List.mem_append] at inside ⊢; tauto)
  refine ⟨⟨collections, ⟨lowers, collections.unwraps, collections.onlyUnwraps⟩,
      fun rule inside => (rulesShape rule inside).1, fun rule inside => (rulesShape rule inside).2.1,
      fun rule inside => ?_, fun c inside isStep => ?_, forAlls,
      fun rule ruleIn => quantifiedClauses_present fun c inside =>
        quantifiedIn c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨rule, ruleIn, inside⟩))⟩,
    ⟨fun e inside => (equationsChecked e inside).1, fun e inside => (equationsChecked e inside).2.1,
      fun e inside => ?_, fun e eIn orientation emitted => ?_,
      ⟨lowers, abstracts, collections.wraps, collections.onlyWraps⟩,
      fun notFree c inside => blockIn notFree c (by simp [inside]),
      fun notFree => blockIn notFree _ (by simp),
      fun notFree R names => ?_, fun notFree => ?_, fun notFree => ?_,
      fun c inside => prefixIn c (by simp only [List.mem_append] at inside ⊢; tauto), fun c inside isMove => ?_, fun c inside related => ?_⟩,
    ⟨fun c inside => prefixIn c (by simp only [List.mem_append] at inside ⊢; tauto),
      fun label inside => prefixIn _ (by
        simp only [List.mem_append]
        exact .inl (.inr (.inr (List.mem_map_of_mem inside)))),
      fun c inside isData' => ?_, fun c inside isSupply => ?_⟩,
    fun c inside => ?_⟩
  · obtain ⟨c, cIn, lowered⟩ := (rulesShape rule inside).2.2
    exact ⟨c, prefixIn c (by simp only [List.mem_append] at cIn ⊢; tauto), lowered⟩
  · have isZero : c.relation = 0 := isStep
    rcases classify inside with ⟨h, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r⟩ |
      ⟨-, ⟨-, r⟩ | ⟨-, r1, -⟩ | ⟨-, r⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    · exact rulesOnly c h
    all_goals omega
  · obtain ⟨determined, present⟩ := (equationsChecked e inside).2.2
    refine ⟨determined, fun orientation binds type member => ?_⟩
    obtain ⟨⟨triple, lowered, tripleIn⟩, ⟨converse, converseLowered, converseIn⟩⟩ := present orientation binds type member
    exact ⟨⟨triple, lowered, blockIn (notFree_of_equation inside) _ (by simp [tripleIn])⟩,
      ⟨converse, converseLowered, blockIn (notFree_of_equation inside) _ (by simp [converseIn])⟩⟩
  · exact quantifiedClauses_present fun c inside =>
      quantifiedIn c (List.mem_append_right _ (mem_equationQuantifiedClauses.mpr ⟨e, eIn, orientation, emitted, inside⟩))
  · refine lawProgram_of (fun c inside => blockIn notFree c (by simp [inside])) collections (fun c inside => ?_) names
    rcases classify inside with ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r⟩ |
      ⟨-, ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r⟩ | ⟨h, -, -⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    · exact .inr (.inl (by omega))
    · exact .inr (.inl r2)
    · exact .inr (.inr r1)
    · exact .inr (.inr (by omega))
    · exact .inr (.inr (by omega))
    · exact .inr (.inr (by omega))
    · exact .inr (.inr (by omega))
    · exact .inr (.inl (by omega))
    · exact .inr (.inl (by omega))
    · exact .inr (.inl (by omega))
    · exact .inl h
    · exact .inr (.inr (by omega))
    · exact .inr (.inr (by omega))
  · refine ⟨fun c inside => blockIn notFree c (by simp [inside]), fun c inside low high => ?_⟩
    rcases classify inside with ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, r⟩ |
      ⟨-, ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨h, -, -⟩ | ⟨-, rr1, rr2⟩⟩
    all_goals first | exact h | omega
  · refine ⟨scope, fun c inside => blockIn notFree c (by simp [inside]), fun c inside low high => ?_⟩
    have low' : 52 ≤ c.relation := low
    have high' : c.relation ≤ 57 := high
    rcases classify inside with ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, r⟩ |
      ⟨-, ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, r⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨h, -, -⟩⟩
    all_goals first | exact h | omega
  · have r : c.relation = 45 := isMove
    rcases classify inside with ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨h, -⟩ |
      ⟨-, ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    all_goals first | exact h | omega
  · have related' : c.relation = 1 ∨ c.relation = 2 := related
    rcases classify inside with ⟨-, r⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r⟩ |
      ⟨notFree, ⟨inEquations, -⟩ | ⟨inCongruence, -⟩ | ⟨rfl, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩ | ⟨-, r1, -⟩⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨e, eIn, isOf⟩ := equationsOnly c inEquations
      exact .inl (.inl ⟨e, eIn, isOf⟩)
    · exact .inr ⟨inCongruence, notFree⟩
    · exact .inl (.inr ⟨rfl, notFree⟩)
    · omega
    · omega
    · omega
  · have r : 41 ≤ c.relation ∧ c.relation ≤ 43 := by
      rcases isData' with same | same | same <;> rw [same] <;> decide
    rcases classify inside with ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨h, -⟩ | ⟨-, r'⟩ |
      ⟨-, ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases List.mem_append.mp h with inDataClauses | inSupply
      · exact inDataClauses
      · obtain ⟨label, -, rfl⟩ := List.mem_map.mp inSupply
        simp [DataClauses.supplyClause, DataClauses.supplyRelation] at r
    all_goals omega
  · have r : c.relation = 44 := isSupply
    rcases classify inside with ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨-, -, r2⟩ | ⟨h, -⟩ | ⟨-, r'⟩ |
      ⟨-, ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, r'⟩ | ⟨-, -, r2⟩ | ⟨-, r1, -⟩ | ⟨-, rr1, rr2⟩⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases List.mem_append.mp h with inDataClauses | inSupply
      · rcases DataClauses.dataClauses_relation c inDataClauses with same | same | same <;> rw [same] at r <;>
          exact absurd r (by decide)
      · obtain ⟨label, member, rfl⟩ := List.mem_map.mp inSupply
        exact ⟨label, member, rfl⟩
    all_goals omega
  · rcases classify inside with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨-, ⟨h, -⟩ | ⟨h, -⟩ | ⟨rfl, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
    · obtain ⟨rule, ruleIn, lowered⟩ := rulesOnly c h
      exact DemandRules.readTriple_moded (rulesShape rule ruleIn).2.1 lowered
    · exact collectionClauses_moded c h
    · exact ScopeClauses.scopeClauses_moded c h
    · rcases List.mem_append.mp h with inLowering | inAbstracting
      · exact ScopeClauses.lowerClauses_moded c inLowering
      · exact ScopeClauses.abstractClauses_moded c inAbstracting
    · rcases List.mem_append.mp h with inRules | inEquations
      · obtain ⟨rule, ruleIn, member⟩ := List.mem_flatMap.mp inRules
        exact quantifiedClauses_moded (rulesShape rule ruleIn).2.1 c member
      · obtain ⟨e, eIn, orientation, emitted, member⟩ := mem_equationQuantifiedClauses.mp inEquations
        cases raw : readsRaw e
        · obtain ⟨spec, -, reads⟩ :=
            orientationDeclaredReads_spec ((equationsChecked e eIn).2.1 orientation raw emitted)
          have premiseFree := (DeclaredTriples.declaredReads_parts reads).1
          rw [Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule_premises] at premiseFree
          rw [premiseFree] at member
          simp [quantifiedClauses, premisesQuantified] at member
        · exact quantifiedClauses_moded ((equationsChecked e eIn).1 orientation raw emitted) c member
    · rcases List.mem_append.mp h with inDataClauses | inSupply
      · exact DataClauses.dataClauses_moded c inDataClauses
      · obtain ⟨label, -, rfl⟩ := List.mem_map.mp inSupply
        exact DataClauses.supplyClause_moded label
    · exact moveClauses_moded c h
    · obtain ⟨e, eIn, orientation, binds, type, typeIn, ⟨triple, lowered, rfl⟩ | ⟨converse, lowered, rfl⟩⟩ :=
        equationsOnly c h
      · exact sortedTriple_moded type (orientationTriple_moded
          (fun raw => (equationsChecked e eIn).1 orientation raw (orientationEmitted_of binds typeIn))
          (fun notRaw => (equationsChecked e eIn).2.1 orientation notRaw (orientationEmitted_of binds typeIn))
          lowered)
      · exact sortedConverse_moded type (orientationConverse_moded
          (fun raw => (equationsChecked e eIn).1 orientation raw (orientationEmitted_of binds typeIn))
          (fun notRaw => (equationsChecked e eIn).2.1 orientation notRaw (orientationEmitted_of binds typeIn))
          lowered)
    · exact congruenceClauses_moded language c h
    · exact lawStepClause_moded
    · exact lawProgramClauses_moded language c h
    · exact ObjectClauses.objectClauses_moded c h
    · exact RenamingClauses.renamingClauses_moded c h

/-- A triple whose other side carries no binder display names is never refused for them. -/
theorem tripleChecked_canonical {lower : ℕ → Pattern → Pattern → List Premise → Option Clause} {relation : ℕ}
    {name : String} {left right : Pattern} {premises : List Premise}
    (canonical : right.hasCanonicalBinderMetadata = true) (other : String) :
    tripleChecked lower relation name left right premises ≠ .error (.binderNames other) := by
  unfold tripleChecked
  rw [ite_eq_left canonical]
  split
  · split <;> simp
  · simp

theorem ruleClauses_canonical : ∀ {rules : List RewriteRule},
    (∀ rule ∈ rules, rule.right.hasCanonicalBinderMetadata = true) →
      ∀ other, ruleClauses rules ≠ .error (.binderNames other)
  | [], _, _ => by simp [ruleClauses]
  | rule :: rules, canonical, other => by
      have here : DemandRules.ruleClause rule ≠ .error (.binderNames other) := by
        unfold DemandRules.ruleClause
        split
        · exact tripleChecked_canonical (canonical rule List.mem_cons_self) other
        · split
          · exact tripleChecked_canonical (canonical rule List.mem_cons_self) other
          · split <;> simp
      have later := ruleClauses_canonical (fun r inside => canonical r (List.mem_cons_of_mem _ inside)) other
      simp only [ruleClauses]
      generalize DemandRules.ruleClause rule = first at here
      generalize ruleClauses rules = second at later
      cases first <;> cases second <;> simp_all

theorem orientationClauses_canonical {language : LanguageDef.Source} {equation : Equation} {orientation : Orientation}
    (canonical : (orientedRule equation orientation).right.hasCanonicalBinderMetadata = true) (other : String) :
    orientationClauses language equation orientation ≠ .error (.binderNames other) := by
  unfold orientationClauses
  split
  · split
    · have n1 := tripleChecked_canonical (lower := tripleClause) (relation := equationRelation)
        (name := equation.name) (left := (orientedRule equation orientation).left) (premises := equation.premises)
        canonical other
      have n2 := tripleChecked_canonical (lower := converseClause) (relation := equationRelation)
        (name := equation.name) (left := (orientedRule equation orientation).left) (premises := equation.premises)
        canonical other
      generalize tripleChecked tripleClause equationRelation equation.name (orientedRule equation orientation).left
        (orientedRule equation orientation).right equation.premises = r1 at n1
      generalize tripleChecked converseClause equationRelation equation.name
        (orientedRule equation orientation).left (orientedRule equation orientation).right equation.premises = r2
        at n2
      cases r1 <;> cases r2 <;> simp_all
    · split
      · split <;> simp
      · simp
  · simp

theorem equationClauses_canonical {language : LanguageDef.Source} {equation : Equation}
    (leftCanonical : equation.left.hasCanonicalBinderMetadata = true)
    (rightCanonical : equation.right.hasCanonicalBinderMetadata = true) (other : String) :
    equationClauses language equation ≠ .error (.binderNames other) := by
  have n1 := orientationClauses_canonical (language := language) (equation := equation) (orientation := .forward)
    rightCanonical other
  have n2 := orientationClauses_canonical (language := language) (equation := equation) (orientation := .reverse)
    leftCanonical other
  unfold equationClauses
  split
  · simp
  · split
    · simp
    · generalize orientationClauses language equation .forward = r1 at n1
      generalize orientationClauses language equation .reverse = r2 at n2
      cases r1 <;> cases r2 <;> simp_all
      split <;> simp

theorem allEquationClauses_canonical {language : LanguageDef.Source} : ∀ {equations : List Equation},
    (∀ e ∈ equations, e.left.hasCanonicalBinderMetadata = true ∧ e.right.hasCanonicalBinderMetadata = true) →
      ∀ other, allEquationClauses language equations ≠ .error (.binderNames other)
  | [], _, _ => by simp [allEquationClauses]
  | equation :: equations, canonical, other => by
      have here := equationClauses_canonical (language := language) (canonical equation List.mem_cons_self).1
        (canonical equation List.mem_cons_self).2 other
      have later := allEquationClauses_canonical (language := language)
        (fun e inside => canonical e (List.mem_cons_of_mem _ inside)) other
      simp only [allEquationClauses]
      generalize equationClauses language equation = first at here
      generalize allEquationClauses language equations = second at later
      cases first <;> cases second <;> simp_all

/-- **The canonical presentation is never refused for binder display names.** -/
theorem clausesOf_canonical (language : LanguageDef.Source) (supply : List String) (other : String) :
    clausesOf language.eraseBinderMetadata supply ≠ .error (.binderNames other) := by
  have rules := ruleClauses_canonical (rules := language.eraseBinderMetadata.rewrites)
    (fun rule inside => (LanguageDef.Source.rule_canonical inside).2.1) other
  have equations := allEquationClauses_canonical (language := language.eraseBinderMetadata)
    (equations := language.eraseBinderMetadata.equations)
    (fun e inside => LanguageDef.Source.equation_canonical inside) other
  unfold clausesOf
  generalize ruleClauses language.eraseBinderMetadata.rewrites = first at rules
  generalize allEquationClauses language.eraseBinderMetadata language.eraseBinderMetadata.equations = second
    at equations
  cases first <;> cases second <;> simp_all

theorem compile_eq (language : LanguageDef.Source) (supply : List String) :
    compile language supply = (clausesOf language.eraseBinderMetadata supply).map fun program =>
      runRules program moves := rfl

/-- What the compiler refuses does not depend on the supply. -/
theorem clausesOf_supply {language : LanguageDef.Source} {supply : List String} {program : List Clause}
    (computed : clausesOf language supply = .ok program) (other : List String) :
    ∃ program', clausesOf language other = .ok program' := by
  unfold clausesOf at computed ⊢
  split at computed
  · exact ⟨_, rfl⟩
  · cases computed
  · cases computed

/-! ## Rows of arguments -/

theorem encodeList_eq_listRow : ∀ terms : List Pattern, encodeList terms = UnificationClauses.listRow (terms.map encode)
  | [] => rfl
  | term :: terms => by simp [encodeList, UnificationClauses.listRow, encodeList_eq_listRow terms]

theorem inst_argumentsTerm (θ : ℕ → Expr) (arity index : ℕ) (replacement : Tm) :
    inst θ (argumentsTerm arity index replacement) = UnificationClauses.listRow ((List.range arity).map
      fun position => if position = index then inst θ replacement else θ position) := by
  simp only [argumentsTerm, inst_listTerm, List.map_map]
  congr 1
  refine List.map_congr_left fun position _ => ?_
  by_cases same : position = index <;> simp [same]

/-- The arguments a clause's unknowns read are the arguments at those unknowns. -/
theorem arguments_of_inst {θ : ℕ → Expr} {arity : ℕ} {arguments : List Pattern}
    (same : inst θ (argumentsTerm arity arity (.var arity)) = encodeList arguments) :
    arguments.length = arity ∧ ∀ (position : ℕ) (below : position < arguments.length),
      θ position = encode arguments[position] := by
  rw [inst_argumentsTerm, encodeList_eq_listRow] at same
  have lists := UnificationClauses.listRow_injective same
  have lengths := congrArg List.length lists
  simp only [List.length_map, List.length_range] at lengths
  refine ⟨lengths.symm, fun position below => ?_⟩
  have at_ := congrArg (fun list => list[position]?) lists
  have inRange : position < arity := lengths ▸ below
  simp only [List.getElem?_map, List.getElem?_range inRange, Option.map_some, List.getElem?_eq_getElem below,
    Option.some.injEq, ite_eq_right (Nat.ne_of_lt inRange)] at at_
  exact at_

/-- The arguments a clause writes, the one at `index` replaced. -/
theorem inst_argumentsTerm_set {θ : ℕ → Expr} {arguments : List Pattern} {index : ℕ} {replacement : Tm}
    {replaced : Pattern}
    (values : ∀ (position : ℕ) (below : position < arguments.length), θ position = encode arguments[position])
    (replacing : inst θ replacement = encode replaced) :
    inst θ (argumentsTerm arguments.length index replacement) = encodeList (arguments.set index replaced) := by
  rw [inst_argumentsTerm, encodeList_eq_listRow]
  congr 1
  refine List.ext_getElem (by simp) fun position below _ => ?_
  simp only [List.length_map, List.length_range] at below
  simp only [List.getElem_map, List.getElem_range, List.getElem_set]
  by_cases same : position = index
  · subst same
    simp [replacing]
  · simp [same, Ne.symm same, values position below]

/-- The arguments a clause reads, at the unknowns of their positions. -/
theorem inst_argumentsTerm_read {θ : ℕ → Expr} {arguments : List Pattern} {replacement : Tm}
    (values : ∀ (position : ℕ) (below : position < arguments.length), θ position = encode arguments[position]) :
    inst θ (argumentsTerm arguments.length arguments.length replacement) = encodeList arguments := by
  rw [inst_argumentsTerm, encodeList_eq_listRow]
  congr 1
  refine List.ext_getElem (by simp) fun position below _ => ?_
  simp only [List.length_map, List.length_range] at below
  simp [Nat.ne_of_lt below, values position below]

theorem set_middle {α : Type} (before : List α) (old new : α) (after : List α) :
    (before ++ old :: after).set before.length new = before ++ new :: after := by
  induction before with
  | nil => rfl
  | cons head tail ih => simp [ih]

/-- The argument a clause writes has the representation of its parameter. -/
theorem representation_of_inst {θ : ℕ → Expr} {parameter : TermParam} {arity body : ℕ} {argument : Pattern}
    (same : inst θ (representationTerm parameter (.var arity) (.var body)) = encode argument) :
    MatchesParameterRepresentation parameter argument := by
  cases parameter with
  | simple => trivial
  | abstractionNamed =>
      simp only [representationTerm, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm] at same
      obtain ⟨binder, inner, rfl, binderIs, -⟩ := encode_lambda_inv same
      cases binder with
      | none => trivial
      | some _ => simp [optionRow] at binderIs
  | multiAbstractionNamed =>
      simp only [representationTerm, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm] at same
      obtain ⟨count, binders, inner, rfl, -, bindersIs, -⟩ := encode_multiLambda_inv same
      cases binders with
      | nil => trivial
      | cons _ _ => simp [namesRow] at bindersIs

/-- An argument of a parameter's representation is an instance of the parameter's row pattern. The row pattern
reads binders without labels, so the argument is one without labels. -/
theorem representation_row {parameter : TermParam} {argument : Pattern}
    (represented : MatchesParameterRepresentation parameter argument)
    (canonical : argument.hasCanonicalBinderMetadata = true) :
    ∃ arityRow bodyRow : Expr, ∀ (θ : ℕ → Expr) (arity body : ℕ), θ arity = arityRow → θ body = bodyRow →
      inst θ (representationTerm parameter (.var arity) (.var body)) = encode argument := by
  cases parameter with
  | simple => exact ⟨.sym 0, encode argument, fun θ _ _ _ bodyIs => by simpa [representationTerm] using bodyIs⟩
  | abstractionNamed binderName bodyName type =>
      obtain ⟨label, inner, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, Option.isNone_iff_eq_none] at canonical
      obtain ⟨rfl, -⟩ := canonical
      exact ⟨.sym 0, encode inner, fun θ _ _ _ bodyIs => by
        simp [representationTerm, bodyIs, encode, optionRow]⟩
  | multiAbstractionNamed binderNames bodyName type =>
      obtain ⟨count, labels, inner, rfl⟩ :=
        (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, List.isEmpty_iff] at canonical
      obtain ⟨rfl, -⟩ := canonical
      exact ⟨numeral count, encode inner, fun θ _ _ arityIs bodyIs => by
        simp [representationTerm, arityIs, bodyIs, encode, namesRow]⟩

/-- Arguments typed around one argument are typed with any argument of the parameter's representation and type. -/
theorem argumentsHaveTypes_append_cons {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr} :
    ∀ {before : List Pattern} {beforeParams : List TermParam} {argument : Pattern} {after : List Pattern}
      {parameter : TermParam} {afterParams : List TermParam} {expected : TypeExpr},
      ArgumentsHaveTypes language free bound before beforeParams →
      MatchesParameterRepresentation parameter argument → parameterType? parameter = some expected →
      HasType language free bound argument expected → ArgumentsHaveTypes language free bound after afterParams →
      ArgumentsHaveTypes language free bound (before ++ argument :: after) (beforeParams ++ parameter :: afterParams)
  | _, _, _, _, _, _, _, .nil, represented, typed, argumentTyped, afterTyped =>
      .cons represented typed argumentTyped afterTyped
  | _, _, _, _, _, _, _, .cons headRepresented headTyped headArgument rest, represented, typed, argumentTyped,
      afterTyped =>
      .cons headRepresented headTyped headArgument
        (argumentsHaveTypes_append_cons rest represented typed argumentTyped afterTyped)

/-- Elements typed around one element are typed with any element of the type. -/
theorem elementsHaveType_replace {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
    {element : TypeExpr} {before after : List Pattern} {old new : Pattern}
    (typed : ElementsHaveType language free bound (before ++ old :: after) element)
    (newTyped : HasType language free bound new element) :
    ElementsHaveType language free bound (before ++ new :: after) element := by
  simpa only [set_middle] using typed.set before.length newTyped

/-! ## Equation steps at typed places -/

section Steps

variable {relEnv : RelationEnv} {language : LanguageDef.Source} {program : List Clause}

/-- The typing clauses of a program with the laws, whatever relations they are asked under. -/
theorem typingProgram_of (equations : EquationClauses language program) (notFree : language.isEquationFree = false)
    (R : Relations) : TypingClauses.TypingProgram language R program := by
  have typing := (equations.laws notFree _ (premiseRelations_names RelationEnv.empty language)).typed.typing
  exact ⟨typing.included, typing.grammar, typing.only⟩

/-- **A derivation of an equation step at a place is an instance of a generator clause at a typed place of the term**,
and a derivation inside a list is one inside one element. The congruence clauses descend as the grammar types the
term, and each frame puts back an argument of its parameter's representation: what the generator clauses state at the
redexes of a typed term, at their places, the derivation states at the term, the term with the contractum typed at the
same descent. -/
theorem derivesAt_inContext (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (equations : EquationClauses language program)
    {P : List TypeExpr → TypeExpr → Pattern → Prop} {Q : List TypeExpr → TypeExpr → Pattern → Pattern → Prop}
    (generators : ∀ (depth : ℕ) (c : Clause) (θ : ℕ → Expr) (bound : List TypeExpr) (type : TypeExpr)
      (redex : Pattern), P bound type redex → HasType language FreeTypeContext.empty bound redex type →
      GeneratorClause language c →
      inst θ c.input = placeRow bound type redex →
      (∀ g ∈ c.body, goalHolds (premiseRelations relEnv language)
        (DerivesAt (premiseRelations relEnv language) program depth) θ g) →
      ∃ contractum, inst θ c.output = encode contractum ∧
        HasType language FreeTypeContext.empty bound contractum type ∧ Q bound type redex contractum) :
    ∀ depth : ℕ,
    (∀ (bound : List TypeExpr) (type : TypeExpr) (s : Pattern) (w : Expr),
      HasType language FreeTypeContext.empty bound s type →
      (∀ (context : OneHoleContext) (redex : Pattern) (holeBound : List TypeExpr) (holeType : TypeExpr),
        TypedAt language FreeTypeContext.empty redex context bound type holeBound holeType → s = context.fill redex →
          P holeBound holeType redex) →
      DerivesAt (premiseRelations relEnv language) program depth equationRelation (placeRow bound type s) w →
        ∃ (context : OneHoleContext) (redex contractum : Pattern) (holeBound : List TypeExpr) (holeType : TypeExpr),
          TypedAt language FreeTypeContext.empty redex context bound type holeBound holeType ∧
          TypedAt language FreeTypeContext.empty contractum context bound type holeBound holeType ∧
          s = context.fill redex ∧ w = encode (context.fill contractum) ∧ Q holeBound holeType redex contractum) ∧
    (∀ (bound : List TypeExpr) (element : TypeExpr) (xs : List Pattern) (w : Expr),
      ElementsHaveType language FreeTypeContext.empty bound xs element →
      (∀ (before : List Pattern) (context : OneHoleContext) (redex : Pattern) (after : List Pattern)
        (holeBound : List TypeExpr) (holeType : TypeExpr), xs = before ++ context.fill redex :: after →
        TypedAt language FreeTypeContext.empty redex context bound element holeBound holeType →
          P holeBound holeType redex) →
      DerivesAt (premiseRelations relEnv language) program depth elementRelation (placeListRow bound element xs) w →
        ∃ (before : List Pattern) (context : OneHoleContext) (redex contractum : Pattern) (after : List Pattern)
          (holeBound : List TypeExpr) (holeType : TypeExpr),
          xs = before ++ context.fill redex :: after ∧
          TypedAt language FreeTypeContext.empty redex context bound element holeBound holeType ∧
          TypedAt language FreeTypeContext.empty contractum context bound element holeBound holeType ∧
          w = encodeList (before ++ context.fill contractum :: after) ∧ Q holeBound holeType redex contractum) := by
  intro depth
  induction depth with
  | zero => exact ⟨fun _ _ _ _ _ _ derived => derived.elim, fun _ _ _ _ _ _ derived => derived.elim⟩
  | succ depth ih =>
    constructor
    · intro bound type s w typed occurs derived
      obtain ⟨c, member, isEquation, θ, input, output, goals⟩ := derived
      rcases equations.onlyThese c member (.inl isEquation) with generator | ⟨inCongruence, notFree⟩
      · obtain ⟨contractum, outputIs, contractumTyped, holds⟩ :=
          generators depth c θ bound type s (occurs .hole s bound type (.here typed) rfl) typed generator input goals
        exact ⟨.hole, s, contractum, bound, type, .here typed, .here contractumTyped, rfl,
          output.symm.trans outputIs, holds⟩
      · rcases List.mem_append.mp inCongruence with inFrames | inRules
        · simp only [frameClauses, List.mem_cons, List.not_mem_nil, or_false] at inFrames
          rcases inFrames with rfl | rfl | rfl | rfl | rfl
          · -- the body of a binder
            have asked := goals _ List.mem_cons_self
            simp only [lambdaClause, placeRow, inst_placeTerm, inst_arrowRowTerm,
              RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown,
              Expr.app.injEq, goalHolds] at input output asked
            obtain ⟨contextIs, typeIs, termIs⟩ := input
            obtain ⟨domain, codomain, rfl, domainIs, codomainIs⟩ := TypingClauses.typeRow_arrow_inv typeIs
            obtain ⟨binder, body, rfl, binderIs, bodyIs⟩ := encode_lambda_inv termIs
            cases typed with
            | lambda bodyTyped =>
                rw [domainIs, contextIs, codomainIs, bodyIs, ← TypingClauses.contextRow_cons] at asked
                obtain ⟨context, redex, contractum, holeBound, holeType, selected, replaced, rfl, contractumIs,
                  holds⟩ := ih.1 _ _ _ _ bodyTyped (fun context redex holeBound holeType selected shape =>
                    occurs (.lambda binder context) redex holeBound holeType (.lambda selected)
                      (by rw [shape]; rfl)) asked
                refine ⟨.lambda binder context, redex, contractum, holeBound, holeType, .lambda selected,
                  .lambda replaced, rfl, ?_, holds⟩
                rw [← output, binderIs, contractumIs]
                simp [encode, OneHoleContext.fill]
          · -- the body of a binder of several names
            have replicated := goals _ List.mem_cons_self
            have asked := goals _ (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [multiLambdaClause, placeRow, inst_placeTerm, inst_arrowRowTerm,
              inst_binderRowTerm, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
              DemandTransformation.inst_unknown, Expr.app.injEq] at input output
            simp only [inst_placeTerm, RootRewritesOnTheStep.inst_appTerm,
              DemandTransformation.inst_unknown, goalHolds, UnificationClauses.triple] at asked replicated
            obtain ⟨contextIs, typeIs, termIs⟩ := input
            obtain ⟨domainType, codomain, rfl, domainIs, codomainIs⟩ := TypingClauses.typeRow_arrow_inv typeIs
            obtain ⟨domain, rfl, binderIs⟩ := TypingClauses.typeRow_multiBinder_inv domainIs
            obtain ⟨arity, binders, body, rfl, arityIs, bindersIs, bodyIs⟩ := encode_multiLambda_inv termIs
            cases typed with
            | multiLambda bodyTyped =>
                rw [arityIs, binderIs, contextIs] at replicated
                have extended := TypingClauses.replicate_sound (typingProgram_of equations notFree _)
                  depth arity (TypingUnknowns.typeTerm domain) (bound.map TypingUnknowns.typeTerm) _
                  (by rw [← TypingClauses.contextRow_eq]; exact replicated)
                rw [TypingClauses.contextRow_append_replicate] at extended
                rw [extended, codomainIs, bodyIs] at asked
                obtain ⟨context, redex, contractum, holeBound, holeType, selected, replaced, rfl, contractumIs,
                  holds⟩ := ih.1 _ _ _ _ bodyTyped (fun context redex holeBound holeType selected shape =>
                    occurs (.multiLambda arity binders context) redex holeBound holeType (.multiLambda selected)
                      (by rw [shape]; rfl)) asked
                refine ⟨.multiLambda arity binders context, redex, contractum, holeBound, holeType,
                  .multiLambda selected, .multiLambda replaced, rfl, ?_, holds⟩
                rw [← output, arityIs, bindersIs, contractumIs]
                simp [encode, OneHoleContext.fill]
          · -- an element of a collection of a collection type
            have asked := goals _ List.mem_cons_self
            simp only [collectionClause, placeRow, inst_placeTerm, inst_collectionRowTerm,
              RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown,
              Expr.app.injEq, goalHolds] at input output asked
            obtain ⟨contextIs, typeIs, termIs⟩ := input
            obtain ⟨kind, elements, rest, rfl, kindIs, elementsIs, restIs⟩ := encode_collection_inv termIs
            rw [kindIs] at typeIs output
            obtain ⟨element, rfl, elementIs⟩ := TypingClauses.typeRow_collection_inv typeIs
            cases typed with
            | collection elementsTyped =>
                rw [contextIs, elementIs, elementsIs] at asked
                obtain ⟨before, context, redex, contractum, after, holeBound, holeType, rfl, selected, replaced,
                  listed, holds⟩ := ih.2 _ _ _ _ elementsTyped (fun before context redex after holeBound holeType shape
                    selected => occurs (.collection kind before context after rest) redex holeBound holeType
                      (.collection (shape ▸ elementsTyped) selected) (by rw [shape]; rfl)) asked
                refine ⟨.collection kind before context after rest, redex, contractum, holeBound, holeType,
                  .collection elementsTyped selected,
                  .collection (elementsHaveType_replace elementsTyped replaced.source_typed) replaced, rfl, ?_,
                  holds⟩
                rw [← output, listed, restIs]
                simp [encode, OneHoleContext.fill]
          · exact absurd isEquation (by decide)
          · exact absurd isEquation (by decide)
        · obtain ⟨rule, ruleIn, inRule⟩ := List.mem_flatMap.mp inRules
          unfold ruleCongruenceClauses at inRule
          split at inRule
          · -- an element of a bare collection
            rename_i kind element carrier
            obtain rfl := List.mem_singleton.mp inRule
            obtain ⟨parameterName, shape⟩ : ∃ parameterName,
                rule.bareParams = [.simple parameterName (.collection kind element)] := by
              rcases TypingClauses.bareCarrier?_spec rule with ⟨kind', element', found, parameterName, shape⟩ |
                ⟨none, -⟩
              · rw [carrier, Option.some.injEq, Prod.mk.injEq] at found
                obtain ⟨rfl, rfl⟩ := found
                exact ⟨parameterName, shape⟩
              · rw [carrier] at none
                cases none
            have asked := goals _ List.mem_cons_self
            simp only [carrierClause, placeRow, inst_placeTerm, inst_constRowTerm,
              inst_typeRowTerm_eq, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
              DemandTransformation.inst_unknown, Expr.app.injEq, goalHolds] at input output asked
            obtain ⟨contextIs, typeIs, termIs⟩ := input
            obtain rfl := TypingClauses.typeRow_base_inv typeIs
            obtain ⟨kind', elements, rest, rfl, kindIs, elementsIs, restIs⟩ := encode_collection_inv termIs
            obtain rfl := Mettapedia.OSLF.MeTTaIL.PatternCode.collectionCode_injective (Expr.sym.inj kindIs)
            rcases hasType_collection_inversion typed with ⟨_, sameType, _⟩ |
              ⟨other, otherName, otherElement, otherIn, otherShape, sameType, elementsTyped⟩
            · cases sameType
            · obtain rfl : otherElement = element :=
                choice otherIn ruleIn otherShape shape (TypeExpr.base.inj sameType).symm
              rw [contextIs, elementsIs] at asked
              obtain ⟨before, context, redex, contractum, after, holeBound, holeType, rfl, selected, replaced,
                listed, holds⟩ := ih.2 _ _ _ _ elementsTyped (fun before context redex after holeBound holeType shape'
                  selected => occurs (.collection kind before context after rest) redex holeBound holeType
                    (.collectionConstructor ruleIn shape (shape' ▸ elementsTyped) selected) (by rw [shape']; rfl))
                  asked
              refine ⟨.collection kind before context after rest, redex, contractum, holeBound, holeType,
                .collectionConstructor ruleIn shape elementsTyped selected,
                .collectionConstructor ruleIn shape (elementsHaveType_replace elementsTyped replaced.source_typed)
                  replaced, rfl, ?_, holds⟩
              rw [← output, listed, restIs]
              simp [encode, OneHoleContext.fill]
          · -- an argument of a constructor
            obtain ⟨index, parameter, expected, found, parameterTyped, rfl⟩ := mem_argumentClauses.mp inRule
            have asked := goals _ List.mem_cons_self
            simp only [argumentClause, placeRow, inst_placeTerm, inst_constRowTerm,
              inst_typeRowTerm_eq, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
              DemandTransformation.inst_unknown, Expr.app.injEq, goalHolds] at input output asked
            obtain ⟨contextIs, typeIs, termIs⟩ := input
            obtain rfl := TypingClauses.typeRow_base_inv typeIs
            obtain ⟨label, arguments, rfl, labelIs, argumentsIs⟩ := encode_apply_inv termIs
            obtain rfl := RootRewritesOnTheStep.labelCode_injective (Expr.sym.inj labelIs).symm
            obtain ⟨lengthIs, values⟩ := arguments_of_inst argumentsIs
            obtain ⟨other, otherIn, otherLabel, otherNotBare, -, argumentsTyped⟩ := hasType_apply_inversion typed
            obtain rfl : rule = other := (List.inj_on_of_nodup_map
              (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid) otherIn ruleIn otherLabel.symm).symm
            have inBounds : index < arguments.length := by
              rw [lengthIs]
              exact (List.getElem?_eq_some_iff.mp found).1
            have split : arguments = arguments.take index ++ arguments[index] :: arguments.drop (index + 1) := by
              conv_lhs => rw [← List.take_append_drop index arguments, List.drop_eq_getElem_cons inBounds]
            rw [split] at argumentsTyped
            obtain ⟨beforeParams, parameter', afterParams, expected', shape, length, beforeTyped, -, expectedIs,
              middleTyped, afterTyped⟩ := argumentsTyped.append_cons_split
            have lengthBefore : beforeParams.length = index := by
              rw [length, List.length_take]
              omega
            have sameParameter : parameter' = parameter := by
              have at_ := congrArg (fun list => list[index]?) shape
              simp only [found, List.getElem?_append_right (le_of_eq lengthBefore), lengthBefore,
                Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at at_
              exact at_.symm
            subst sameParameter
            obtain rfl : expected' = expected := Option.some.inj (expectedIs.symm.trans parameterTyped)
            rw [contextIs, values index inBounds] at asked
            obtain ⟨context, redex, contractum, holeBound, holeType, selected, replaced, middleIs, contractumIs,
              holds⟩ := ih.1 _ _ _ _ middleTyped (fun context redex holeBound holeType selected middleIs =>
                occurs (.apply rule.label (arguments.take index) context (arguments.drop (index + 1))) redex holeBound
                  holeType (.application ruleIn otherNotBare (middleIs ▸ argumentsTyped) shape (by rw [length])
                    expectedIs selected) (by simp only [OneHoleContext.fill]; rw [← middleIs]; exact congrArg _ split))
                asked
            have represented := representation_of_inst contractumIs
            refine ⟨.apply rule.label (arguments.take index) context (arguments.drop (index + 1)), redex, contractum,
              holeBound, holeType, ?_, ?_, ?_, ?_, holds⟩
            · refine .application ruleIn otherNotBare ?_ shape (by rw [length]) expectedIs selected
              rw [← middleIs]
              exact argumentsTyped
            · refine .application ruleIn otherNotBare ?_ shape (by rw [length]) expectedIs replaced
              rw [shape]
              exact argumentsHaveTypes_append_cons beforeTyped represented expectedIs
                replaced.source_typed afterTyped
            · simp only [OneHoleContext.fill]
              rw [← middleIs]
              exact congrArg _ split
            · rw [← output]
              have filled := inst_argumentsTerm_set (θ := θ) (index := index) values contractumIs
              rw [lengthIs] at filled
              rw [filled, List.set_eq_take_append_cons_drop, ite_eq_left inBounds]
              simp [encode, OneHoleContext.fill]
    · intro bound element xs w typed occurs derived
      obtain ⟨c, member, isElement, θ, input, output, goals⟩ := derived
      rcases equations.onlyThese c member (.inr isElement) with generator | ⟨inCongruence, -⟩
      · exact absurd (isElement.symm.trans (GeneratorClause.relation generator)) relation_ne_element_equation
      · rcases List.mem_append.mp inCongruence with inFrames | inRules
        · simp only [frameClauses, List.mem_cons, List.not_mem_nil, or_false] at inFrames
          rcases inFrames with rfl | rfl | rfl | rfl | rfl
          · exact absurd isElement.symm relation_ne_element_equation
          · exact absurd isElement.symm relation_ne_element_equation
          · exact absurd isElement.symm relation_ne_element_equation
          · -- the first element
            have asked := goals _ List.mem_cons_self
            simp only [headClause, placeListRow, inst_placeTerm, RootRewritesOnTheStep.inst_appTerm,
              DemandTransformation.inst_unknown, Expr.app.injEq, goalHolds] at input output asked
            obtain ⟨contextIs, typeIs, listIs⟩ := input
            obtain ⟨x, rest, rfl, xIs, restIs⟩ := encodeList_cons_inv listIs
            cases typed with
            | cons xTyped restTyped =>
                rw [contextIs, typeIs, xIs] at asked
                obtain ⟨context, redex, contractum, holeBound, holeType, selected, replaced, rfl, contractumIs,
                  holds⟩ := ih.1 _ _ _ _ xTyped (fun context redex holeBound holeType selected shape =>
                    occurs [] context redex rest holeBound holeType (by rw [shape]; rfl) selected) asked
                refine ⟨[], context, redex, contractum, rest, holeBound, holeType, rfl, selected, replaced, ?_, holds⟩
                rw [← output, contractumIs, restIs]
                rfl
          · -- a later element
            have asked := goals _ List.mem_cons_self
            simp only [tailClause, placeListRow, inst_placeTerm, RootRewritesOnTheStep.inst_appTerm,
              DemandTransformation.inst_unknown, Expr.app.injEq, goalHolds] at input output asked
            obtain ⟨contextIs, typeIs, listIs⟩ := input
            obtain ⟨x, rest, rfl, xIs, restIs⟩ := encodeList_cons_inv listIs
            cases typed with
            | cons xTyped restTyped =>
                rw [contextIs, typeIs, restIs] at asked
                obtain ⟨before, context, redex, contractum, after, holeBound, holeType, rfl, selected, replaced,
                  listed, holds⟩ := ih.2 _ _ _ _ restTyped (fun before context redex after holeBound holeType shape
                    selected => occurs (x :: before) context redex after holeBound holeType (by rw [shape]; rfl)
                      selected) asked
                refine ⟨x :: before, context, redex, contractum, after, holeBound, holeType, rfl, selected, replaced,
                  ?_, holds⟩
                rw [← output, xIs, listed]
                rfl
        · obtain ⟨rule, -, inRule⟩ := List.mem_flatMap.mp inRules
          unfold ruleCongruenceClauses at inRule
          split at inRule
          · obtain rfl := List.mem_singleton.mp inRule
            exact absurd isElement.symm relation_ne_element_equation
          · obtain ⟨_, _, _, _, -, rfl⟩ := mem_argumentClauses.mp inRule
            exact absurd isElement.symm relation_ne_element_equation

/-- One equation step of an element is a derivation inside the list. -/
theorem elements_complete (equations : EquationClauses language program) (notFree : language.isEquationFree = false)
    {bound : List TypeExpr} {element : TypeExpr} {u v : Pattern}
    (derived : Derives (premiseRelations relEnv language) program equationRelation (placeRow bound element u)
      (encode v)) :
    ∀ (before after : List Pattern), Derives (premiseRelations relEnv language) program elementRelation
      (placeListRow bound element (before ++ u :: after)) (encodeList (before ++ v :: after))
  | [], after => by
      have clause := derives_of_clause (equations.congruence notFree headClause (by simp [congruenceClauses, frameClauses]))
        (pick [contextRow bound, typeRow element, encode u, encodeList after, encode v]) (fun g inside => by
          simp only [headClause, List.mem_cons, List.not_mem_nil, or_false] at inside
          subst inside
          simpa [goalHolds, pick, placeRow] using derived)
      simpa [headClause, pick, placeListRow, encodeList] using clause
  | b :: before, after => by
      have clause := derives_of_clause (equations.congruence notFree tailClause (by simp [congruenceClauses, frameClauses]))
        (pick [contextRow bound, typeRow element, encode b, encodeList (before ++ u :: after),
          encodeList (before ++ v :: after)]) (fun g inside => by
          simp only [tailClause, List.mem_cons, List.not_mem_nil, or_false] at inside
          subst inside
          simpa [goalHolds, pick, placeListRow] using elements_complete equations notFree derived before after)
      simpa [tailClause, pick, placeListRow, encodeList] using clause

/-- A carrier clause lifts an element-relation derivation at its declared element type. -/
theorem derives_carrierClause {kind : CollType} {element : TypeExpr} {category : String}
    {bound : List TypeExpr} {before after : List Pattern} {rest : Option String}
    (member : carrierClause kind element category ∈ program)
    (listed : Derives (premiseRelations relEnv language) program elementRelation
      (placeListRow bound element before) (encodeList after)) :
    Derives (premiseRelations relEnv language) program equationRelation
      (placeRow bound (.base category) (.collection kind before rest))
      (encode (.collection kind after rest)) := by
  have clause := derives_of_clause member
    (pick [contextRow bound, encodeList before, optionRow rest, encodeList after]) (fun g inside => by
      simp only [carrierClause, List.mem_singleton] at inside
      subst inside
      simpa [goalHolds, pick, placeListRow, TypingClauses.typeRow] using listed)
  simpa [carrierClause, pick, placeRow, encode, TypingClauses.typeRow,
    TypingUnknowns.typeTerm, TypingClauses.termRow_const] using clause

/-! ### Typing descents through one frame -/

theorem typedAt_apply_inv {free : FreeTypeContext} {focus : Pattern} {label : String} {before after : List Pattern}
    {inner : OneHoleContext} {bound focusBound : List TypeExpr} {type result : TypeExpr}
    (selected : TypedAt language free focus (.apply label before inner after) bound type focusBound result) :
    ∃ rule beforeParams parameter afterParams expected, rule ∈ language.terms ∧ ¬ UsesBareCollection rule ∧
      label = rule.label ∧ type = .base rule.category ∧
      ArgumentsHaveTypes language free bound (before ++ inner.fill focus :: after) rule.params ∧
      rule.params = beforeParams ++ parameter :: afterParams ∧ beforeParams.length = before.length ∧
      parameterType? parameter = some expected ∧ TypedAt language free focus inner bound expected focusBound result := by
  cases selected with
  | application member ordinary arguments shape length expected innerSelected =>
      exact ⟨_, _, _, _, _, member, ordinary, rfl, rfl, arguments, shape, length, expected, innerSelected⟩

theorem typedAt_lambda_inv {free : FreeTypeContext} {focus : Pattern} {binder : Option String}
    {inner : OneHoleContext} {bound focusBound : List TypeExpr} {domain codomain result : TypeExpr}
    (selected : TypedAt language free focus (.lambda binder inner) bound (.arrow domain codomain) focusBound result) :
    TypedAt language free focus inner (domain :: bound) codomain focusBound result := by
  cases selected with
  | lambda innerSelected => exact innerSelected

theorem typedAt_multiLambda_inv {free : FreeTypeContext} {focus : Pattern} {arity : ℕ} {binders : List String}
    {inner : OneHoleContext} {bound focusBound : List TypeExpr} {domain codomain result : TypeExpr}
    (selected : TypedAt language free focus (.multiLambda arity binders inner) bound
      (.arrow (.multiBinder domain) codomain) focusBound result) :
    TypedAt language free focus inner (List.replicate arity domain ++ bound) codomain focusBound result := by
  cases selected with
  | multiLambda innerSelected => exact innerSelected

theorem typedAt_collection_inv {free : FreeTypeContext} {focus : Pattern} {kind : CollType}
    {before after : List Pattern} {inner : OneHoleContext} {rest : Option String}
    {bound focusBound : List TypeExpr} {element result : TypeExpr}
    (selected : TypedAt language free focus (.collection kind before inner after rest) bound (.collection kind element)
      focusBound result) :
    TypedAt language free focus inner bound element focusBound result := by
  cases selected with
  | collection _ innerSelected => exact innerSelected

/-- Read the element type used by a particular collection descent. -/
theorem typedAt_collection_child {free : FreeTypeContext} {focus : Pattern} {kind : CollType}
    {before after : List Pattern} {inner : OneHoleContext} {rest : Option String}
    {bound focusBound : List TypeExpr} {type result : TypeExpr}
    (selected : TypedAt language free focus (.collection kind before inner after rest)
      bound type focusBound result) :
    ∃ element, TypedAt language free focus inner bound element focusBound result := by
  cases selected with
  | collection _ child => exact ⟨_, child⟩
  | collectionConstructor _ _ _ child => exact ⟨_, child⟩

theorem typedAt_carrier_inv (choice : CollectionChoiceDeterministic language) {free : FreeTypeContext}
    {focus : Pattern} {rule : GrammarRule} {parameter : String} {kind : CollType} {element : TypeExpr}
    (member : rule ∈ language.terms) (shape : rule.bareParams = [.simple parameter (.collection kind element)])
    {before after : List Pattern} {inner : OneHoleContext} {rest : Option String}
    {bound focusBound : List TypeExpr} {result : TypeExpr}
    {type : TypeExpr} (selected : TypedAt language free focus (.collection kind before inner after rest) bound type
      focusBound result) (typeIs : type = .base rule.category) :
    TypedAt language free focus inner bound element focusBound result := by
  cases selected with
  | collection _ _ => cases typeIs
  | collectionConstructor otherMember otherShape _ innerSelected =>
      exact (choice otherMember member otherShape shape (TypeExpr.base.inj typeIs)) ▸ innerSelected

/-- The source descent selects each congruence clause. The replacement
descent supplies the binding representation of the new arguments. -/
theorem complete_inContext (valid : language.validate = [])
    (equations : EquationClauses language program) (notFree : language.isEquationFree = false)
    {redex contractum : Pattern} {holeBound : List TypeExpr} {holeType : TypeExpr}
    (derived : Derives (premiseRelations relEnv language) program equationRelation (placeRow holeBound holeType redex)
      (encode contractum)) :
    ∀ {context : OneHoleContext} {bound : List TypeExpr} {type : TypeExpr},
      TypedAt language FreeTypeContext.empty redex context bound type holeBound holeType →
      ∀ {targetBound targetFocusBound : List TypeExpr} {targetType targetFocusType : TypeExpr},
        TypedAt language FreeTypeContext.empty contractum context targetBound targetType
          targetFocusBound targetFocusType →
        isObjectPattern (context.fill redex) = true →
        (context.fill contractum).hasCanonicalBinderMetadata = true →
        Derives (premiseRelations relEnv language) program equationRelation
          (placeRow bound type (context.fill redex)) (encode (context.fill contractum)) := by
  intro context bound type selected
  induction selected with
  | here _ =>
      intro _ _ _ _ _ _ _
      exact derived
  | @application rule before after inner bound focusBound expected result beforeParams afterParams parameter
      member ordinary arguments shape length parameterType innerSelected ih =>
      intro _ _ _ _ replaced object canonical
      have innerCanonical : (inner.fill contractum).hasCanonicalBinderMetadata = true := by
        simp only [OneHoleContext.fill, Pattern.hasCanonicalBinderMetadata] at canonical
        exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mp canonical _ (by simp)
      obtain ⟨rule', beforeParams', parameter', afterParams', _, member', -, labelIs, -,
        replacedArguments, shape', length', -, innerReplaced⟩ := typedAt_apply_inv replaced
      obtain rfl : rule = rule' := (List.inj_on_of_nodup_map
        (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid) member' member labelIs.symm).symm
      obtain ⟨sameBefore, sameTail⟩ := List.append_inj (shape.symm.trans shape') (length.trans length'.symm)
      obtain ⟨sameParameter, sameAfter⟩ := List.cons.inj sameTail
      subst beforeParams' parameter' afterParams'
      have innerObject : isObjectPattern (inner.fill redex) = true := by
        simp only [OneHoleContext.fill, isObjectPattern] at object
        exact (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mp object _ (by simp)
      have innerDerived := ih derived innerReplaced innerObject innerCanonical
      obtain ⟨splitBefore, splitParameter, splitAfter, -, splitShape, splitLength, -, represented, -, -, -⟩ :=
        replacedArguments.append_cons_split
      obtain ⟨-, splitTail⟩ := List.append_inj (splitShape.symm.trans shape) (splitLength.trans length.symm)
      obtain ⟨sameSplit, -⟩ := List.cons.inj splitTail
      subst splitParameter
      have arity : (before ++ inner.fill redex :: after).length = rule.params.length := arguments.length_eq
      have inBounds : before.length < (before ++ inner.fill redex :: after).length := by simp
      have found : rule.params[before.length]? = some parameter := by
        rw [shape, List.getElem?_append_right (le_of_eq length), length, Nat.sub_self]
        rfl
      have clauseIn :
          argumentClause rule.label rule.category rule.params.length before.length parameter expected ∈ program :=
        equations.congruence notFree _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨rule, member, by
          unfold ruleCongruenceClauses
          rw [TypingClauses.bareCarrier_none ordinary]
          exact mem_argumentClauses.mpr ⟨before.length, parameter, expected, found, parameterType, rfl⟩⟩))
      obtain ⟨arityRow, bodyRow, rowIs⟩ := representation_row represented innerCanonical
      let arguments := before ++ inner.fill redex :: after
      let θ : ℕ → Expr := fun position =>
        if below : position < arguments.length then encode arguments[position]
        else if position = arguments.length then contextRow bound
        else if position = arguments.length + 1 then bodyRow else arityRow
      have values : ∀ (position : ℕ) (below : position < arguments.length),
          θ position = encode arguments[position] := fun position below => by
        simp only [θ, dite_eq_left below]
      have contextIs : θ arguments.length = contextRow bound := by simp [θ]
      have bodyIs : θ (arguments.length + 1) = bodyRow := by
        simp only [θ]
        rw [dite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      have arityIs : θ (arguments.length + 2) = arityRow := by
        simp only [θ]
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have replacementIs := rowIs θ _ _ arityIs bodyIs
      have clause := derives_of_clause clauseIn θ (fun g inside => by
        simp only [argumentClause, List.mem_singleton] at inside
        subst inside
        simp only [goalHolds, inst_placeTerm, inst_typeRowTerm_eq, DemandTransformation.inst_unknown]
        rw [← arity, replacementIs, contextIs, values before.length inBounds]
        simpa [arguments, placeRow] using innerDerived)
      have inputIs : inst θ (argumentClause rule.label rule.category rule.params.length before.length parameter
          expected).input = placeRow bound (.base rule.category) (.apply rule.label arguments) := by
        simp only [argumentClause, inst_placeTerm, inst_constRowTerm, RootRewritesOnTheStep.inst_appTerm,
          RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown]
        rw [← arity, contextIs, inst_argumentsTerm_read values]
        rfl
      have outputIs : inst θ (argumentClause rule.label rule.category rule.params.length before.length parameter
          expected).output = encode (.apply rule.label (arguments.set before.length (inner.fill contractum))) := by
        simp only [argumentClause, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm]
        rw [← arity, inst_argumentsTerm_set values replacementIs]
        rfl
      rw [inputIs, outputIs, set_middle] at clause
      exact clause
  | @lambda binder inner bound focusBound domain codomain result innerSelected ih =>
      intro _ _ _ _ replaced object canonical
      cases replaced with
      | lambda innerReplaced =>
          simp only [OneHoleContext.fill, Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
          have innerDerived := ih derived innerReplaced
            (by simpa [OneHoleContext.fill, isObjectPattern] using object) canonical.2
          have clause := derives_of_clause (equations.congruence notFree lambdaClause
            (by simp [congruenceClauses, frameClauses]))
            (pick [contextRow bound, typeRow domain, typeRow codomain, optionRow binder, encode (inner.fill redex),
              encode (inner.fill contractum)]) (fun g inside => by
              simp only [lambdaClause, List.mem_cons, List.not_mem_nil, or_false] at inside
              subst inside
              simpa [goalHolds, pick, placeRow] using innerDerived)
          simpa [lambdaClause, pick, placeRow, encode, OneHoleContext.fill, TypingClauses.typeRow, TypingUnknowns.typeTerm,
            TypingClauses.termRow_arrowTerm] using clause
  | @multiLambda arity binders inner bound focusBound domain codomain result innerSelected ih =>
      intro _ _ _ _ replaced object canonical
      cases replaced with
      | multiLambda innerReplaced =>
          simp only [OneHoleContext.fill, Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
          have innerDerived := ih derived innerReplaced
            (by simpa [OneHoleContext.fill, isObjectPattern] using object) canonical.2
          have replicated : Derives (premiseRelations relEnv language) program replicateRelation
              (.app (.app (numeral arity) (typeRow domain)) (contextRow bound))
              (contextRow (List.replicate arity domain ++ bound)) := by
            have extended := TypingClauses.replicate_complete (typingProgram_of equations notFree
              (premiseRelations relEnv language)) (TypingUnknowns.typeTerm domain) (bound.map TypingUnknowns.typeTerm) arity
            rw [TypingClauses.contextRow_append_replicate, ← TypingClauses.contextRow_eq] at extended
            exact extended
          have clause := derives_of_clause (equations.congruence notFree multiLambdaClause
            (by simp [congruenceClauses, frameClauses]))
            (pick [contextRow bound, typeRow domain, typeRow codomain, numeral arity, namesRow binders,
              encode (inner.fill redex), contextRow (List.replicate arity domain ++ bound),
              encode (inner.fill contractum)]) (fun g inside => by
              simp only [multiLambdaClause, List.mem_cons, List.not_mem_nil, or_false] at inside
              rcases inside with rfl | rfl
              · simpa [goalHolds, pick, UnificationClauses.triple] using replicated
              · simpa [goalHolds, pick, placeRow] using innerDerived)
          simpa [multiLambdaClause, pick, placeRow, encode, OneHoleContext.fill, TypingClauses.typeRow,
            TypingUnknowns.typeTerm, TypingClauses.termRow_arrowTerm, TypingClauses.termRow_binderTerm] using clause
  | substBody _ _ _ => intro _ _ _ _ _ object _; simp [OneHoleContext.fill, isObjectPattern] at object
  | substReplacement _ _ _ => intro _ _ _ _ _ object _; simp [OneHoleContext.fill, isObjectPattern] at object
  | @collection kind before after inner rest bound focusBound element result elements innerSelected ih =>
      intro _ _ _ _ replaced object canonical
      have innerObject : isObjectPattern (inner.fill redex) = true := by
        simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true] at object
        exact (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mp object.2 _ (by simp)
      have innerCanonical : (inner.fill contractum).hasCanonicalBinderMetadata = true := by
        simp only [OneHoleContext.fill, Pattern.hasCanonicalBinderMetadata] at canonical
        exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mp canonical _ (by simp)
      obtain ⟨_, innerReplaced⟩ := typedAt_collection_child replaced
      have listed := elements_complete equations notFree
        (ih derived innerReplaced innerObject innerCanonical) before after
      have clause := derives_of_clause (equations.congruence notFree collectionClause
        (by simp [congruenceClauses, frameClauses]))
        (pick [contextRow bound, .sym (collectionCode kind), typeRow element,
          encodeList (before ++ inner.fill redex :: after), optionRow rest,
          encodeList (before ++ inner.fill contractum :: after)]) (fun g inside => by
          simp only [collectionClause, List.mem_cons, List.not_mem_nil, or_false] at inside
          subst inside
          simpa [goalHolds, pick, placeListRow, TypingClauses.typeRow] using listed)
      simpa [collectionClause, pick, placeRow, encode, OneHoleContext.fill, TypingClauses.typeRow,
        TypingUnknowns.typeTerm, TypingClauses.termRow_collectionTerm] using clause
  | @collectionConstructor rule parameter kind before after inner rest bound focusBound element result member shape
      elements innerSelected ih =>
      intro _ _ _ _ replaced object canonical
      have innerObject : isObjectPattern (inner.fill redex) = true := by
        simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true] at object
        exact (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mp object.2 _ (by simp)
      have innerCanonical : (inner.fill contractum).hasCanonicalBinderMetadata = true := by
        simp only [OneHoleContext.fill, Pattern.hasCanonicalBinderMetadata] at canonical
        exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mp canonical _ (by simp)
      obtain ⟨_, innerReplaced⟩ := typedAt_collection_child replaced
      have listed := elements_complete equations notFree
        (ih derived innerReplaced innerObject innerCanonical) before after
      have clauseIn : carrierClause kind element rule.category ∈ program :=
        equations.congruence notFree _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨rule, member, by
          unfold ruleCongruenceClauses
          rw [TypingClauses.bareCarrier_of_shape shape]
          exact List.mem_singleton_self _⟩))
      exact derives_carrierClause clauseIn listed

/-! ## Clauses read at a sort -/

theorem freshUnknown_not_mem {c : Clause} : freshUnknown c ∉ unknowns c.input ∧ freshUnknown c ∉ unknowns c.output ∧
    ∀ g ∈ c.body, freshUnknown c ∉ goalUnknowns g :=
  ⟨fun inside => Nat.lt_irrefl _ (freshUnknown_input inside),
    fun inside => Nat.lt_irrefl _ (freshUnknown_output inside),
    fun _ member inside => Nat.lt_irrefl _ (freshUnknown_body member inside)⟩

/-- The input of a clause read at a sort, at a place. -/
theorem atSort_input {type : TypeExpr} {c : Clause} {guards : ℕ → List Goal} {θ : ℕ → Expr}
    {bound : List TypeExpr} {type' : TypeExpr} {s : Pattern}
    (input : inst θ (atSort type c guards).input = placeRow bound type' s) :
    type' = type ∧ θ (freshUnknown c) = contextRow bound ∧ inst θ c.input = encode s := by
  simp only [atSort, inst_placeTerm, inst_typeRowTerm_eq, DemandTransformation.inst_unknown, placeRow,
    Expr.app.injEq] at input
  exact ⟨(TypingClauses.typeRow_injective input.2.1).symm, input.1, input.2.2⟩

/-- An instance of a clause, its context unknown set to a place's binder context. -/
theorem atSort_instance {type : TypeExpr} {c : Clause} {guards : ℕ → List Goal} (θ : ℕ → Expr)
    (bound : List TypeExpr) (s : Pattern) (input : inst θ c.input = encode s) :
    inst (Function.update θ (freshUnknown c) (contextRow bound)) (atSort type c guards).input = placeRow bound type s ∧
      inst (Function.update θ (freshUnknown c) (contextRow bound)) c.input = inst θ c.input ∧
      inst (Function.update θ (freshUnknown c) (contextRow bound)) c.output = inst θ c.output ∧
      Function.update θ (freshUnknown c) (contextRow bound) (freshUnknown c) = contextRow bound ∧
      ∀ (derived : ℕ → Expr → Expr → Prop), ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language) derived θ g →
        goalHolds (premiseRelations relEnv language) derived
          (Function.update θ (freshUnknown c) (contextRow bound)) g := by
  have away : ∀ x, x ≠ freshUnknown c → Function.update θ (freshUnknown c) (contextRow bound) x = θ x :=
    fun x other => Function.update_of_ne other _ _
  have inputSame : inst (Function.update θ (freshUnknown c) (contextRow bound)) c.input = inst θ c.input :=
    DemandTransformation.inst_agree _ fun x inside => away x fun same => freshUnknown_not_mem.1 (same ▸ inside)
  refine ⟨?_, inputSame, DemandTransformation.inst_agree _ fun x inside =>
      away x fun same => freshUnknown_not_mem.2.1 (same ▸ inside), Function.update_self _ _ _,
    fun derived g member holds => DemandTransformation.goalHolds_congr g (fun x inside =>
      (away x fun same => freshUnknown_not_mem.2.2 g member (same ▸ inside)).symm) holds⟩
  simp [atSort, placeRow, inputSame, input, TypingClauses.typeRow]

/-! ## The moves of a run -/

/-- **A move of a run is a step or an equation step at the place**, and it stays at the place. -/
theorem derives_move_iff (equations : EquationClauses language program) {bound : List TypeExpr} {type : TypeExpr}
    {s : Pattern} {w : Expr} :
    Derives (premiseRelations relEnv language) program moveRelation (placeRow bound type s) w ↔
      ∃ x, w = .app (contextRow bound) (.app (typeRow type) x) ∧
        (Derives (premiseRelations relEnv language) program stepRelation (encode s) x ∨
          Derives (premiseRelations relEnv language) program equationRelation (placeRow bound type s) x) := by
  constructor
  · rintro ⟨depth, derived⟩
    cases depth with
    | zero => exact derived.elim
    | succ depth =>
        obtain ⟨c, member, isMove, θ, input, output, goals⟩ := derived
        have moving := equations.onlyMoves c member isMove
        simp only [moveClauses, List.mem_cons, List.not_mem_nil, or_false] at moving
        rcases moving with rfl | rfl
        · have asked := goals _ List.mem_cons_self
          simp only [stepMoveClause, placeRow, inst_placeTerm, DemandTransformation.inst_unknown, Expr.app.injEq,
            goalHolds] at input output asked
          obtain ⟨contextIs, typeIs, termIs⟩ := input
          rw [termIs] at asked
          exact ⟨θ 3, by rw [← output, contextIs, typeIs], .inl ⟨depth, asked⟩⟩
        · have asked := goals _ List.mem_cons_self
          simp only [equationMoveClause, placeRow, inst_placeTerm, DemandTransformation.inst_unknown, Expr.app.injEq,
            goalHolds] at input output asked
          obtain ⟨contextIs, typeIs, termIs⟩ := input
          rw [contextIs, typeIs, termIs] at asked
          exact ⟨θ 3, by rw [← output, contextIs, typeIs], .inr ⟨depth, by simpa [placeRow] using asked⟩⟩
  · rintro ⟨x, rfl, stepped | equated⟩
    · have clause := derives_of_clause (equations.moves stepMoveClause (by simp [moveClauses]))
        (pick [contextRow bound, typeRow type, encode s, x]) (fun g inside => by
          simp only [stepMoveClause, List.mem_singleton] at inside
          subst inside
          simpa [goalHolds, pick] using stepped)
      simpa [stepMoveClause, pick, placeRow] using clause
    · have clause := derives_of_clause (equations.moves equationMoveClause (by simp [moveClauses]))
        (pick [contextRow bound, typeRow type, encode s, x]) (fun g inside => by
          simp only [equationMoveClause, List.mem_singleton] at inside
          subst inside
          simpa [goalHolds, pick, placeRow] using equated)
      simpa [equationMoveClause, pick, placeRow] using clause

/-- **An instance of a law at a type is one equation step at a place of the type.** -/
theorem lawStep_complete (equations : EquationClauses language program) (notFree : language.isEquationFree = false)
    {bound : List TypeExpr} {type : TypeExpr} {s t : Pattern}
    (derived : Derives (premiseRelations relEnv language) program lawRelation (.app (typeRow type) (encode s))
      (encode t)) :
    Derives (premiseRelations relEnv language) program equationRelation (placeRow bound type s) (encode t) := by
  have clause := derives_of_clause (equations.lawStep notFree)
    (pick [contextRow bound, typeRow type, encode s, encode t]) (fun g inside => by
      simp only [lawStepClause, List.mem_singleton] at inside
      subst inside
      simpa [goalHolds, pick] using derived)
  simpa [lawStepClause, pick, placeRow] using clause

end Steps

theorem fill_data_inner : ∀ (context : OneHoleContext) {p : Pattern}, isData (context.fill p) = true → isData p = true
  | .hole, _, data => data
  | .apply _ before inner _, _, data => by
      simp only [OneHoleContext.fill, isData, isDataList_iff, List.mem_append, List.mem_cons] at data
      exact fill_data_inner inner (data _ (.inr (.inl rfl)))
  | .lambda _ inner, _, data => by
      simp only [OneHoleContext.fill, isData, Bool.and_eq_true] at data
      exact fill_data_inner inner data.2
  | .multiLambda _ _ inner, _, data => by
      simp only [OneHoleContext.fill, isData, Bool.and_eq_true] at data
      exact fill_data_inner inner data.2
  | .substBody inner _, _, data => by
      simp only [OneHoleContext.fill, isData, Bool.and_eq_true] at data
      exact fill_data_inner inner data.1
  | .substReplacement _ inner, _, data => by
      simp only [OneHoleContext.fill, isData, Bool.and_eq_true] at data
      exact fill_data_inner inner data.2
  | .collection _ before inner _ _, _, data => by
      simp only [OneHoleContext.fill, isData, Bool.and_eq_true, isDataList_iff, List.mem_append,
        List.mem_cons] at data
      exact fill_data_inner inner (data.2 _ (.inr (.inl rfl)))

theorem moveRelation_mem_moves : moveRelation ∈ moves := List.mem_singleton_self _

/-! ## Open rows of queries -/

section OpenRows

variable {relEnv : RelationEnv} {language : LanguageDef.Source}

variable (relEnv language) in
/-- **The rows a language's queries that leave a bag or a set open can match are data** (`StepPremises.OpenRows`):
for each rule, read from the names of its left side, and for each equation in both orientations. -/
structure LanguageOpenRows : Prop where
  rules : ∀ rule ∈ language.rewrites, OpenRows relEnv language (names rule.left) rule.premises
  forward : ∀ e ∈ language.equations, OpenRows relEnv language (names e.left) e.premises
  reverse : ∀ e ∈ language.equations, OpenRows relEnv language (names e.right) e.premises

/-- **A language that leaves no bag or set of a query open asks nothing of its relations.** -/
theorem LanguageOpenRows.of_closed
    (rules : ∀ rule ∈ language.rewrites, openQueries (names rule.left) rule.premises = [])
    (forward : ∀ e ∈ language.equations, openQueries (names e.left) e.premises = [])
    (reverse : ∀ e ∈ language.equations, openQueries (names e.right) e.premises = []) :
    LanguageOpenRows relEnv language :=
  ⟨fun rule member => StepPremises.openRows_of_closed (rules rule member),
    fun e member => StepPremises.openRows_of_closed (forward e member),
    fun e member => StepPremises.openRows_of_closed (reverse e member)⟩

end OpenRows

/-! ## Controls -/

namespace Controls

/-- Without relations of its own, an environment answers data with data. -/
theorem empty_dataRows (language : LanguageDef.Source) : DataRows RelationEnv.empty language := by
  intro relation asked row offered askedData
  simp only [QueryPremises.queryRows, RelationEnv.empty, List.append_nil, builtinRelationTuples] at offered
  split at offered
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at offered
    simp only [isDataList, Bool.and_eq_true] at askedData
    rcases offered with rfl | rfl <;> simp [isDataList, askedData]
  · simp at offered

/-- The refusal of a compilation, if any. -/
def refusalOf {α : Type} : Except Refusal α → Option Refusal
  | .error reason => some reason
  | .ok _ => none

theorem eq_error_of_refusalOf {α : Type} {result : Except Refusal α} {reason : Refusal}
    (refused : refusalOf result = some reason) : result = .error reason := by
  cases result with
  | error other => simp only [refusalOf, Option.some.injEq] at refused; rw [refused]
  | ok _ => simp [refusalOf] at refused

/-- Two components may be exchanged. -/
def swap : Equation where
  name := "swap"
  typeContext := []
  premises := []
  left := .apply "pair" [.fvar "x", .fvar "y"]
  right := .apply "pair" [.fvar "y", .fvar "x"]

/-- A pair whose first component is zero gives its second. -/
def pickZero : RewriteRule where
  name := "pickZero"
  typeContext := []
  premises := []
  left := .apply "pick" [.apply "pair" [.apply "zero" [], .fvar "y"]]
  right := .fvar "y"

/-- Pairs modulo exchange, without a grammar. -/
def swapping : LanguageDef.Source := { LanguageDef.Source.empty "swapping" with rewrites := [pickZero], equations := [swap] }

/-- **Negative**: an equation of a presentation without a grammar is typed at no sort. -/
theorem swapping_unsorted : EquationSorts.equationSorts swapping swap = some [] := by decide

/-- **Negative: an equation typed at no sort is refused**, by its name, rather than compiled to no generator. -/
theorem swapping_refused : clausesOf swapping [] = .error (.equationUntyped "swap") :=
  eq_error_of_refusalOf (by decide)

/-- The sort of the grammars of the controls below. -/
def termSort : TypeExpr := .base "T"

/-- A constructor of the sort `T`, its parameters given. -/
def termRule (label : String) (params : List TermParam) : GrammarRule :=
  { label, category := "T", params, syntaxPattern := [] }

/-- A simple parameter of the sort `T`. -/
def termParam (name : String) : TermParam := .simple name termSort

/-- Pairs modulo exchange: pairs, a zero and a projection of the sort `T`. -/
def swappingTyped : LanguageDef.Source :=
  { LanguageDef.Source.empty "swappingTyped" with
    «types» := ["T"],
    «terms» := [termRule "pair" [termParam "x", termParam "y"], termRule "zero" [], termRule "pick" [termParam "p"]],
    rewrites := [pickZero], equations := [{ swap with typeContext := [("x", termSort), ("y", termSort)] }] }

/-- **Positive**: the orientations of an equation and their converses pass the compiler's checks, beside the rules,
and the equation is read at its sort `T`. -/
theorem swappingTyped_compiles : (clausesOf swappingTyped []).isOk = true := by decide

theorem swappingTyped_sorted :
    EquationSorts.equationSorts swappingTyped { swap with typeContext := [("x", termSort), ("y", termSort)] } =
      some [termSort] := by decide

/-- A term equals a constant, whatever its argument. -/
def collapse : Equation where
  name := "collapse"
  typeContext := []
  premises := []
  left := .apply "f" [.fvar "x"]
  right := .apply "c" []

def collapsing : LanguageDef.Source :=
  { LanguageDef.Source.empty "collapsing" with
    «types» := ["T"], «terms» := [termRule "f" [termParam "x"], termRule "c" []],
    equations := [{ collapse with typeContext := [("x", termSort)] }] }

/-- **Positive**: an equation with a name on one side only passes the compiler's checks. -/
theorem collapse_compiles : (clausesOf collapsing []).isOk = true := by decide

theorem collapse_free : freeNames collapse.left collapse.right = ["x"] := by decide

/-- Two terms are equal whatever their arguments: each side has a name the other lacks. -/
def detach : Equation where
  name := "detach"
  typeContext := [("x", termSort), ("y", termSort)]
  premises := []
  left := .apply "f" [.fvar "x"]
  right := .apply "g" [.fvar "y"]

def detaching : LanguageDef.Source :=
  { LanguageDef.Source.empty "detaching" with
    «types» := ["T"],
    «terms» := [termRule "f" [termParam "x"], termRule "g" [termParam "x"]],
    equations := [detach] }

/-- **Negative: an equation each orientation of which leaves a declared name unbound is refused.** Matching `f(x)`
leaves `y` unbound, and matching `g(y)` leaves `x`: no instance of either orientation puts an object term at every
declared name (`EquationSorts.bindsDeclared_of_sorted`), so the equation is refused rather than compiled to no
generator. -/
theorem detaching_refused : clausesOf detaching [] = .error (.equationUnbound "detach") :=
  eq_error_of_refusalOf (by decide)

/-- Chaos absorbs whatever runs beside it. -/
def chaos : Equation where
  name := "chaos"
  typeContext := []
  premises := []
  left := .apply "PPar" [.collection .hashBag [.apply "PChaos" [], .fvar "P"] none]
  right := .apply "PChaos" []

/-- Chaos at a sort: `PChaos` and a wrapped bag of processes. -/
def chaotic : LanguageDef.Source :=
  { LanguageDef.Source.empty "chaotic" with
    «types» := ["Proc"],
    «terms» := [{ label := "PChaos", category := "Proc", params := [], syntaxPattern := [] },
      { label := "PPar", category := "Proc", params := [.simple "ps" (.collection .hashBag (.base "Proc"))],
        syntaxPattern := [], collectionRepresentation := .wrapped }],
    equations := [{ chaos with typeContext := [("P", .base "Proc")] }] }

/-- **Positive**: an equation whose name lies in a bag on one side only passes the compiler's checks. -/
theorem chaos_compiles : (clausesOf chaotic []).isOk = true := by decide

/-- Two terms are equal when one steps to the other's argument. -/
def stepped : Equation where
  name := "stepped"
  typeContext := []
  premises := [.congruence (.fvar "z") (.fvar "y")]
  left := .apply "g" [.fvar "x"]
  right := .apply "h" [.fvar "x"]

def stepping : LanguageDef.Source :=
  { LanguageDef.Source.empty "stepping" with
    «types» := ["T"],
    «terms» := [termRule "g" [termParam "x"], termRule "h" [termParam "x"]],
    equations := [{ stepped with typeContext := [("x", termSort)] }] }

/-- **Positive**: an equation whose premise asks the step of a name that no side binds passes the compiler's checks:
the step's source is the name itself, as in the source. -/
theorem stepped_compiles : (clausesOf stepping []).isOk = true := by decide

/-- Every term finishes. -/
def finish : RewriteRule where
  name := "finish"
  typeContext := []
  premises := []
  left := .fvar "m"
  right := .apply "done" []

def steppingOn : LanguageDef.Source := { LanguageDef.Source.empty "steppingOn" with rewrites := [finish], equations := [stepped] }

/-- A rule whose premise steps a name no side binds. -/
def literalStep : RewriteRule where
  name := "literalStep"
  typeContext := []
  premises := [.congruence (.fvar "z") (.fvar "y")]
  left := .apply "g" [.fvar "x"]
  right := .apply "h" [.fvar "x"]

def literalStepping : LanguageDef.Source := { LanguageDef.Source.empty "literalStepping" with rewrites := [literalStep] }

/-- **Negative**: where nothing steps the name `z` itself, the rule does not fire: `g(a)` does not step. -/
theorem literalStep_needs_the_name {program : List Clause} (computed : clausesOf literalStepping [] = .ok program)
    (w : Expr) : ¬ Derives (premiseRelations RelationEnv.empty literalStepping) program stepRelation
      (encode (.apply "g" [.apply "a" []])) w := by
  intro derived
  obtain ⟨t, -, step⟩ := (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mp derived
  have stuck : ∀ t, ¬ Step RelationEnv.empty literalStepping (.fvar "z") t := by
    intro t stepped
    obtain ⟨rule, member, initial, -, -, matched, -, -⟩ := (StepPremises.step_iff (by decide)).mp stepped
    simp only [literalStepping, List.mem_singleton] at member
    subst member
    have unmatched : matchPattern literalStep.left (.fvar "z") = [] := by decide +kernel
    exact absurd (matchPattern_iff_matchRel.mpr matched) (by rw [unmatched]; exact List.not_mem_nil)
  obtain ⟨rule, member, initial, final, witnesses, matched, passed, -⟩ := (StepPremises.step_iff (by decide)).mp step
  simp only [literalStepping, List.mem_singleton] at member
  subst member
  have found := matchPattern_iff_matchRel.mpr matched
  have matches_ : matchPattern literalStep.left (.apply "g" [.apply "a" []]) = [[("x", .apply "a" [])]] := by
    decide +kernel
  rw [matches_, List.mem_singleton] at found
  subst found
  cases passed with
  | cons here _ =>
    obtain ⟨stepWitness, candidate, -, instantiated, -, moved, stepped, -, -⟩ :=
      StepPremises.premiseValid_step rfl here
    have sourceIs : applyBindingsMoved? (captureSitesOf literalStep.left literalStep.premises) [("x", .apply "a" [])]
        (stepDepth (captureSitesOf literalStep.left literalStep.premises) (.congruence (.fvar "z") (.fvar "y")))
        (.fvar "z") = some (.fvar "z") := by decide +kernel
    rw [sourceIs, Option.some.injEq] at moved
    subst moved
    exact stuck candidate ⟨stepWitness, stepped⟩

/-- A restriction drops its name when the name does not occur in the body. -/
def dropUnused : RewriteRule where
  name := "dropUnused"
  typeContext := []
  premises := [.freshness { varName := "x", term := .fvar "p" }]
  left := .apply "new" [.fvar "x", .fvar "p"]
  right := .fvar "p"

def restricting : LanguageDef.Source := { LanguageDef.Source.empty "restricting" with rewrites := [dropUnused] }

/-- **Positive**: a rule with a freshness condition compiles; the condition is the source's own freshness check. -/
theorem restricting_compiles : (clausesOf restricting []).isOk = true := by decide

/-- A freshness condition on a name nothing binds. -/
def dropUnbound : RewriteRule where
  name := "dropUnbound"
  typeContext := []
  premises := [.freshness { varName := "y", term := .fvar "p" }]
  left := .apply "new" [.fvar "x", .fvar "p"]
  right := .fvar "p"

def unboundFresh : LanguageDef.Source := { LanguageDef.Source.empty "unboundFresh" with rewrites := [dropUnbound] }

/-- **Positive**: a freshness condition on a name the rule does not bind compiles: the name is read as itself. -/
theorem unboundFresh_compiles : (clausesOf unboundFresh []).isOk = true := by decide

/-- **Positive**: the compiled program drops a restriction whose body does not mention the name `y` itself. -/
theorem unboundFresh_steps : ∃ program, clausesOf unboundFresh [] = .ok program ∧
    Derives (premiseRelations RelationEnv.empty unboundFresh) program stepRelation
      (encode (.apply "new" [.apply "a" [], .fvar "q"])) (encode (.fvar "q")) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf unboundFresh [] = .ok program := ⟨_, rfl⟩
  refine ⟨program, computed, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, .rule 0 [("p", .fvar "q"), ("x", .apply "a" [])]
      [.base [("p", .fvar "q"), ("x", .apply "a" [])]], ?_⟩⟩
  exact (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff RelationEnv.empty unboundFresh _).mp
    (by decide +kernel)

/-- **Negative**: it does not drop a restriction whose body mentions the name `y` itself. -/
theorem unboundFresh_reads_the_name {program : List Clause} (computed : clausesOf unboundFresh [] = .ok program)
    (w : Expr) : ¬ Derives (premiseRelations RelationEnv.empty unboundFresh) program stepRelation
      (encode (.apply "new" [.apply "a" [], .fvar "y"])) w := by
  intro derived
  obtain ⟨t, -, step⟩ := (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mp derived
  obtain ⟨rule, member, initial, final, witnesses, matched, passed, -⟩ := (StepPremises.step_iff (by decide)).mp step
  simp only [unboundFresh, List.mem_singleton] at member
  subst member
  have found := matchPattern_iff_matchRel.mpr matched
  have matches_ : matchPattern dropUnbound.left (.apply "new" [.apply "a" [], .fvar "y"]) =
      [[("p", .fvar "y"), ("x", .apply "a" [])]] := by decide +kernel
  rw [matches_, List.mem_singleton] at found
  subst found
  cases passed with
  | cons here _ =>
    obtain ⟨-, offered⟩ := StepPremises.premiseValid_base rfl here
    have none_ : premiseStepWithEnv RelationEnv.empty unboundFresh [("p", .fvar "y"), ("x", .apply "a" [])]
        (.freshness { varName := "y", term := .fvar "p" }) = [] := by decide +kernel
    rw [none_] at offered
    exact absurd offered List.not_mem_nil

/-- Two reagents react to a product, beside whatever else is present. -/
def react : RewriteRule where
  name := "react"
  typeContext := []
  premises := []
  left := .collection .hashBag [.apply "a" [], .apply "b" []] (some "rest")
  right := .collection .hashBag [.apply "c" []] (some "rest")

def reacting : LanguageDef.Source := { LanguageDef.Source.empty "reacting" with rewrites := [react] }

/-- **Positive**: a rule that picks elements of a bag and keeps its rest compiles. -/
theorem reacting_compiles : (clausesOf reacting []).isOk = true := by decide

/-- A set with an element equals the element beside the set without it. -/
def unfoldSet : Equation where
  name := "unfoldSet"
  typeContext := []
  premises := []
  left := .apply "set" [.collection .hashSet [.fvar "x"] (some "r")]
  right := .apply "cons" [.fvar "x", .apply "set" [.collection .hashSet [] (some "r")]]

/-- Sets of elements of the sort `E`, as terms of the sort `T`. -/
def unfolding : LanguageDef.Source :=
  { LanguageDef.Source.empty "unfolding" with
    «types» := ["E", "T"],
    «terms» := [{ termRule "set" [.simple "xs" (.collection .hashSet (.base "E"))] with
        collectionRepresentation := .wrapped },
      termRule "cons" [.simple "x" (.base "E"), termParam "s"]],
    equations := [{ unfoldSet with typeContext := [("x", .base "E"), ("r", .collection .hashSet (.base "E"))] }] }

/-- **Positive**: an equation that matches a set on one side and a smaller set on the other passes the compiler's
checks. -/
theorem unfolding_compiles : (clausesOf unfolding []).isOk = true := by decide

/-- A bag's rest given back as a set. -/
def rekind : RewriteRule where
  name := "rekind"
  typeContext := []
  premises := []
  left := .apply "f" [.collection .hashBag [] (some "r")]
  right := .apply "g" [.collection .hashSet [] (some "r")]

def rekinding : LanguageDef.Source := { LanguageDef.Source.empty "rekinding" with rewrites := [rekind] }

/-- **Negative**: a rest given back in a collection of another kind is refused by the rule's name. -/
theorem rekinding_refused : clausesOf rekinding [] = .error (.restOfResult "rekind") :=
  eq_error_of_refusalOf (by decide)

/-- A rule under a binder. -/
def underBinder : RewriteRule where
  name := "underBinder"
  typeContext := []
  premises := []
  left := .lambda none (.apply "a" [])
  right := .apply "b" []

def binding : LanguageDef.Source := { LanguageDef.Source.empty "binding" with rewrites := [underBinder] }

/-- **Positive**: a rule whose left side holds a binder compiles. -/
theorem binding_compiles : (clausesOf binding []).isOk = true := by decide

/-- β: an application of an abstraction is its body with the argument for its bound index. -/
def beta : RewriteRule where
  name := "beta"
  typeContext := []
  premises := []
  left := .apply "app" [.lambda none (.fvar "B"), .fvar "A"]
  right := .subst (.fvar "B") (.fvar "A")

def lambdaCalculus : LanguageDef.Source := { LanguageDef.Source.empty "lambda" with rewrites := [beta] }

/-- **Positive**: β compiles; its right side instantiates the bound index of the body with the argument. -/
theorem beta_compiles : (clausesOf lambdaCalculus []).isOk = true := by decide

/-- **Positive**: the compiled program steps `(λ. f 0) c` to `f c`. -/
theorem beta_steps : ∃ program, clausesOf lambdaCalculus [] = .ok program ∧
    Derives (premiseRelations RelationEnv.empty lambdaCalculus) program stepRelation
      (encode (.apply "app" [.lambda none (.apply "f" [.bvar 0]), .apply "c" []]))
      (encode (.apply "f" [.apply "c" []])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf lambdaCalculus [] = .ok program := ⟨_, rfl⟩
  refine ⟨program, computed, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, .rule 0 [("A", .apply "c" []), ("B", .apply "f" [.bvar 0])] [], ?_⟩⟩
  exact (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff RelationEnv.empty lambdaCalculus _).mp
    (by decide +kernel)

/-- **Negative**: the compiled program does not step an application whose function is not an abstraction. -/
theorem beta_needs_abstraction {program : List Clause} (computed : clausesOf lambdaCalculus [] = .ok program)
    (w : Expr) : ¬ Derives (premiseRelations RelationEnv.empty lambdaCalculus) program stepRelation
      (encode (.apply "app" [.apply "c" [], .apply "c" []])) w := by
  intro derived
  obtain ⟨t, -, step⟩ := (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mp derived
  obtain ⟨rule, member, initial, final, witnesses, matched, -, -⟩ := (StepPremises.step_iff (by decide)).mp step
  have isBeta : rule = beta := by simpa [lambdaCalculus] using member
  subst isBeta
  have unmatched : matchPattern beta.left (.apply "app" [.apply "c" [], .apply "c" []]) = [] := by decide +kernel
  exact absurd (matchPattern_iff_matchRel.mpr matched) (by rw [unmatched]; exact List.not_mem_nil)

/-- Weakening: a term under a new binder it does not use, the binder named. -/
def weaken : RewriteRule where
  name := "weaken"
  typeContext := []
  premises := []
  left := .apply "w" [.fvar "X"]
  right := .lambda (some "x") (.fvar "X")

def weakening : LanguageDef.Source := { LanguageDef.Source.empty "weakening" with rewrites := [weaken] }

/-- **Negative**: the clauses of a rule whose right side names its binder are refused by the rule's name: the name
is display metadata, which the canonical carrier does not hold. -/
theorem weakening_named_refused : clausesOf weakening [] = .error (.binderNames "weaken") :=
  eq_error_of_refusalOf (by decide)

/-- The canonical presentation of weakening: its binder carries no name. -/
theorem weakening_canonical : weakening.eraseBinderMetadata =
    { LanguageDef.Source.empty "weakening" with rewrites := [{ weaken with right := .lambda none (.fvar "X") }] } := by
  simp [weakening, weaken, LanguageDef.Source.eraseBinderMetadata, RewriteRule.eraseBinderMetadata,
    Pattern.eraseBinderMetadata, LanguageDef.Source.empty]

/-- **Positive**: the compiler compiles the canonical presentation, where the binder carries no name. -/
theorem weakening_compiles : (compile weakening []).isOk = true := by
  rw [compile_eq, weakening_canonical]
  decide

/-- η: an abstraction applying a term to its bound index is the term. -/
def eta : Equation where
  name := "eta"
  typeContext := []
  premises := []
  left := .lambda none (.apply "app" [.fvar "f", .bvar 0])
  right := .fvar "f"

/-- η over an application of the sort `T` to a function of the sort `T → T`. -/
def etaLanguage : LanguageDef.Source :=
  { LanguageDef.Source.empty "eta" with
    «types» := ["T"],
    «terms» := [termRule "app" [.simple "f" (.arrow termSort termSort), termParam "a"]],
    equations := [{ eta with typeContext := [("f", .arrow termSort termSort)] }] }

/-- **η is typed by its expansion, and only by it.** Its candidate is the function sort `T → T`, which `f` declares.
Matching `f` outside every binder and producing `λ. app(f, #0)` lifts `f` under the binder, so the expansion is typed
there; the contraction would move `f` out from under the binder, which the applier does not do, and has no typing. -/
theorem eta_sorts :
    EquationSorts.orientationSorts etaLanguage { eta with typeContext := [("f", .arrow termSort termSort)] }
        .forward = [] ∧
      EquationSorts.orientationSorts etaLanguage { eta with typeContext := [("f", .arrow termSort termSort)] }
        .reverse = [.arrow termSort termSort] := by decide

/-- **Positive: η compiles.** The expansion is a triple that lifts `f`; the contraction is its converse, which reads
`f` back through the lowering, and so holds only of an `f` that does not use the bound index. -/
theorem eta_compiles : (clausesOf etaLanguage []).isOk = true := by decide

/-- Wrapping a term under a binder it does not use. -/
def wrapUnder : Equation where
  name := "wrapUnder"
  typeContext := []
  premises := []
  left := .apply "wrap" [.fvar "X"]
  right := .lambda none (.apply "pair" [.fvar "X", .bvar 0])

/-- Wrapping in a constructor of the sort `T`, and abstractions of pairs at the sort `T → T`. -/
def wrapping : LanguageDef.Source :=
  { LanguageDef.Source.empty "wrapping" with
    «types» := ["T"],
    «terms» := [termRule "wrap" [termParam "x"], termRule "pair" [termParam "x", termParam "y"]],
    equations := [{ wrapUnder with typeContext := [("X", termSort)] }] }

/-- **Negative: an equation whose other side puts a variable under a binder is typed at no sort, and refused.** `X`
stands outside every binder on the left side and under the binder on the right, and the sorts differ too: the left
side is of the sort `T`, the right of `T → T`. -/
theorem wrapping_refused : clausesOf wrapping [] = .error (.equationUntyped "wrapUnder") :=
  eq_error_of_refusalOf (by decide)

/-- β as an equation: an application of an abstraction is its body with the argument for its bound index. -/
def betaEquation : Equation where
  name := "betaEquation"
  typeContext := []
  premises := []
  left := .apply "app" [.lambda none (.fvar "B"), .fvar "A"]
  right := .subst (.fvar "B") (.fvar "A")

/-- β over an application of the sort `T` to an abstraction of the sort `T → T`. -/
def betaEquational : LanguageDef.Source :=
  { LanguageDef.Source.empty "betaEquational" with
    «types» := ["T"],
    «terms» := [termRule "app" [.abstraction "b" (.arrow termSort termSort), termParam "a"]],
    equations := [{ betaEquation with typeContext := [("B", termSort), ("A", termSort)] }] }

/-- **Positive**: β as an equation, whose right side is an explicit substitution, passes the compiler's checks, and is
read at its sort `T`. -/
theorem betaEquation_compiles : (clausesOf betaEquational []).isOk = true := by decide

/-- A part `a` steps to `b`. -/
def partStep : RewriteRule where
  name := "part"
  typeContext := []
  premises := []
  left := .apply "a" []
  right := .apply "b" []

/-- A whole steps when every part of it steps. -/
def everyPart : RewriteRule where
  name := "every"
  typeContext := []
  premises := [.forAll "xs" "x" (.congruence (.fvar "x") (.fvar "y"))]
  left := .apply "all" [.fvar "xs"]
  right := .apply "done" []

/-- A grid steps when every cell of every row steps: one quantified premise inside another. -/
def everyCell : RewriteRule where
  name := "cells"
  typeContext := []
  premises := [.forAll "rows" "row" (.forAll "row" "x" (.congruence (.fvar "x") (.fvar "y")))]
  left := .apply "grid" [.fvar "rows"]
  right := .apply "done" []

/-- A spread steps when every element after its head steps: a quantified premise over a rest. -/
def everyRest : RewriteRule where
  name := "rest"
  typeContext := []
  premises := [.forAll "t" "x" (.congruence (.fvar "x") (.fvar "y"))]
  left := .apply "spread" [.collection .vec [.fvar "h"] (some "t")]
  right := .apply "done" []

def quantifiers : LanguageDef.Source :=
  { LanguageDef.Source.empty "quantifiers" with rewrites := [partStep, everyPart, everyCell, everyRest] }

/-- **Positive**: rules with quantified premises compile: over a bound collection, nested, and over a rest. -/
theorem quantifiers_compile : (clausesOf quantifiers []).isOk = true := by decide

/-- The evidence that the part `a` steps to `b`, at bindings where the parameter `x` is bound to it. -/
def partWitness (bindings : Bindings) : Witness :=
  .premiseStep (.rule 0 [] []) (.apply "b" []) [("y", .apply "b" [])]
    ((mergeBindings (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bindParameter bindings "x" (.apply "a" []))
      [("y", .apply "b" [])]).getD [])

/-- A collection of parts `a`. -/
def partsOf (count : ℕ) : Pattern := .collection .vec (List.replicate count (.apply "a" [])) none

/-- **Positive**: the compiled program steps a whole whose every part steps. -/
theorem everyPart_steps : ∃ program, clausesOf quantifiers [] = .ok program ∧
    Derives (premiseRelations RelationEnv.empty quantifiers) program stepRelation
      (encode (.apply "all" [partsOf 2])) (encode (.apply "done" [])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf quantifiers [] = .ok program := ⟨_, rfl⟩
  refine ⟨program, computed, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, .rule 1 [("xs", partsOf 2)]
      [.forAll [partWitness [("xs", partsOf 2)], partWitness [("xs", partsOf 2)]]], ?_⟩⟩
  exact (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff RelationEnv.empty quantifiers _).mp
    (by decide +kernel)

/-- The bindings of a grid's rows. -/
def gridBindings : Bindings := [("rows", .collection .vec [partsOf 1, partsOf 2] none)]

/-- **Positive**: the compiled program steps a grid whose every cell steps. -/
theorem everyCell_steps : ∃ program, clausesOf quantifiers [] = .ok program ∧
    Derives (premiseRelations RelationEnv.empty quantifiers) program stepRelation
      (encode (.apply "grid" [.collection .vec [partsOf 1, partsOf 2] none])) (encode (.apply "done" [])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf quantifiers [] = .ok program := ⟨_, rfl⟩
  refine ⟨program, computed, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, .rule 2 gridBindings
      [.forAll [.forAll [partWitness (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bindParameter gridBindings "row"
          (partsOf 1))],
        .forAll [partWitness (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bindParameter gridBindings "row" (partsOf 2)),
          partWitness (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bindParameter gridBindings "row" (partsOf 2))]]], ?_⟩⟩
  exact (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff RelationEnv.empty quantifiers _).mp
    (by decide +kernel)

/-- **Positive**: the compiled program steps a spread whose elements after its head step; its head need not. -/
theorem everyRest_steps : ∃ program, clausesOf quantifiers [] = .ok program ∧
    Derives (premiseRelations RelationEnv.empty quantifiers) program stepRelation
      (encode (.apply "spread" [.collection .vec [.apply "c" [], .apply "a" [], .apply "a" []] none]))
      (encode (.apply "done" [])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf quantifiers [] = .ok program := ⟨_, rfl⟩
  refine ⟨program, computed, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, .rule 3 [("t", partsOf 2), ("h", .apply "c" [])]
      [.forAll [partWitness [("t", partsOf 2), ("h", .apply "c" [])],
        partWitness [("t", partsOf 2), ("h", .apply "c" [])]]], ?_⟩⟩
  exact (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff RelationEnv.empty quantifiers _).mp
    (by decide +kernel)

/-- **Negative**: the compiled program does not step a whole with a part that does not step. -/
theorem everyPart_needs_every {program : List Clause} (computed : clausesOf quantifiers [] = .ok program)
    (w : Expr) : ¬ Derives (premiseRelations RelationEnv.empty quantifiers) program stepRelation
      (encode (.apply "all" [.collection .vec [.apply "a" [], .apply "c" []] none])) w := by
  intro derived
  obtain ⟨t, -, step⟩ := (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mp derived
  have stuck : ∀ t, ¬ Step RelationEnv.empty quantifiers (.apply "c" []) t := by
    intro t stepped
    obtain ⟨rule, member, initial, final, witnesses, matched, -, -⟩ := (StepPremises.step_iff (by decide)).mp stepped
    have unmatched : ∀ rule ∈ quantifiers.rewrites, matchPattern rule.left (.apply "c" []) = [] := by
      decide +kernel
    exact absurd (matchPattern_iff_matchRel.mpr matched) (by rw [unmatched rule member]; exact List.not_mem_nil)
  obtain ⟨rule, member, initial, final, witnesses, matched, passed, -⟩ := (StepPremises.step_iff (by decide)).mp step
  have found := matchPattern_iff_matchRel.mpr matched
  simp only [quantifiers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · have unmatched : matchPattern partStep.left
        (.apply "all" [.collection .vec [.apply "a" [], .apply "c" []] none]) = [] := by decide +kernel
    rw [unmatched] at found
    exact absurd found List.not_mem_nil
  · have matches_ : matchPattern everyPart.left (.apply "all" [.collection .vec [.apply "a" [], .apply "c" []] none]) =
        [[("xs", .collection .vec [.apply "a" [], .apply "c" []] none)]] := by decide +kernel
    rw [matches_, List.mem_singleton] at found
    subst found
    cases passed with
    | cons here _ =>
      obtain ⟨-, bodies, kind, elements, -, looked, forAllValid⟩ := StepPremises.premiseValid_forAll here
      simp [Bindings.lookup] at looked
      obtain ⟨-, elementsIs⟩ := looked
      obtain ⟨bodyWitness, -, result, bodyValid⟩ :=
        StepPremises.forAllValid_mem forAllValid (.apply "c" []) (by rw [← elementsIs]; simp)
      obtain ⟨stepWitness, candidate, -, instantiated, -, moved, stepped, -, -⟩ :=
        StepPremises.premiseValid_step rfl bodyValid
      have sourceIs : applyBindingsMoved? (bodySites (captureSitesOf everyPart.left everyPart.premises) "xs" "x")
          (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bindParameter
            [("xs", .collection .vec [.apply "a" [], .apply "c" []] none)] "x" (.apply "c" []))
          (stepDepth (bodySites (captureSitesOf everyPart.left everyPart.premises) "xs" "x")
            (.congruence (.fvar "x") (.fvar "y"))) (.fvar "x") = some (.apply "c" []) := by decide +kernel
      rw [sourceIs, Option.some.injEq] at moved
      subst moved
      exact stuck candidate ⟨stepWitness, stepped⟩
  · have unmatched : matchPattern everyCell.left
        (.apply "all" [.collection .vec [.apply "a" [], .apply "c" []] none]) = [] := by decide +kernel
    rw [unmatched] at found
    exact absurd found List.not_mem_nil
  · have unmatched : matchPattern everyRest.left
        (.apply "all" [.collection .vec [.apply "a" [], .apply "c" []] none]) = [] := by decide +kernel
    rw [unmatched] at found
    exact absurd found List.not_mem_nil

/-- A spread steps when every element after its head steps; the parameter has the name of the rest it ranges over and
shadows it in the body, as the source binds a parameter. -/
def shadowRest : RewriteRule where
  name := "shadow"
  typeContext := []
  premises := [.forAll "t" "t" (.congruence (.fvar "t") (.fvar "y"))]
  left := .apply "spread" [.collection .vec [.fvar "h"] (some "t")]
  right := .apply "done" []

def shadowing : LanguageDef.Source := { LanguageDef.Source.empty "shadowing" with rewrites := [partStep, shadowRest] }

/-- **Positive**: a quantified premise whose parameter has the name of a rest of the left side compiles. -/
theorem shadowing_compiles : (clausesOf shadowing []).isOk = true := by decide

/-- The witness that an element `a`, bound to the parameter `t`, steps to `b`. -/
def shadowWitness (bindings : Bindings) : Witness :=
  .premiseStep (.rule 0 [] []) (.apply "b" []) [("y", .apply "b" [])]
    ((mergeBindings (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bindParameter bindings "t" (.apply "a" []))
      [("y", .apply "b" [])]).getD [])

/-- **Positive**: the compiled program steps `spread([c, a, a])` to `done`: in the body, `t` is each element, not the
rest, whose list would not step. -/
theorem shadowRest_steps : ∃ program, clausesOf shadowing [] = .ok program ∧
    Derives (premiseRelations RelationEnv.empty shadowing) program stepRelation
      (encode (.apply "spread" [.collection .vec [.apply "c" [], .apply "a" [], .apply "a" []] none]))
      (encode (.apply "done" [])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf shadowing [] = .ok program := ⟨_, rfl⟩
  refine ⟨program, computed, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, .rule 1 [("t", partsOf 2), ("h", .apply "c" [])]
      [.forAll [shadowWitness [("t", partsOf 2), ("h", .apply "c" [])],
        shadowWitness [("t", partsOf 2), ("h", .apply "c" [])]]], ?_⟩⟩
  exact (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff RelationEnv.empty shadowing _).mp
    (by decide +kernel)

/-- **Negative**: the compiled program does not step `spread([c, a, c])`: the element `c` does not step. -/
theorem shadowRest_needs_every {program : List Clause} (computed : clausesOf shadowing [] = .ok program)
    (w : Expr) : ¬ Derives (premiseRelations RelationEnv.empty shadowing) program stepRelation
      (encode (.apply "spread" [.collection .vec [.apply "c" [], .apply "a" [], .apply "c" []] none])) w := by
  intro derived
  obtain ⟨t, -, step⟩ := (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mp derived
  have stuck : ∀ t, ¬ Step RelationEnv.empty shadowing (.apply "c" []) t := by
    intro t stepped
    obtain ⟨rule, member, initial, final, witnesses, matched, -, -⟩ := (StepPremises.step_iff (by decide)).mp stepped
    have unmatched : ∀ rule ∈ shadowing.rewrites, matchPattern rule.left (.apply "c" []) = [] := by
      decide +kernel
    exact absurd (matchPattern_iff_matchRel.mpr matched) (by rw [unmatched rule member]; exact List.not_mem_nil)
  obtain ⟨rule, member, initial, final, witnesses, matched, passed, -⟩ := (StepPremises.step_iff (by decide)).mp step
  have found := matchPattern_iff_matchRel.mpr matched
  simp only [shadowing, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have unmatched : matchPattern partStep.left
        (.apply "spread" [.collection .vec [.apply "c" [], .apply "a" [], .apply "c" []] none]) = [] := by
      decide +kernel
    rw [unmatched] at found
    exact absurd found List.not_mem_nil
  · have matches_ : matchPattern shadowRest.left
        (.apply "spread" [.collection .vec [.apply "c" [], .apply "a" [], .apply "c" []] none]) =
        [[("t", .collection .vec [.apply "a" [], .apply "c" []] none), ("h", .apply "c" [])]] := by
      decide +kernel
    rw [matches_, List.mem_singleton] at found
    subst found
    cases passed with
    | cons here _ =>
      obtain ⟨-, bodies, kind, elements, -, looked, forAllValid⟩ := StepPremises.premiseValid_forAll here
      simp [Bindings.lookup] at looked
      obtain ⟨-, elementsIs⟩ := looked
      obtain ⟨bodyWitness, -, result, bodyValid⟩ :=
        StepPremises.forAllValid_mem forAllValid (.apply "c" []) (by rw [← elementsIs]; simp)
      obtain ⟨stepWitness, candidate, -, instantiated, -, moved, stepped, -, -⟩ :=
        StepPremises.premiseValid_step rfl bodyValid
      have sourceIs : applyBindingsMoved? (bodySites (captureSitesOf shadowRest.left shadowRest.premises) "t" "t")
          (Mettapedia.OSLF.MeTTaIL.ReferenceStep.bindParameter
            [("t", .collection .vec [.apply "a" [], .apply "c" []] none), ("h", .apply "c" [])] "t"
            (.apply "c" []))
          (stepDepth (bodySites (captureSitesOf shadowRest.left shadowRest.premises) "t" "t")
            (.congruence (.fvar "t") (.fvar "y"))) (.fvar "t") = some (.apply "c" []) := by decide +kernel
      rw [sourceIs, Option.some.injEq] at moved
      subst moved
      exact stuck candidate ⟨stepWitness, stepped⟩

/-- A quantified premise over a collection no name of the rule binds. -/
def everyUnbound : RewriteRule where
  name := "unboundAll"
  typeContext := []
  premises := [.forAll "ys" "x" (.congruence (.fvar "x") (.fvar "y"))]
  left := .apply "all" [.fvar "xs"]
  right := .apply "done" []

def unboundQuantifier : LanguageDef.Source := { LanguageDef.Source.empty "unbound" with rewrites := [everyUnbound] }

/-- **Positive**: a rule whose quantified premise ranges over a collection nothing binds compiles. -/
theorem unboundQuantifier_compiles : (clausesOf unboundQuantifier []).isOk = true := by decide

/-- **Negative**: the collection is the name itself, which is no collection, so the rule never fires. -/
theorem everyUnbound_never_fires {program : List Clause} (computed : clausesOf unboundQuantifier [] = .ok program)
    (items : List Pattern) (w : Expr) :
    ¬ Derives (premiseRelations RelationEnv.empty unboundQuantifier) program stepRelation
      (encode (.apply "all" [.collection .vec items none])) w := by
  intro derived
  obtain ⟨depth, derivedAt⟩ := derived
  obtain ⟨t, -, step⟩ := step_of_derivesAt (clausesOf_spec computed).1 depth derivedAt
  obtain ⟨rule, member, initial, final, witnesses, matched, passed, -⟩ := (StepPremises.step_iff (by decide)).mp step
  simp only [unboundQuantifier, List.mem_singleton] at member
  subst member
  have keys := (MatchesAndInstances.match_functional everyUnbound.left matched).2
  cases passed with
  | cons here _ =>
    obtain ⟨-, bodies, kind, elements, -, looked, -⟩ := StepPremises.premiseValid_forAll here
    obtain ⟨⟨key, value⟩, found, same⟩ := Option.map_eq_some_iff.mp looked
    have named : key = "ys" := by simpa using List.find?_some found
    subst named
    have inLeft := keys "ys" value (List.mem_of_find?_eq_some found)
    exact absurd inLeft (by decide)

open Mettapedia.GSLT.LanguageDef.WellSorted (HasType CollectionTypedAt FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (AlgebraRule)

/-- A constructor with no parameters. -/
def constant (label category : String) : GrammarRule := { label, category, params := [], syntaxPattern := [] }

theorem constant_typed {language : LanguageDef.Source} {label category : String}
    (member : constant label category ∈ language.terms) :
    HasType language FreeTypeContext.empty [] (.apply label []) (.base category) :=
  .constructor (rule := constant label category) member
    (by rintro ⟨_, _, _, shape⟩; simp [constant, GrammarRule.bareParams] at shape) .nil

/-- A soup: a bag of molecules. -/
def soupRule : GrammarRule :=
  { label := "soup", category := "Soup", params := [.simple "ms" (.collection .hashBag (.base "Mol"))],
    syntaxPattern := [] }

def souping : LanguageDef.Source :=
  { LanguageDef.Source.empty "souping" with terms := [constant "a" "Mol", constant "b" "Mol", soupRule] }

/-- **Positive**: a language with a bag carrier compiles. -/
theorem souping_compiles : (clausesOf souping []).isOk = true := by decide

/-- **Positive**: at a place of the soup's bag type, the compiled program relates a soup's bag to its reordering by
one equation step. -/
theorem souping_reorders (relEnv : RelationEnv) : ∃ program, clausesOf souping [] = .ok program ∧
    Derives (premiseRelations relEnv souping) program equationRelation
      (placeRow [] (.collection .hashBag (.base "Mol")) (.collection .hashBag [.apply "a" [], .apply "b" []] none))
      (encode (.collection .hashBag [.apply "b" [], .apply "a" []] none)) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf souping [] = .ok program := ⟨_, rfl⟩
  have equations := (clausesOf_spec computed).2.1
  have notFree : souping.isEquationFree = false := by decide
  have typed : CollectionTypedAt souping soupRule .hashBag [.apply "a" [], .apply "b" []] :=
    ⟨.simple "ms" (.collection .hashBag (.base "Mol")), by simp [soupRule], .base "Mol", .here,
      FreeTypeContext.empty, [], .collection (.cons (constant_typed (by simp [souping]))
        (.cons (constant_typed (by simp [souping])) (.nil _ _)))⟩
  exact ⟨program, computed, lawStep_complete equations notFree (CollectionLaws.law_complete (bound := [])
    (equations.laws notFree _ (premiseRelations_names relEnv souping)) (by decide)
    (.inl (.bagPerm (by simp [souping]) typed (.swap _ _ _))))⟩

/-- No rule of the soup declares an algebra. -/
theorem souping_no_algebra {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra} :
    ¬ AlgebraRule souping rule kind algebra := by
  rintro ⟨member, declared, -, -⟩
  simp only [souping, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> simp [constant, soupRule] at declared

/-- A bag holding a term the grammar does not declare has no collection type. -/
theorem stray_untyped {elements : List Pattern} (stray : .apply "z" [] ∈ elements) (rule : GrammarRule) :
    ¬ CollectionTypedAt souping rule .hashBag elements := by
  rintro ⟨parameter, -, element, -, free, bound, typed⟩
  cases typed with
  | collection elementsTyped =>
      have zTyped := CollectionLaws.elementsHaveType_iff.mp elementsTyped _ stray
      generalize zIs : Pattern.apply "z" [] = z at zTyped
      cases zTyped
      all_goals first
        | (simp at zIs; done)
        | (obtain ⟨labelIs, -⟩ := Pattern.apply.inj zIs
           have member := ‹_ ∈ souping.terms›
           simp only [souping, List.mem_cons, List.not_mem_nil, or_false] at member
           rcases member with rfl | rfl | rfl <;> simp [constant, soupRule] at labelIs)

theorem stray_no_law {elements : List Pattern} (stray : .apply "z" [] ∈ elements) (t : Pattern) :
    ¬ DerivedInstance souping (.collection .hashBag elements none) t := by
  intro derived
  generalize sourceIs : Pattern.collection .hashBag elements none = s at derived
  cases derived with
  | bagPerm _ typed _ =>
      simp only [Pattern.collection.injEq, true_and, and_true] at sourceIs
      subst sourceIs
      exact stray_untyped stray _ typed
  | setPerm => simp at sourceIs
  | setDedup => simp at sourceIs
  | flatten algebraRule => exact souping_no_algebra algebraRule
  | singleton algebraRule => exact souping_no_algebra algebraRule
  | unitElim algebraRule => exact souping_no_algebra algebraRule
  | emptyUnit algebraRule => exact souping_no_algebra algebraRule

/-- A parallel composition: a bag of processes, which flattens and absorbs its unit. -/
def parRule : GrammarRule :=
  { label := "par", category := "Proc", params := [.simple "ps" (.collection .hashBag (.base "Proc"))],
    syntaxPattern := [], algebra? := some { flatten := true, unit := some "zero" } }

def parallel : LanguageDef.Source :=
  { LanguageDef.Source.empty "parallel" with terms := [constant "zero" "Proc", constant "out" "Proc", parRule] }

/-- **Positive**: at a place of the category `Proc`, the compiled program absorbs the unit of a parallel composition by
one equation step. -/
theorem parallel_absorbs (relEnv : RelationEnv) : ∃ program, clausesOf parallel [] = .ok program ∧
    Derives (premiseRelations relEnv parallel) program equationRelation
      (placeRow [] (.base "Proc") (.collection .hashBag [.apply "zero" [], .apply "out" []] none))
      (encode (.collection .hashBag [.apply "out" []] none)) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf parallel [] = .ok program := ⟨_, rfl⟩
  have equations := (clausesOf_spec computed).2.1
  have notFree : parallel.isEquationFree = false := by decide
  have algebraRule : AlgebraRule parallel parRule .hashBag { flatten := true, unit := some "zero" } :=
    ⟨by simp [parallel], rfl, ⟨"ps", rfl⟩, fun unit unitIs =>
      ⟨constant "zero" "Proc", by simp [parallel], Option.some.inj unitIs, rfl, rfl⟩⟩
  exact ⟨program, computed, lawStep_complete equations notFree (CollectionLaws.law_complete (bound := [])
    (equations.laws notFree _ (premiseRelations_names relEnv parallel)) (by decide)
    (.inl (.unitElim (pre := []) (post := [.apply "out" []]) algebraRule rfl
      (.cons (constant_typed (by simp [parallel, parRule])) (.nil _ _)))))⟩

/-- An algebra declared on a collection of another category. -/
def mixedRule : GrammarRule :=
  { label := "mixed", category := "Proc", params := [.simple "ms" (.collection .hashBag (.base "Mol"))],
    syntaxPattern := [], algebra? := some { flatten := true, unit := none } }

def mixing : LanguageDef.Source := { LanguageDef.Source.empty "mixing" with terms := [constant "a" "Mol", mixedRule] }

/-- **Negative**: an algebra declared on a collection of another category is not lawful, and derives no clauses of
an algebra. -/
theorem mixing_unlawful : CollectionLaws.algebraOf? mixing mixedRule = none := by decide

/-- A call reads its body from a relation and takes the silent guard the body offers; the body's other guards stay in
the query as an open tail. -/
def callTau : RewriteRule where
  name := "CallTau"
  typeContext := []
  premises := [.relationQuery "Body" [.fvar "K", .fvar "A",
    .apply "CSum" [.collection .hashBag [.apply "CTau" [.fvar "p"]] (some "m")]]]
  left := .apply "CCall" [.fvar "K", .fvar "A"]
  right := .fvar "p"

def calling : LanguageDef.Source := { LanguageDef.Source.empty "calling" with rewrites := [callTau] }

/-- A relation of bodies: the constant `CZ` with no arguments has a sum of the given guards, whatever is asked. -/
def bodies (guards : List Pattern) : RelationEnv where
  tuples relation _ := if relation = "Body" then
    [[.apply "CZ" [], .apply "CArgNil" [], .apply "CSum" [.collection .hashBag guards none]]] else []

/-- An action and a silent guard, in the other order than the rule names them. -/
def bothGuards : List Pattern := [.apply "CAct" [.apply "a" [], .apply "CNil" []], .apply "CTau" [.apply "done" []]]

/-- An action alone. -/
def actionGuard : List Pattern := [.apply "CAct" [.apply "a" [], .apply "CNil" []]]

/-- A relation of bodies of data answers data with data. -/
theorem bodies_dataRows {guards : List Pattern} (data : isDataList guards = true) (language : LanguageDef.Source) :
    DataRows (bodies guards) language := by
  intro relation asked row offered askedData
  simp only [QueryPremises.queryRows, bodies, builtinRelationTuples, List.mem_append] at offered
  rcases offered with builtin | answered
  · split at builtin
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at builtin
      simp only [isDataList, Bool.and_eq_true] at askedData
      rcases builtin with rfl | rfl <;> simp [isDataList, askedData]
    · simp at builtin
  · split at answered
    · simp only [List.mem_singleton] at answered
      subst answered
      simp [isDataList, isData, data]
    · simp at answered

/-- The relation the call asks with its bag left open answers with data. -/
theorem bodies_openRows {guards : List Pattern} (data : isDataList guards = true) :
    LanguageOpenRows (bodies guards) calling := by
  refine ⟨fun rule member => ?_, fun _ member => absurd member List.not_mem_nil,
    fun _ member => absurd member List.not_mem_nil⟩
  simp only [calling, List.mem_singleton] at member
  subst member
  intro query inside bindings _ _ row offered _ _ _
  have opened : (openQueries (names callTau.left) callTau.premises).map (·.relation) = ["Body"] := by decide
  have isBody : query.relation = "Body" := by
    have := List.mem_map_of_mem (f := (·.relation)) inside
    rwa [opened, List.mem_singleton] at this
  rw [isBody] at offered
  have builtin : ∀ asked, builtinRelationTuples calling "Body" asked = [] := fun _ => by
    simp [builtinRelationTuples]
  simp only [QueryPremises.queryRows, builtin, bodies, List.nil_append, ite_eq_left, List.mem_singleton] at offered
  subst offered
  simp [isDataList, isData, data]

/-- **Positive**: a rule asking its relation with a bag left open compiles. -/
theorem calling_compiles : (clausesOf calling []).isOk = true := by decide

/-- **Positive**: the call takes the silent guard of its body, which the body lists after an action; the reference
steps so, and the compiled program derives the step. -/
theorem calling_steps : ∃ program, clausesOf calling [] = .ok program ∧
    Step (bodies bothGuards) calling (.apply "CCall" [.apply "CZ" [], .apply "CArgNil" []]) (.apply "done" []) ∧
    Derives (premiseRelations (bodies bothGuards) calling) program stepRelation
      (encode (.apply "CCall" [.apply "CZ" [], .apply "CArgNil" []])) (encode (.apply "done" [])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf calling [] = .ok program := ⟨_, rfl⟩
  have stepped : Step (bodies bothGuards) calling (.apply "CCall" [.apply "CZ" [], .apply "CArgNil" []])
      (.apply "done" []) :=
    ⟨.rule 0 [("A", .apply "CArgNil" []), ("K", .apply "CZ" [])]
      [.base [("p", .apply "done" []), ("m", .collection .hashBag actionGuard none), ("A", .apply "CArgNil" []),
        ("K", .apply "CZ" [])]],
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff (bodies bothGuards) calling _).mp
        (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (bodies_dataRows (by decide) _)
    (bodies_openRows (by decide)).rules (clausesOf_spec computed).1 (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr
      ⟨_, rfl, stepped⟩⟩

/-- **Negative**: a body without a silent guard gives the call no step. -/
theorem calling_needs_the_guard {program : List Clause} (computed : clausesOf calling [] = .ok program) (w : Expr) :
    ¬ Derives (premiseRelations (bodies actionGuard) calling) program stepRelation
      (encode (.apply "CCall" [.apply "CZ" [], .apply "CArgNil" []])) w := by
  intro derived
  obtain ⟨t, -, step⟩ := (derives_step_iff (bodies_dataRows (by decide) _)
    (bodies_openRows (by decide)).rules (clausesOf_spec computed).1 (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mp derived
  obtain ⟨rule, member, initial, final, witnesses, matched, passed, -⟩ := (StepPremises.step_iff (by decide)).mp step
  simp only [calling, List.mem_singleton] at member
  subst member
  have found := matchPattern_iff_matchRel.mpr matched
  have matches_ : matchPattern callTau.left (.apply "CCall" [.apply "CZ" [], .apply "CArgNil" []]) =
      [[("A", .apply "CArgNil" []), ("K", .apply "CZ" [])]] := by decide +kernel
  rw [matches_, List.mem_singleton] at found
  subst found
  cases passed with
  | cons here _ =>
    obtain ⟨-, offered⟩ := StepPremises.premiseValid_base rfl here
    have none_ : premiseStepWithEnv (bodies actionGuard) calling
        [("A", .apply "CArgNil" []), ("K", .apply "CZ" [])] (.relationQuery "Body" [.fvar "K", .fvar "A",
          .apply "CSum" [.collection .hashBag [.apply "CTau" [.fvar "p"]] (some "m")]]) = [] := by decide +kernel
    rw [none_] at offered
    exact absurd offered List.not_mem_nil

/-- `Go` steps to a bag holding `a` after `b`. -/
def produce : RewriteRule where
  name := "produce"
  typeContext := []
  premises := []
  left := .apply "Go" []
  right := .collection .hashBag [.apply "b" [], .apply "a" []] none

/-- `Gone` steps to a bag without `a`. -/
def drain : RewriteRule where
  name := "drain"
  typeContext := []
  premises := []
  left := .apply "Gone" []
  right := .collection .hashBag [.apply "b" []] none

/-- Taking `a` from what the argument steps to leaves the rest of the bag; the step premise's target is a bag with
an open rest. -/
def take : RewriteRule where
  name := "take"
  typeContext := []
  premises := [.congruence (.fvar "S") (.collection .hashBag [.apply "a" []] (some "r"))]
  left := .apply "Take" [.fvar "S"]
  right := .fvar "r"

def taking : LanguageDef.Source := { LanguageDef.Source.empty "taking" with rewrites := [produce, drain, take] }

/-- **Positive**: a step premise whose target is a bag with an open rest compiles. -/
theorem taking_compiles : (clausesOf taking []).isOk = true := by decide

/-- **Positive**: `Take(Go)` takes `a` from the bag `Go` steps to, wherever it stands; the reference steps so, and the
compiled program derives the step. -/
theorem taking_steps : ∃ program, clausesOf taking [] = .ok program ∧
    Step RelationEnv.empty taking (.apply "Take" [.apply "Go" []]) (.collection .hashBag [.apply "b" []] none) ∧
    Derives (premiseRelations RelationEnv.empty taking) program stepRelation (encode (.apply "Take" [.apply "Go" []]))
      (encode (.collection .hashBag [.apply "b" []] none)) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf taking [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty taking (.apply "Take" [.apply "Go" []])
      (.collection .hashBag [.apply "b" []] none) :=
    ⟨.rule 2 [("S", .apply "Go" [])] [.premiseStep (.rule 0 [] [])
        (.collection .hashBag [.apply "b" [], .apply "a" []] none) [("r", .collection .hashBag [.apply "b" []] none)]
        [("r", .collection .hashBag [.apply "b" []] none), ("S", .apply "Go" [])]],
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff RelationEnv.empty taking _).mp
        (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1 (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr
      ⟨_, rfl, stepped⟩⟩

/-- `Gone` steps only to the bag without `a`. -/
theorem gone_steps {t : Pattern} (stepped : Step RelationEnv.empty taking (.apply "Gone" []) t) :
    t = .collection .hashBag [.apply "b" []] none := by
  obtain ⟨rule, member, initial, final, witnesses, matched, passed, reduced⟩ :=
    (StepPremises.step_iff (by decide)).mp stepped
  have found := matchPattern_iff_matchRel.mpr matched
  simp only [taking, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have none_ : matchPattern produce.left (.apply "Gone" []) = [] := by decide +kernel
    rw [none_] at found
    exact absurd found List.not_mem_nil
  · have one : matchPattern drain.left (.apply "Gone" []) = [[]] := by decide +kernel
    rw [one, List.mem_singleton] at found
    subst found
    cases passed
    exact Option.some.inj (reduced.symm.trans rfl)
  · have none_ : matchPattern take.left (.apply "Gone" []) = [] := by decide +kernel
    rw [none_] at found
    exact absurd found List.not_mem_nil

/-- **Negative**: `Take(Gone)` does not step, for the bag `Gone` steps to holds no `a`. -/
theorem taking_needs_the_element {program : List Clause} (computed : clausesOf taking [] = .ok program) (w : Expr) :
    ¬ Derives (premiseRelations RelationEnv.empty taking) program stepRelation
      (encode (.apply "Take" [.apply "Gone" []])) w := by
  intro derived
  obtain ⟨t, -, step⟩ := (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mp derived
  obtain ⟨rule, member, initial, final, witnesses, matched, passed, -⟩ := (StepPremises.step_iff (by decide)).mp step
  have found := matchPattern_iff_matchRel.mpr matched
  simp only [taking, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have none_ : matchPattern produce.left (.apply "Take" [.apply "Gone" []]) = [] := by decide +kernel
    rw [none_] at found
    exact absurd found List.not_mem_nil
  · have none_ : matchPattern drain.left (.apply "Take" [.apply "Gone" []]) = [] := by decide +kernel
    rw [none_] at found
    exact absurd found List.not_mem_nil
  · have one : matchPattern take.left (.apply "Take" [.apply "Gone" []]) = [[("S", .apply "Gone" [])]] := by
      decide +kernel
    rw [one, List.mem_singleton] at found
    subst found
    cases passed with
    | cons here _ =>
      obtain ⟨inner, candidate, picked, instantiated, -, moved, innerValid, pickedIn, -⟩ :=
        StepPremises.premiseValid_step rfl here
      have sourceIs : applyBindingsMoved? (captureSitesOf take.left take.premises) [("S", .apply "Gone" [])]
          (stepDepth (captureSitesOf take.left take.premises) (.congruence (.fvar "S")
            (.collection .hashBag [.apply "a" []] (some "r")))) (.fvar "S") = some (.apply "Gone" []) := by
        decide +kernel
      rw [sourceIs, Option.some.injEq] at moved
      subst moved
      obtain rfl := gone_steps ⟨inner, innerValid⟩
      have none_ : matchPattern (.collection .hashBag [.apply "a" []] (some "r"))
          (.collection .hashBag [.apply "b" []] none) = [] := by decide +kernel
      rw [none_] at pickedIn
      exact absurd pickedIn List.not_mem_nil

/-- A query whose bag rest the left side binds: the request splices the bound rest's elements in after `p`. -/
def boundRest : RewriteRule where
  name := "BoundRest"
  typeContext := []
  premises := [.relationQuery "Body" [.collection .hashBag [.fvar "p"] (some "m")]]
  left := .apply "Ask" [.collection .hashBag [] (some "m")]
  right := .fvar "p"

def bounding : LanguageDef.Source := { LanguageDef.Source.empty "bounding" with rewrites := [boundRest] }

/-- A relation of one bag, whatever is asked. -/
def holding (items : List Pattern) : RelationEnv where
  tuples relation _ := if relation = "Body" then [[.collection .hashBag items none]] else []

/-- A relation of one bag of data answers data with data. -/
theorem holding_dataRows {items : List Pattern} (data : isDataList items = true) (language : LanguageDef.Source) :
    DataRows (holding items) language := by
  intro relation asked row offered askedData
  simp only [QueryPremises.queryRows, holding, builtinRelationTuples, List.mem_append] at offered
  rcases offered with builtin | answered
  · split at builtin
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at builtin
      simp only [isDataList, Bool.and_eq_true] at askedData
      rcases builtin with rfl | rfl <;> simp [isDataList, askedData]
    · simp at builtin
  · split at answered
    · simp only [List.mem_singleton] at answered
      subst answered
      simp [isDataList, isData, data]
    · simp at answered

/-- **Positive**: a query whose bag rest the left side binds compiles; its request splices the rest in. -/
theorem bounding_compiles : (clausesOf bounding []).isOk = true := by decide

/-- **Positive**: `Ask({a, b})` asks for a bag `{p, a, b}` and gets `{c, a, b}`, so `p` is `c`; the reference steps
so, and the compiled program derives the step. -/
theorem bounding_steps : ∃ program, clausesOf bounding [] = .ok program ∧
    Step (holding [.apply "c" [], .apply "a" [], .apply "b" []]) bounding
      (.apply "Ask" [.collection .hashBag [.apply "a" [], .apply "b" []] none]) (.apply "c" []) ∧
    Derives (premiseRelations (holding [.apply "c" [], .apply "a" [], .apply "b" []]) bounding) program
      stepRelation (encode (.apply "Ask" [.collection .hashBag [.apply "a" [], .apply "b" []] none]))
      (encode (.apply "c" [])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf bounding [] = .ok program := ⟨_, rfl⟩
  have stepped : Step (holding [.apply "c" [], .apply "a" [], .apply "b" []]) bounding
      (.apply "Ask" [.collection .hashBag [.apply "a" [], .apply "b" []] none]) (.apply "c" []) :=
    ⟨.rule 0 [("m", .collection .hashBag [.apply "a" [], .apply "b" []] none)]
      [.base [("p", .apply "c" []), ("m", .collection .hashBag [.apply "a" [], .apply "b" []] none)]],
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ bounding _).mp (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (holding_dataRows (by decide) _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-- A bag matched against the built-in equality with an element `a` and an open rest; the left side binds the bag. -/
def strip : RewriteRule where
  name := "strip"
  typeContext := []
  premises := [.relationQuery "eq" [.fvar "x", .collection .hashBag [.apply "a" []] (some "m")]]
  left := .apply "Strip" [.fvar "x"]
  right := .fvar "m"

def stripping : LanguageDef.Source := { LanguageDef.Source.empty "stripping" with rewrites := [strip] }

/-- The built-in equality, its left side bound, answers data wherever its arguments match. -/
theorem stripping_openRows (relEnv : RelationEnv)
    (own : ∀ asked row, row ∈ relEnv.tuples "eq" asked → isDataList row = true) :
    LanguageOpenRows relEnv stripping :=
  ⟨fun rule member => by
      simp only [stripping, List.mem_singleton] at member
      subst member
      exact StepPremises.openRows_eq own (by decide) _,
    fun _ member => absurd member List.not_mem_nil, fun _ member => absurd member List.not_mem_nil⟩

/-- **Positive**: `Strip({b, a})` takes `a` out of the bag by the built-in equality, whose echo of the open request is
rejected by the bound bag; the reference steps so, and the compiled program derives the step. -/
theorem stripping_steps : ∃ program, clausesOf stripping [] = .ok program ∧
    Step RelationEnv.empty stripping (.apply "Strip" [.collection .hashBag [.apply "b" [], .apply "a" []] none])
      (.collection .hashBag [.apply "b" []] none) ∧
    Derives (premiseRelations RelationEnv.empty stripping) program stepRelation
      (encode (.apply "Strip" [.collection .hashBag [.apply "b" [], .apply "a" []] none]))
      (encode (.collection .hashBag [.apply "b" []] none)) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf stripping [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty stripping
      (.apply "Strip" [.collection .hashBag [.apply "b" [], .apply "a" []] none])
      (.collection .hashBag [.apply "b" []] none) :=
    ⟨.rule 0 [("x", .collection .hashBag [.apply "b" [], .apply "a" []] none)]
      [.base [("m", .collection .hashBag [.apply "b" []] none),
        ("x", .collection .hashBag [.apply "b" [], .apply "a" []] none)]],
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ stripping _).mp (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (stripping_openRows _ fun _ _ inside => absurd inside List.not_mem_nil).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-- The same equality with a left side nothing has bound. -/
def unboundStrip : RewriteRule where
  name := "unboundStrip"
  typeContext := []
  premises := [.relationQuery "eq" [.fvar "x", .collection .hashBag [.apply "a" []] (some "m")]]
  left := .apply "Bad" []
  right := .fvar "x"

/-- **Negative**: with its left side unbound, the built-in equality's echo of the open request matches, binding `x`
to the open bag, which is no datum: the law fails in every environment, and the theorems promise nothing of the
rule. -/
theorem unboundEq_unlawful (relEnv : RelationEnv) (language : LanguageDef.Source) :
    ¬ OpenRows relEnv language (names unboundStrip.left) unboundStrip.premises := by
  intro rows
  have echo := rows ⟨"eq", [.fvar "x", .collection .hashBag [.apply "a" []] (some "m")], []⟩ (by decide) []
    (fun _ _ found => by simp at found) (fun _ _ inside => absurd inside List.not_mem_nil)
    [.collection .hashBag [.apply "a" []] (some "m"), .collection .hashBag [.apply "a" []] (some "m")]
    (by simp [QueryPremises.queryRows, builtinRelationTuples, applyBindings])
    [("m", .collection .hashBag [] none), ("x", .collection .hashBag [.apply "a" []] (some "m"))]
    (Mettapedia.OSLF.MeTTaIL.MatchSpec.matchArgs_sound (by decide +kernel))
    (fun _ inside => absurd inside List.not_mem_nil)
  exact absurd echo (by decide)

/-- A rest one query matches, which a later query splices in. -/
def rematch : RewriteRule where
  name := "rematch"
  typeContext := []
  premises := [.relationQuery "Body" [.collection .hashBag [.fvar "x"] (some "m")],
    .relationQuery "Body" [.collection .hashBag [.fvar "y"] (some "m")]]
  left := .apply "Pair" []
  right := .apply "Pair" [.fvar "x", .fvar "y"]

def rematching : LanguageDef.Source := { LanguageDef.Source.empty "rematching" with rewrites := [rematch] }

/-- **Positive**: a bag rest an earlier query matched is spliced into a later request. -/
theorem rematching_compiles : (clausesOf rematching []).isOk = true := by decide

/-- A name bound whole by the left side, then used as a bag rest of a query. -/
def askWhole : RewriteRule where
  name := "askWhole"
  typeContext := []
  premises := [.relationQuery "Body" [.collection .hashBag [.fvar "p"] (some "m")]]
  left := .apply "Ask" [.fvar "m"]
  right := .fvar "p"

def askingWhole : LanguageDef.Source := { LanguageDef.Source.empty "askingWhole" with rewrites := [askWhole] }

/-- **Positive**: a bag rest bound before as a whole value is spliced into the request by unwrapping its value, and is
matched again against the row the query gets, so wherever the query holds it is a closed bag; it compiles. -/
theorem askingWhole_compiles : (clausesOf askingWhole []).isOk = true := by decide

/-! ### Splices of names bound whole -/

/-- A name bound whole by the left side, spliced in as a bag rest. -/
def spliceWhole : RewriteRule where
  name := "spliceWhole"
  typeContext := []
  premises := []
  left := .apply "Put" [.fvar "x", .fvar "r"]
  right := .apply "Got" [.collection .hashBag [.fvar "x"] (some "r")]

def splicing : LanguageDef.Source := { LanguageDef.Source.empty "splicing" with rewrites := [spliceWhole] }

/-- **Positive**: a bag rest that the left side binds whole compiles; it is spliced in by unwrapping its value. -/
theorem splicing_compiles : (clausesOf splicing []).isOk = true := by decide

/-- `Put(a, {b})`. -/
def putBag : Pattern := .apply "Put" [.apply "a" [], .collection .hashBag [.apply "b" []] none]

/-- `Put(a, b)`. -/
def putName : Pattern := .apply "Put" [.apply "a" [], .apply "b" []]

/-- Every step from `Put(a, {b})` closes its splices: its only instance binds `r` to the bag `{b}`. -/
theorem putBag_closes : SplicesClose RelationEnv.empty splicing putBag := by
  intro witness t valid
  cases valid with
  | rule found matched passed _reduced =>
      rename_i index rule initial final witnesses
      cases index with
      | succ _ => simp [splicing] at found
      | zero =>
          simp only [splicing, List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          have one : matchPattern spliceWhole.left putBag =
              [[("r", .collection .hashBag [.apply "b" []] none), ("x", .apply "a" [])]] := by decide +kernel
          rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal,
            StepPremises.captureCompatible_match (rule := spliceWhole) (by decide +kernel), one, List.mem_singleton] at matched
          subst matched
          cases passed
          decide +kernel

/-- **Positive**: `Put(a, {b})` steps to `Got({a, b})`, `r`'s elements spliced in after `a`; the reference steps so,
and the compiled program derives the step. -/
theorem splicing_steps : ∃ program, clausesOf splicing [] = .ok program ∧
    Step RelationEnv.empty splicing putBag (.apply "Got" [.collection .hashBag [.apply "a" [], .apply "b" []] none]) ∧
    Derives (premiseRelations RelationEnv.empty splicing) program stepRelation (encode putBag)
      (encode (.apply "Got" [.collection .hashBag [.apply "a" [], .apply "b" []] none])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf splicing [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty splicing putBag
      (.apply "Got" [.collection .hashBag [.apply "a" [], .apply "b" []] none]) :=
    ⟨.rule 0 [("r", .collection .hashBag [.apply "b" []] none), ("x", .apply "a" [])] [],
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ splicing _).mp (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    putBag_closes (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-- **Negative**: `Put(a, b)` binds `r` to a name, no collection. The reference steps to `Got` of a bag left open at
`r`, which is no datum; the splice does not close there; and the compiled program derives no step from it. -/
theorem splicing_needs_a_collection {program : List Clause} (computed : clausesOf splicing [] = .ok program) :
    Step RelationEnv.empty splicing putName (.apply "Got" [.collection .hashBag [.apply "a" []] (some "r")]) ∧
      isData (.apply "Got" [.collection .hashBag [.apply "a" []] (some "r")]) = false ∧
      ¬ SplicesClose RelationEnv.empty splicing putName ∧
      ∀ w, ¬ Derives (premiseRelations RelationEnv.empty splicing) program stepRelation (encode putName) w := by
  have valid : StepValid RelationEnv.empty splicing putName
      (.rule 0 [("r", .apply "b" []), ("x", .apply "a" [])] [])
      (.apply "Got" [.collection .hashBag [.apply "a" []] (some "r")]) :=
    (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ splicing _).mp (by decide +kernel)
  refine ⟨⟨_, valid⟩, by decide, fun closing => absurd (closing _ _ valid) (by decide +kernel), ?_⟩
  rintro w ⟨depth, derived⟩
  obtain ⟨t, -, rule, member, initial, final, witnesses, matched, passed, -, closesHere⟩ :=
    DemandRules.closedInstance_of_derivesAt (clausesOf_spec computed).1 depth derived
  simp only [splicing, List.mem_singleton] at member
  subst member
  have found : initial ∈ matchPattern spliceWhole.left putName := by
    rw [← StepPremises.captureCompatible_match (rule := spliceWhole) (by decide +kernel)]
    exact matched
  have one : matchPattern spliceWhole.left putName = [[("r", .apply "b" []), ("x", .apply "a" [])]] := by
    decide +kernel
  rw [one, List.mem_singleton] at found
  subst found
  cases passed
  exact absurd closesHere (by decide +kernel)

/-- Restoring a store with no heads gives it back. -/
def restoreNil : RewriteRule where
  name := "RestoreNil"
  typeContext := []
  premises := []
  left := .apply "Restore" [.apply "Heads" [.collection .vec [] none], .apply "Store" [.fvar "contents"]]
  right := .apply "Restored" [.apply "Store" [.fvar "contents"]]

/-- Restoring a head: the store restored with the other heads, bound whole by the premise's target, with the head
spliced in. -/
def restoreCons : RewriteRule where
  name := "RestoreCons"
  typeContext := []
  premises := [.congruence (.apply "Restore" [.apply "Heads" [.fvar "tail"], .apply "Store" [.fvar "contents"]])
    (.apply "Restored" [.apply "Store" [.fvar "result"]])]
  left := .apply "Restore" [.apply "Heads" [.collection .vec [.fvar "head"] (some "tail")],
    .apply "Store" [.fvar "contents"]]
  right := .apply "Restored" [.apply "Store" [.collection .hashBag [.fvar "head"] (some "result")]]

def restoring : LanguageDef.Source := { LanguageDef.Source.empty "restoring" with rewrites := [restoreNil, restoreCons] }

/-- **Positive**: a bag rest that a step premise's target binds whole compiles. -/
theorem restoring_compiles : (clausesOf restoring []).isOk = true := by decide

/-- `Restore([a], {b})`. -/
def restoreSource : Pattern :=
  .apply "Restore" [.apply "Heads" [.collection .vec [.apply "a" []] none],
    .apply "Store" [.collection .hashBag [.apply "b" []] none]]

/-- The witness restoring `a` into `{b}`: the premise restores no heads into `{b}`, binding `result` to `{b}`. -/
def restoreWitness : Witness :=
  .rule 1 [("contents", .collection .hashBag [.apply "b" []] none), ("tail", .collection .vec [] none),
      ("head", .apply "a" [])]
    [.premiseStep (.rule 0 [("contents", .collection .hashBag [.apply "b" []] none)] [])
      (.apply "Restored" [.apply "Store" [.collection .hashBag [.apply "b" []] none]])
      [("result", .collection .hashBag [.apply "b" []] none)]
      [("result", .collection .hashBag [.apply "b" []] none), ("contents", .collection .hashBag [.apply "b" []] none),
        ("tail", .collection .vec [] none), ("head", .apply "a" [])]]

/-- **Positive**: `Restore([a], {b})` steps to `Restored({a, b})`; the witness closes its splices, which the
witness alone decides, and the compiled program derives the step. -/
theorem restoring_steps : ∃ program, clausesOf restoring [] = .ok program ∧
    StepValid RelationEnv.empty restoring restoreSource restoreWitness
      (.apply "Restored" [.apply "Store" [.collection .hashBag [.apply "a" [], .apply "b" []] none]]) ∧
    StepPremises.closes restoring restoreWitness = true ∧
    Derives (premiseRelations RelationEnv.empty restoring) program stepRelation (encode restoreSource)
      (encode (.apply "Restored" [.apply "Store" [.collection .hashBag [.apply "a" [], .apply "b" []] none]])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf restoring [] = .ok program := ⟨_, rfl⟩
  have valid : StepValid RelationEnv.empty restoring restoreSource restoreWitness
      (.apply "Restored" [.apply "Store" [.collection .hashBag [.apply "a" [], .apply "b" []] none]]) :=
    (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ restoring _).mp (by decide +kernel)
  have closed : StepPremises.closes restoring restoreWitness = true := by decide +kernel
  exact ⟨program, computed, valid, closed, DemandRules.derives_of_stepValid (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1 _
    (Nat.lt_succ_self _) (by decide) valid closed⟩

/-- A fact present in a store of facts. -/
def present : RewriteRule where
  name := "Present"
  typeContext := []
  premises := []
  left := .apply "Has" [.apply "Store" [.collection .hashSet [.fvar "e"] (some "rest")], .fvar "e"]
  right := .apply "Present" []

/-- An instance of a clause whose body facts are all present: its conclusion is added to the store, which the left
side binds whole. -/
def applyInstance : RewriteRule where
  name := "ApplyInstance"
  typeContext := []
  premises := [.forAll "B" "element"
    (.congruence (.apply "Has" [.apply "Store" [.fvar "known"], .fvar "element"]) (.apply "Present" []))]
  left := .apply "Apply" [.fvar "conclusion", .apply "Body" [.fvar "B"], .apply "Store" [.fvar "known"]]
  right := .apply "Applied" [.apply "Store" [.collection .hashSet [.fvar "conclusion"] (some "known")]]

def inferring : LanguageDef.Source := { LanguageDef.Source.empty "inferring" with rewrites := [present, applyInstance] }

/-- **Positive**: a set rest that the left side binds whole, read by a quantified premise, compiles. -/
theorem inferring_compiles : (clausesOf inferring []).isOk = true := by decide

/-- `Apply(g, [f], #{f})`. -/
def inferSource : Pattern :=
  .apply "Apply" [.apply "g" [], .apply "Body" [.collection .vec [.apply "f" []] none],
    .apply "Store" [.collection .hashSet [.apply "f" []] none]]

/-- The witness adding `g`: the only body fact `f` is present in `#{f}`. -/
def inferWitness : Witness :=
  .rule 1 [("B", .collection .vec [.apply "f" []] none), ("known", .collection .hashSet [.apply "f" []] none),
      ("conclusion", .apply "g" [])]
    [.forAll [.premiseStep (.rule 0 [("rest", .collection .hashSet [] none), ("e", .apply "f" [])] [])
      (.apply "Present" []) []
      [("element", .apply "f" []), ("B", .collection .vec [.apply "f" []] none),
        ("known", .collection .hashSet [.apply "f" []] none), ("conclusion", .apply "g" [])]]]

/-- **Positive**: `Apply(g, [f], #{f})` steps to `Applied(#{g, f})`; the witness closes its splices, and the compiled
program derives the step. -/
theorem inferring_steps : ∃ program, clausesOf inferring [] = .ok program ∧
    StepValid RelationEnv.empty inferring inferSource inferWitness
      (.apply "Applied" [.apply "Store" [.collection .hashSet [.apply "g" [], .apply "f" []] none]]) ∧
    StepPremises.closes inferring inferWitness = true ∧
    Derives (premiseRelations RelationEnv.empty inferring) program stepRelation (encode inferSource)
      (encode (.apply "Applied" [.apply "Store" [.collection .hashSet [.apply "g" [], .apply "f" []] none]])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf inferring [] = .ok program := ⟨_, rfl⟩
  have valid : StepValid RelationEnv.empty inferring inferSource inferWitness
      (.apply "Applied" [.apply "Store" [.collection .hashSet [.apply "g" [], .apply "f" []] none]]) :=
    (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ inferring _).mp (by decide +kernel)
  have closed : StepPremises.closes inferring inferWitness = true := by decide +kernel
  exact ⟨program, computed, valid, closed, DemandRules.derives_of_stepValid (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1 _
    (Nat.lt_succ_self _) (by decide) valid closed⟩

/-- Reading a variable from a frame: its name is added to the set of names read, which the left side binds whole. -/
def readVar : RewriteRule where
  name := "ReadVar"
  typeContext := []
  premises := []
  left := .apply "Read" [.apply "Frame" [.collection .hashBag [.apply "Bind" [.fvar "v", .fvar "x"]] (some "rest")],
    .apply "Foot" [.fvar "rF"]]
  right := .apply "Value" [.fvar "x", .apply "Foot" [.collection .hashSet [.fvar "v"] (some "rF")]]

def reading : LanguageDef.Source := { LanguageDef.Source.empty "reading" with rewrites := [readVar] }

/-- **Positive**: a set rest that the left side binds whole, beside a bag rest the left side matches, compiles. -/
theorem reading_compiles : (clausesOf reading []).isOk = true := by decide

/-- `Read({Bind(u, c)}, #{w})`. -/
def readSource : Pattern :=
  .apply "Read" [.apply "Frame" [.collection .hashBag [.apply "Bind" [.apply "u" [], .apply "c" []]] none],
    .apply "Foot" [.collection .hashSet [.apply "w" []] none]]

/-- The witness reading `u`. -/
def readWitness : Witness :=
  .rule 0 [("rF", .collection .hashSet [.apply "w" []] none), ("rest", .collection .hashBag [] none),
    ("x", .apply "c" []), ("v", .apply "u" [])] []

/-- **Positive**: `Read({Bind(u, c)}, #{w})` steps to `Value(c, #{u, w})`; the witness closes its splices, and the
compiled program derives the step. -/
theorem reading_steps : ∃ program, clausesOf reading [] = .ok program ∧
    StepValid RelationEnv.empty reading readSource readWitness
      (.apply "Value" [.apply "c" [], .apply "Foot" [.collection .hashSet [.apply "u" [], .apply "w" []] none]]) ∧
    StepPremises.closes reading readWitness = true ∧
    Derives (premiseRelations RelationEnv.empty reading) program stepRelation (encode readSource)
      (encode (.apply "Value" [.apply "c" [], .apply "Foot" [.collection .hashSet [.apply "u" [], .apply "w" []] none]])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf reading [] = .ok program := ⟨_, rfl⟩
  have valid : StepValid RelationEnv.empty reading readSource readWitness
      (.apply "Value" [.apply "c" [], .apply "Foot" [.collection .hashSet [.apply "u" [], .apply "w" []] none]]) :=
    (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ reading _).mp (by decide +kernel)
  have closed : StepPremises.closes reading readWitness = true := by decide +kernel
  exact ⟨program, computed, valid, closed, DemandRules.derives_of_stepValid (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1 _
    (Nat.lt_succ_self _) (by decide) valid closed⟩

/-! ### Vector splices of names a premise's target binds whole -/

/-- Lowering no relations gives the empty program. -/
def lowerNone : RewriteRule where
  name := "LowerNone"
  typeContext := []
  premises := []
  left := .apply "Lower" [.apply "None" []]
  right := .apply "Program" [.collection .vec [] none]

/-- Lowering an odd entry gives a program that is no list. -/
def lowerOdd : RewriteRule where
  name := "LowerOdd"
  typeContext := []
  premises := []
  left := .apply "Lower" [.apply "Odd" []]
  right := .apply "Program" [.apply "b" []]

/-- Lowering a relation and more: the program of the others, bound whole by the premise's target, with the relation's
declaration first. -/
def lowerMore : RewriteRule where
  name := "LowerMore"
  typeContext := []
  premises := [.congruence (.apply "Lower" [.fvar "relations"]) (.apply "Program" [.fvar "rest"])]
  left := .apply "Lower" [.apply "More" [.fvar "identifier", .fvar "relations"]]
  right := .apply "Program" [.collection .vec [.apply "Declaration" [.fvar "identifier"]] (some "rest")]

def lowering : LanguageDef.Source :=
  { LanguageDef.Source.empty "lowering" with rewrites := [lowerNone, lowerOdd, lowerMore] }

/-- **Positive**: a vector rest that a step premise's target binds whole compiles; it is spliced in by unwrapping
its value. -/
theorem lowering_compiles : (clausesOf lowering []).isOk = true := by decide

/-- `Lower(More(a, None))`. -/
def lowerSource : Pattern := .apply "Lower" [.apply "More" [.apply "a" [], .apply "None" []]]

/-- The witness lowering `a` before no relations: the premise binds `rest` to the empty vector. -/
def lowerWitness : Witness :=
  .rule 2 [("relations", .apply "None" []), ("identifier", .apply "a" [])]
    [.premiseStep (.rule 0 [] []) (.apply "Program" [.collection .vec [] none]) [("rest", .collection .vec [] none)]
      [("rest", .collection .vec [] none), ("relations", .apply "None" []), ("identifier", .apply "a" [])]]

/-- **Positive**: `Lower(More(a, None))` steps to `Program([Declaration(a)])`; the witness closes its splices, and the
compiled program derives the step. -/
theorem lowering_steps : ∃ program, clausesOf lowering [] = .ok program ∧
    StepValid RelationEnv.empty lowering lowerSource lowerWitness
      (.apply "Program" [.collection .vec [.apply "Declaration" [.apply "a" []]] none]) ∧
    StepPremises.closes lowering lowerWitness = true ∧
    Derives (premiseRelations RelationEnv.empty lowering) program stepRelation (encode lowerSource)
      (encode (.apply "Program" [.collection .vec [.apply "Declaration" [.apply "a" []]] none])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf lowering [] = .ok program := ⟨_, rfl⟩
  have valid : StepValid RelationEnv.empty lowering lowerSource lowerWitness
      (.apply "Program" [.collection .vec [.apply "Declaration" [.apply "a" []]] none]) :=
    (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ lowering _).mp (by decide +kernel)
  have closed : StepPremises.closes lowering lowerWitness = true := by decide +kernel
  exact ⟨program, computed, valid, closed, DemandRules.derives_of_stepValid (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1 _
    (Nat.lt_succ_self _) (by decide) valid closed⟩

/-- `Lower(More(a, Odd))`. -/
def lowerOddSource : Pattern := .apply "Lower" [.apply "More" [.apply "a" [], .apply "Odd" []]]

/-- `Lower(Odd)` steps only to `Program(b)`. -/
theorem odd_steps {t : Pattern} (stepped : Step RelationEnv.empty lowering (.apply "Lower" [.apply "Odd" []]) t) :
    t = .apply "Program" [.apply "b" []] := by
  obtain ⟨rule, member, initial, final, witnesses, matched, passed, reduced⟩ :=
    (StepPremises.step_iff (by decide)).mp stepped
  have found := matchPattern_iff_matchRel.mpr matched
  simp only [lowering, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have none_ : matchPattern lowerNone.left (.apply "Lower" [.apply "Odd" []]) = [] := by decide +kernel
    rw [none_] at found
    exact absurd found List.not_mem_nil
  · have one : matchPattern lowerOdd.left (.apply "Lower" [.apply "Odd" []]) = [[]] := by decide +kernel
    rw [one, List.mem_singleton] at found
    subst found
    cases passed
    exact Option.some.inj (reduced.symm.trans rfl)
  · have none_ : matchPattern lowerMore.left (.apply "Lower" [.apply "Odd" []]) = [] := by decide +kernel
    rw [none_] at found
    exact absurd found List.not_mem_nil

/-- **Negative**: `Lower(More(a, Odd))` binds `rest` to `b`, no vector. The reference steps to `Program` of a vector
left open at `rest`, which is no datum; the splice does not close there; and the compiled program derives no step
from it. -/
theorem lowering_needs_a_vector {program : List Clause} (computed : clausesOf lowering [] = .ok program) :
    Step RelationEnv.empty lowering lowerOddSource
      (.apply "Program" [.collection .vec [.apply "Declaration" [.apply "a" []]] (some "rest")]) ∧
      isData (.apply "Program" [.collection .vec [.apply "Declaration" [.apply "a" []]] (some "rest")]) = false ∧
      ¬ SplicesClose RelationEnv.empty lowering lowerOddSource ∧
      ∀ w, ¬ Derives (premiseRelations RelationEnv.empty lowering) program stepRelation (encode lowerOddSource) w := by
  have valid : StepValid RelationEnv.empty lowering lowerOddSource
      (.rule 2 [("relations", .apply "Odd" []), ("identifier", .apply "a" [])]
        [.premiseStep (.rule 1 [] []) (.apply "Program" [.apply "b" []]) [("rest", .apply "b" [])]
          [("rest", .apply "b" []), ("relations", .apply "Odd" []), ("identifier", .apply "a" [])]])
      (.apply "Program" [.collection .vec [.apply "Declaration" [.apply "a" []]] (some "rest")]) :=
    (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.checkStep_eq_some_iff _ lowering _).mp (by decide +kernel)
  refine ⟨⟨_, valid⟩, by decide, fun closing => absurd (closing _ _ valid) (by decide +kernel), ?_⟩
  rintro w ⟨depth, derived⟩
  obtain ⟨t, -, rule, member, initial, final, witnesses, matched, passed, -, closesHere⟩ :=
    DemandRules.closedInstance_of_derivesAt (clausesOf_spec computed).1 depth derived
  have found : initial ∈ matchPattern rule.left lowerOddSource := by
    rw [← StepPremises.captureCompatible_match
      (List.all_eq_true.mp (by decide +kernel : lowering.rewrites.all StepPremises.captureCompatible = true) rule member)]
    exact matched
  simp only [lowering, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have none_ : matchPattern lowerNone.left lowerOddSource = [] := by decide +kernel
    rw [none_] at found
    exact absurd found List.not_mem_nil
  · have none_ : matchPattern lowerOdd.left lowerOddSource = [] := by decide +kernel
    rw [none_] at found
    exact absurd found List.not_mem_nil
  · have one : matchPattern lowerMore.left lowerOddSource =
        [[("relations", .apply "Odd" []), ("identifier", .apply "a" [])]] := by decide +kernel
    rw [one, List.mem_singleton] at found
    subst found
    cases passed with
    | cons here rest =>
      obtain ⟨inner, candidate, picked, instantiated, -, moved, innerValid, pickedIn, merged⟩ :=
        StepPremises.premiseValid_step rfl here
      have sourceIs : applyBindingsMoved? (captureSitesOf lowerMore.left lowerMore.premises)
          [("relations", .apply "Odd" []), ("identifier", .apply "a" [])]
          (stepDepth (captureSitesOf lowerMore.left lowerMore.premises)
            (.congruence (.apply "Lower" [.fvar "relations"]) (.apply "Program" [.fvar "rest"])))
          (.apply "Lower" [.fvar "relations"]) = some (.apply "Lower" [.apply "Odd" []]) := by decide +kernel
      rw [sourceIs, Option.some.injEq] at moved
      subst moved
      obtain rfl := odd_steps ⟨inner, innerValid⟩
      have one' : matchPattern (.apply "Program" [.fvar "rest"]) (.apply "Program" [.apply "b" []]) =
          [[("rest", .apply "b" [])]] := by decide +kernel
      rw [one', List.mem_singleton] at pickedIn
      subst pickedIn
      have mergedIs : mergeBindings [("relations", .apply "Odd" []), ("identifier", .apply "a" [])]
          [("rest", .apply "b" [])] =
            some [("rest", .apply "b" []), ("relations", .apply "Odd" []), ("identifier", .apply "a" [])] := by
        decide +kernel
      rw [mergedIs, Option.some.injEq] at merged
      subst merged
      cases rest
      exact absurd closesHere (by decide +kernel)

end Controls

end Mettapedia.GSLT.Compilation.Uniform.EquationRules

#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.clausesOf_canonical
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.clausesOf_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.clausesOf_generates
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.swapping_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.swappingTyped_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.swapping_unsorted
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.collapse_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.detaching_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.chaos_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.stepped_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.literalStep_needs_the_name
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.restricting_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.shadowing_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.shadowRest_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.shadowRest_needs_every
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.unboundQuantifier_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.everyUnbound_never_fires
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.unboundFresh_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.unboundFresh_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.unboundFresh_reads_the_name
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.reacting_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.binding_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.eta_sorts
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.eta_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.betaEquation_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.beta_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.beta_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.beta_needs_abstraction
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.weakening_named_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.weakening_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.unfolding_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.rekinding_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.souping_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.souping_reorders
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.parallel_absorbs
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.mixing_unlawful
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.calling_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.calling_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.calling_needs_the_guard
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.bounding_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.bounding_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.stripping_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.unboundEq_unlawful
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.rematching_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.askingWhole_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.taking_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.taking_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.taking_needs_the_element
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.splicing_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.splicing_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.splicing_needs_a_collection
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.restoring_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.inferring_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.reading_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.lowering_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.lowering_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls.lowering_needs_a_vector
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.derivesAt_inContext
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.complete_inContext
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.clausesOf_spec
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.derives_move_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationRules.lawStep_complete
