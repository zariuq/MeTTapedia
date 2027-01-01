module

public import Mettapedia.GSLT.Compilation.Uniform.Totality
public import Mettapedia.GSLT.LanguageDef.SchemaSortInference
public import Mettapedia.GSLT.LanguageDef.ConstructorSupport

/-!
# Deciding well-formedness and compilability

`checkWellFormed signatures language` evaluates to `true` only on well-formed presentations (`wellFormed_of_check`),
and `checkCompilable language` exactly on the presentations the compiler reads (`compilable_iff_check`), so totality
(`Totality.clausesOf_total`) applies to every presentation both accept. `checkWellFormed` is a conjunction of the
checkers of the sorted theory, read at the sorts and scopes a presentation's sides determine:

* **a rule** is tried at each sort the roots of its sides determine (`ruleSorts`), at the scope its sides' first
  occurrences give (`SchemaSortInference.pairOccurrences`). There its typing is checked (`checkRuleTyping`); each
  ordinary step premise is checked at a sort its endpoints determine (`SchemaSortInference.stepCandidates`). An
  explicit scoped premise uses its declared sort. Premises are checked under binders of no
  collection type: none, the scope of a variable of a step premise's source, or a scoped step's declared binders
  (`binderCandidates`), as many as the depth at which the premise steps at the rule's binding sites
  (`ReferenceStep.premiseStepDepth?`); its instance variables are declared once and bound by its left side or a premise; its
  premises read only what is bound before them; and each rest of its right side is matched as a rest, or is captured
  under binders of no collection type, so that its values splice (`checkMatchSorted`);
* **an equation** read by the ordinary matcher has each orientation that binds its variables, read as a rule, pass
  the check of a rule's matching at each of its sorts (`EquationSorts.orientationSorts`), at the scope its sides give
  there (`checkOrientationSorted`), where a variable only a premise holds has the empty scope; an equation read under
  its binding declaration declares distinct names.

`checkCompilable` decides the conditions of `Totality.Compilable` as they are stated, each over a finite list: the
premises of a rule or an equation, and the two orientations of an equation.

**Where the check is narrower than `WellFormed`.** A rule is tried only at the sorts its sides' roots determine and
at the scope their first occurrences give. A premise of a rule or of an orientation is tried only under the binders
`binderCandidates` lists.

**Refutation.** `refutesWellFormed language` evaluates to `true` only on presentations that are well-formed against no
relation signatures (`not_wellFormed_of_refutes`): one that does not validate, or that has a rule with a declared
variable no instance binds, a side applying a label the grammar does not have
(`constructorsWithin_of_typed`), sides whose roots determine no common sort, or a left side with no variables typed at
no sort its root determines.

**Evaluation.** The checks evaluate by `decide_cbv`. On a large presentation `wellFormed_of_checks` and
`compilable_of_checks` take the parts one at a time, each decided by `decide +kernel`, or by `decide_cbv` where a
well-founded definition stops the kernel (validation, `LanguageDef.Source.eraseBinderMetadata`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope readsRaw)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst)
open Mettapedia.GSLT.LanguageDef (ConstructorsWithin ConstructorListWithin checkConstructorsIn
  checkConstructorsIn_eq_true_iff)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (rootSorts scopeOf orientationScope rootSorts_complete
  scopedHasType_congr checkScopedHasType_complete)
open Mettapedia.GSLT.LanguageDef.SchemaSortInference (pairOccurrences stepCandidates)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (MatchSorted RuleTyping PremiseTyping instanceContext premiseContext
  atStepDepth_of_check
  checkRuleTyping ruleTyping_of_check checkPremiseTyping premiseTyping_of_check relationArgTypes?
  checkRelationArguments relationArguments_of_check captureContext captureContext_sound ruleUseContext_sound
  MetaContext ScopedHasType ScopedArgumentsHaveTypes ScopedElementsHaveType checkScopedHasType isCollectionType
  collectionFreeContexts collectionFreeContexts_append collectionFreeContexts_splices flowsFrom premiseRests
  restNames)
open StepPremises (kindedRests)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (captureSites premiseStepDepth?)
open Totality (WellFormed RuleWellFormed EquationWellFormed Compilable RuleCompilable EquationCompilable
  premiseCanonical freshFlows)

/-! ## Premises -/

/-- Check a premise at a candidate sort of its endpoints. An explicit scoped
step uses its declared sort, a query uses its relation signature, and a
quantified body uses its parameter at the collection's element sort. -/
def checkPremiseTypingAt (language : LanguageDef.Source) (signatures : List LogicRelationDecl) (scope : BinderScope)
    (bound : List TypeExpr) : List (String × TypeExpr) → Premise → Bool
  | context, .congruence source target => (stepCandidates language context source target).any fun type =>
      checkPremiseTyping language signatures scope context bound type (.congruence source target)
  | context, .scopedStep step =>
      (stepCandidates language context step.source step.target).contains step.resultType &&
        checkPremiseTyping language signatures scope context bound step.resultType (.scopedStep step)
  | context, .relationQuery relation arguments =>
      match relationArgTypes? signatures relation arguments.length with
      | some argTypes => checkRelationArguments language (captureContext scope context) arguments argTypes
      | none => false
  | _, .freshness _ => true
  | context, .forAll collection parameter body =>
      match FreeTypeContext.ofList context collection with
      | some (.collection _ elementType) =>
          decide (scope parameter = scope collection) &&
            checkPremiseTypingAt language signatures scope bound ((parameter, elementType) :: context) body
      | _ => false

theorem premiseTyping_of_checkAt {language : LanguageDef.Source} {signatures : List LogicRelationDecl}
    {scope : BinderScope} {bound : List TypeExpr} :
    ∀ {context : List (String × TypeExpr)} {premise : Premise},
      checkPremiseTypingAt language signatures scope bound context premise = true →
        PremiseTyping language signatures scope context bound premise
  | _, .congruence _ _, checked => by
      obtain ⟨_, -, typed⟩ := List.any_eq_true.mp checked
      exact premiseTyping_of_check typed
  | _, .scopedStep _, checked =>
      premiseTyping_of_check (Bool.and_eq_true_iff.mp checked).2
  | _, .relationQuery _ _, checked => by
      simp only [checkPremiseTypingAt] at checked
      split at checked
      · exact .relationQuery ‹_› (relationArguments_of_check checked)
      · cases checked
  | _, .freshness _, _ => .freshness
  | _, .forAll _ _ _, checked => by
      simp only [checkPremiseTypingAt] at checked
      split at checked
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
        exact .forAll ‹_› checked.1 (premiseTyping_of_checkAt checked.2)
      · cases checked

/-- **The binders a premise is typed under**: none, the scope of each variable of a step premise's source, and a
scoped step's declared binders; a quantified premise's, those of its body. -/
def binderCandidates (scope : BinderScope) : Premise → List (List TypeExpr)
  | .congruence source _ => [] :: source.freeFvarNames.map scope
  | .scopedStep step => [] :: step.binders :: step.source.freeFvarNames.map scope
  | .forAll _ _ body => binderCandidates scope body
  | _ => [[]]

/-- **A premise is typed** under binders as many as the depth at which it steps at the binding sites `sites`
(`ReferenceStep.premiseStepDepth?`), of no collection type, so that the binder contexts with no collection-typed
binder stay closed under them. -/
def checkPremiseTyped (language : LanguageDef.Source) (signatures : List LogicRelationDecl) (scope : BinderScope)
    (sites : Pattern) (context : List (String × TypeExpr)) (premise : Premise) : Bool :=
  (binderCandidates scope premise).any fun binders =>
    (premiseStepDepth? sites premise).all (binders.length == ·) &&
      binders.all (fun binder => !isCollectionType binder) &&
      checkPremiseTypingAt language signatures scope binders context premise

theorem premiseTyped_of_check {language : LanguageDef.Source} {signatures : List LogicRelationDecl} {scope : BinderScope}
    {sites : Pattern} {context : List (String × TypeExpr)} {premise : Premise}
    (checked : checkPremiseTyped language signatures scope sites context premise = true) :
    ∃ binders, PremiseTyping language signatures scope context binders premise ∧
      (∀ ambient ∈ collectionFreeContexts FreeTypeContext.empty,
        binders ++ ambient ∈ collectionFreeContexts FreeTypeContext.empty) ∧
      ∀ depth ∈ premiseStepDepth? sites premise, binders.length = depth := by
  obtain ⟨binders, -, found⟩ := List.any_eq_true.mp checked
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at found
  obtain ⟨⟨atDepth, free⟩, typed⟩ := found
  exact ⟨binders, premiseTyping_of_checkAt typed, collectionFreeContexts_append free, atStepDepth_of_check atDepth⟩

/-! ## Rules -/

/-- **A check that matching sorts a rule's instances** at a scope and a type, over the binder contexts with no
collection-typed binder: its typing, its premises typed over the variables of its premises at the depths at which
they step at its binding sites, its instance variables
declared once and bound by its left side or a premise, its premises reading only what is bound before them, and each
rest of its right side matched as a rest or captured under binders of no collection type. -/
def checkMatchSorted (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (rule : RewriteRule)
    (scope : BinderScope) (type : TypeExpr) : Bool :=
  checkRuleTyping language rule scope type &&
    rule.premises.all (checkPremiseTyped language signatures scope (captureSites rule) (premiseContext rule)) &&
    decide ((instanceContext rule).map Prod.fst).Nodup &&
    flowsFrom rule.left.freeFvarNames (restNames rule.left) rule.premises &&
    EquationSorts.bindsDeclared rule &&
    (restNames rule.right).all fun name =>
      (restNames rule.left ++ rule.premises.flatMap premiseRests).contains name ||
        (scope name).all fun binder => !isCollectionType binder

theorem matchSorted_of_check {signatures : List LogicRelationDecl} {language : LanguageDef.Source} {rule : RewriteRule}
    {scope : BinderScope} {type : TypeExpr} (checked : checkMatchSorted signatures language rule scope type = true) :
    MatchSorted signatures language FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) rule scope
      type := by
  simp only [checkMatchSorted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨typed, premises⟩, distinct⟩, flows⟩, binds⟩, rests⟩ := checked
  refine ⟨ruleTyping_of_check typed, fun premise inside => premiseTyped_of_check (premises premise inside),
    distinct, flows, EquationSorts.bindsDeclared_iff.mp binds, fun name inside => ?_⟩
  rcases Bool.or_eq_true_iff.mp (rests name inside) with matched | captured
  · exact .inl (List.contains_iff_mem.mp matched)
  · simp only [List.all_eq_true, Bool.not_eq_true'] at captured
    exact .inr (collectionFreeContexts_splices captured)

/-- **The sorts a rule is tried at**: those the roots of its sides determine over the variables of its instances
(`EquationSortInference.rootSorts`). Every typing of a rule whose left root determines sorts is at one of them
(`EquationSortInference.rootSorts_complete`). -/
def ruleSorts (language : LanguageDef.Source) (rule : RewriteRule) : List TypeExpr :=
  ((rootSorts language (instanceContext rule) rule.left).getD [] ++
    (rootSorts language (instanceContext rule) rule.right).getD []).eraseDups

/-- **The scope a rule's sides give it at a sort**: the binders above the first occurrence of each variable
(`SchemaSortInference.pairOccurrences`). -/
def ruleScope (language : LanguageDef.Source) (rule : RewriteRule) (type : TypeExpr) : BinderScope :=
  scopeOf (pairOccurrences language rule.left rule.right type)

/-- **A check that a rule is well-formed**: matching sorts it at a sort its sides determine, at the scope their first
occurrences give. -/
def checkRuleWellFormed (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (rule : RewriteRule) : Bool :=
  (ruleSorts language rule).any fun type =>
    checkMatchSorted signatures language rule (ruleScope language rule type) type

theorem ruleWellFormed_of_check {signatures : List LogicRelationDecl} {language : LanguageDef.Source} {rule : RewriteRule}
    (checked : checkRuleWellFormed signatures language rule = true) : RuleWellFormed signatures language rule := by
  obtain ⟨type, -, matched⟩ := List.any_eq_true.mp checked
  exact ⟨⟨_, type, matchSorted_of_check matched⟩⟩

/-- **A check that the compiler reads a rule**: its premises read canonical patterns, its freshness tests read only
matched rests, and, under a binding declaration, it is read by the capture convention. -/
def checkRuleCompilable (rule : RewriteRule) : Bool :=
  rule.premises.all premiseCanonical && freshFlows rule.left.freeFvarNames (kindedRests rule.left) rule.premises &&
    (rule.bindings.isNone || StepPremises.captureCompatible rule)

theorem ruleCompilable_iff_check {rule : RewriteRule} : RuleCompilable rule ↔ checkRuleCompilable rule = true := by
  have declared : (rule.bindings.isSome = true → StepPremises.captureCompatible rule = true) ↔
      (rule.bindings.isNone || StepPremises.captureCompatible rule) = true := by
    cases rule.bindings <;> simp
  simp only [checkRuleCompilable, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun ⟨canonical, fresh, byCapture⟩ => ⟨⟨canonical, fresh⟩, declared.mp byCapture⟩,
    fun ⟨⟨canonical, fresh⟩, byCapture⟩ => ⟨canonical, fresh, declared.mpr byCapture⟩⟩

/-! ## Equations -/

/-- The two orientations of an equation. -/
def orientations : List Orientation := [.forward, .reverse]

theorem mem_orientations (orientation : Orientation) : orientation ∈ orientations := by
  cases orientation <;> simp [orientations]

/-- **A check that an orientation of an equation, read as a rule, matches sorted at each of its sorts**
(`EquationSorts.orientationSorts`), at the scope its sides give there (`EquationSortInference.orientationScope`): the
check of a rule's matching at that scope and sort (`checkMatchSorted`). A variable only a premise holds is under no
binder of either side, so its scope there is empty, and its premises are checked there. -/
def checkOrientationSorted (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (equation : Equation)
    (orientation : Orientation) : Bool :=
  (EquationSorts.orientationSorts language equation orientation).all fun type =>
    checkMatchSorted signatures language (orientedRule equation orientation)
      (orientationScope language equation orientation type) type

theorem matchSorted_of_orientation {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {equation : Equation} {orientation : Orientation}
    (checked : checkOrientationSorted signatures language equation orientation = true) {type : TypeExpr}
    (member : type ∈ EquationSorts.orientationSorts language equation orientation) :
    MatchSorted signatures language FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty)
      (orientedRule equation orientation) (orientationScope language equation orientation type) type :=
  matchSorted_of_check (List.all_eq_true.mp checked type member)

/-- **A check that an equation is well-formed**: read by the ordinary matcher, each orientation that binds its
variables matches sorted at its sorts; read under its binding declaration, its declared names are distinct. -/
def checkEquationWellFormed (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (equation : Equation) :
    Bool :=
  (!readsRaw equation || orientations.all fun orientation =>
      !EquationSorts.bindsDeclared (orientedRule equation orientation) ||
        checkOrientationSorted signatures language equation orientation) &&
    (readsRaw equation || decide (equation.typeContext.map Prod.fst).Nodup)

theorem equationWellFormed_of_check {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {equation : Equation} (checked : checkEquationWellFormed signatures language equation = true) :
    EquationWellFormed signatures language equation := by
  simp only [checkEquationWellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at checked
  obtain ⟨sorted, distinct⟩ := checked
  refine ⟨fun raw orientation binds _ member => matchSorted_of_orientation ?_ member, fun notRaw => ?_⟩
  · rcases sorted with notRaw | each
    · rw [raw] at notRaw
      cases notRaw
    · rcases each orientation (mem_orientations orientation) with unbound | here
      · rw [binds] at unbound
        cases unbound
      · exact here
  · rcases distinct with raw | nodup
    · rw [notRaw] at raw
      cases raw
    · exact nodup

/-- **A check that the compiler reads an equation**: an orientation of it has clauses; read by the ordinary matcher,
its premises read canonical patterns, and the freshness tests of each orientation with clauses read only matched
rests; read under its binding declaration, the clauses under the declaration read each orientation with clauses. -/
def checkEquationCompilable (language : LanguageDef.Source) (equation : Equation) : Bool :=
  orientations.any (EquationRules.orientationEmitted language equation) &&
    (!readsRaw equation || (equation.premises.all premiseCanonical &&
      orientations.all fun orientation => !EquationRules.orientationEmitted language equation orientation ||
        freshFlows (orientedRule equation orientation).left.freeFvarNames
          (kindedRests (orientedRule equation orientation).left) equation.premises)) &&
    (readsRaw equation || orientations.all fun orientation =>
      !EquationRules.orientationEmitted language equation orientation ||
        EquationRules.orientationDeclaredReads equation orientation)

theorem equationCompilable_iff_check {language : LanguageDef.Source} {equation : Equation} :
    EquationCompilable language equation ↔ checkEquationCompilable language equation = true := by
  simp only [checkEquationCompilable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_true]
  constructor
  · rintro ⟨⟨orientation, emitted⟩, canonical, fresh, declared⟩
    refine ⟨⟨⟨orientation, mem_orientations orientation, emitted⟩, ?_⟩, ?_⟩
    · cases raw : readsRaw equation
      · exact .inl rfl
      · refine .inr ⟨canonical raw, fun orientation _ => ?_⟩
        cases emittedHere : EquationRules.orientationEmitted language equation orientation
        · exact .inl rfl
        · exact .inr (fresh raw orientation emittedHere)
    · cases raw : readsRaw equation
      · refine .inr fun orientation _ => ?_
        cases emittedHere : EquationRules.orientationEmitted language equation orientation
        · exact .inl rfl
        · exact .inr (declared raw orientation emittedHere)
      · exact .inl rfl
  · rintro ⟨⟨⟨orientation, -, emitted⟩, rawPart⟩, declaredPart⟩
    refine ⟨⟨orientation, emitted⟩, fun raw => ?_, fun raw orientation emittedHere => ?_,
      fun notRaw orientation emittedHere => ?_⟩
    · rcases rawPart with notRaw | ⟨canonical, -⟩
      · rw [raw] at notRaw
        cases notRaw
      · exact canonical
    · rcases rawPart with notRaw | ⟨-, fresh⟩
      · rw [raw] at notRaw
        cases notRaw
      · rcases fresh orientation (mem_orientations orientation) with unemitted | here
        · rw [emittedHere] at unemitted
          cases unemitted
        · exact here
    · rcases declaredPart with raw | reads
      · rw [notRaw] at raw
        cases raw
      · rcases reads orientation (mem_orientations orientation) with unemitted | here
        · rw [emittedHere] at unemitted
          cases unemitted
        · exact here

/-! ## Presentations -/

/-- **A check that a presentation is well-formed**, against relation signatures: it validates, and each of its rules
and equations passes its check. -/
def checkWellFormed (signatures : List LogicRelationDecl) (language : LanguageDef.Source) : Bool :=
  language.validate.isEmpty &&
    language.rewrites.all (checkRuleWellFormed signatures language) &&
    language.equations.all (checkEquationWellFormed signatures language)

/-- **A validated presentation whose rules and equations pass their checks is well-formed.** Each hypothesis can be
decided on its own, by the evaluation that reduces it, validation row by row (`LanguageDef.Source.validate_eq_nil_of_rows`). -/
theorem wellFormed_of_checks {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (valid : language.validate = []) (rules : language.rewrites.all (checkRuleWellFormed signatures language) = true)
    (equations : language.equations.all (checkEquationWellFormed signatures language) = true) :
    WellFormed signatures language :=
  ⟨valid, fun rule inside => ruleWellFormed_of_check (List.all_eq_true.mp rules rule inside),
    fun equation inside => equationWellFormed_of_check (List.all_eq_true.mp equations equation inside)⟩

/-- **The check is sound**: a presentation it accepts is well-formed. -/
theorem wellFormed_of_check {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (checked : checkWellFormed signatures language = true) : WellFormed signatures language := by
  simp only [checkWellFormed, Bool.and_eq_true, List.isEmpty_iff] at checked
  exact wellFormed_of_checks checked.1.1 checked.1.2 checked.2

/-- **A check that the compiler reads a presentation**: it reads each of its rules and equations. -/
def checkCompilable (language : LanguageDef.Source) : Bool :=
  language.rewrites.all checkRuleCompilable && language.equations.all (checkEquationCompilable language)

/-- **A presentation whose rules and equations pass their checks is compilable.** Each hypothesis can be decided on its
own. -/
theorem compilable_of_checks {language : LanguageDef.Source} (rules : language.rewrites.all checkRuleCompilable = true)
    (equations : language.equations.all (checkEquationCompilable language) = true) : Compilable language :=
  ⟨fun rule inside => ruleCompilable_iff_check.mpr (List.all_eq_true.mp rules rule inside),
    fun equation inside => equationCompilable_iff_check.mpr (List.all_eq_true.mp equations equation inside)⟩

/-- **The check is exact**: it accepts exactly the presentations the compiler reads. -/
theorem compilable_iff_check {language : LanguageDef.Source} : Compilable language ↔ checkCompilable language = true := by
  simp only [checkCompilable, Bool.and_eq_true]
  constructor
  · intro compilable
    exact ⟨List.all_eq_true.mpr fun rule inside => ruleCompilable_iff_check.mp (compilable.rules rule inside),
      List.all_eq_true.mpr fun equation inside =>
        equationCompilable_iff_check.mp (compilable.equations equation inside)⟩
  · rintro ⟨rules, equations⟩
    exact compilable_of_checks rules equations

/-! ## Refuting well-formedness -/

mutual
  /-- **A typed schema applies only constructors of the grammar.** -/
  theorem constructorsWithin_of_typed {language : LanguageDef.Source} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        ScopedHasType language metaContext bound pattern type →
          ConstructorsWithin (· ∈ language.terms.map (·.label)) pattern
    | _, _, _, .bvar _ => trivial
    | _, _, _, .fvar _ => trivial
    | _, _, _, .constructor member _ arguments =>
        ⟨List.mem_map_of_mem member, argumentsWithin_of_typed arguments⟩
    | _, _, _, .lambda body => by
        simp only [ConstructorsWithin]
        exact constructorsWithin_of_typed body
    | _, _, _, .multiLambda body => by
        simp only [ConstructorsWithin]
        exact constructorsWithin_of_typed body
    | _, _, _, .subst body replacement =>
        ⟨constructorsWithin_of_typed body, constructorsWithin_of_typed replacement⟩
    | _, _, _, .collection elements _ => elementsWithin_of_typed elements
    | _, _, _, .collectionConstructor _ _ elements _ => elementsWithin_of_typed elements

  theorem argumentsWithin_of_typed {language : LanguageDef.Source} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ScopedArgumentsHaveTypes language metaContext bound arguments parameters →
          ConstructorListWithin (· ∈ language.terms.map (·.label)) arguments
    | _, _, _, .nil => trivial
    | _, _, _, .cons _ _ argument arguments =>
        ⟨constructorsWithin_of_typed argument, argumentsWithin_of_typed arguments⟩

  theorem elementsWithin_of_typed {language : LanguageDef.Source} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {element : TypeExpr},
        ScopedElementsHaveType language metaContext bound elements element →
          ConstructorListWithin (· ∈ language.terms.map (·.label)) elements
    | _, _, _, .nil _ _ => trivial
    | _, _, _, .cons head tail => ⟨constructorsWithin_of_typed head, elementsWithin_of_typed tail⟩
end

/-- **The sorts no typing of a rule reaches**, by what its sides' roots determine
(`EquationSortInference.rootSorts`): those of its left side that its right side's root excludes. Every typing is at a
sort both roots determine (`EquationSortInference.rootSorts_complete`). -/
def rootsApart (language : LanguageDef.Source) (rule : RewriteRule) : Bool :=
  match rootSorts language (instanceContext rule) rule.left, rootSorts language (instanceContext rule) rule.right with
  | some lefts, some rights => lefts.all fun type => !rights.contains type
  | _, _ => false

/-- **A left side with no variables is typed at none of the sorts its root determines**, in the empty context, which
answers what every context answers on it. -/
def closedLeftUntyped (language : LanguageDef.Source) (rule : RewriteRule) : Bool :=
  rule.left.freeFvarNames.isEmpty && noExplicitSubst rule.left &&
    match rootSorts language (instanceContext rule) rule.left with
    | some lefts => lefts.all fun type =>
        !checkScopedHasType language (fun _ => FreeTypeContext.empty) [] rule.left type
    | none => false

/-- **A refutation of a rule's well-formedness**: a declared variable no instance binds; a side applying a label the
grammar does not have; sides whose roots determine no common sort; or a left side with no variables typed at no sort
its root determines. -/
def refutesRule (language : LanguageDef.Source) (rule : RewriteRule) : Bool :=
  !EquationSorts.bindsDeclared rule ||
    !checkConstructorsIn (language.terms.map (·.label)) rule.left ||
    !checkConstructorsIn (language.terms.map (·.label)) rule.right ||
    rootsApart language rule || closedLeftUntyped language rule

theorem not_ruleTyping_of_rootsApart {language : LanguageDef.Source} {rule : RewriteRule}
    (apart : rootsApart language rule = true) {scope : BinderScope} {type : TypeExpr} :
    ¬ RuleTyping language rule scope type := by
  intro typed
  unfold rootsApart at apart
  split at apart
  · rename_i lefts rights left right
    have inRights := rootSorts_complete ruleUseContext_sound rule.right typed.right right
    have excluded := List.all_eq_true.mp apart type (rootSorts_complete captureContext_sound rule.left typed.left left)
    rw [List.contains_iff_mem.mpr inRights] at excluded
    cases excluded
  · cases apart

theorem not_ruleTyping_of_closedLeftUntyped {language : LanguageDef.Source} {rule : RewriteRule}
    (untyped : closedLeftUntyped language rule = true) {scope : BinderScope} {type : TypeExpr} :
    ¬ RuleTyping language rule scope type := by
  intro typed
  simp only [closedLeftUntyped, Bool.and_eq_true, List.isEmpty_iff] at untyped
  obtain ⟨⟨closed, plain⟩, lefts⟩ := untyped
  split at lefts
  · rename_i sorts found
    have moved : ScopedHasType language (fun _ => FreeTypeContext.empty) [] rule.left type :=
      scopedHasType_congr typed.left fun name inside => by rw [closed] at inside; cases inside
    have checked := checkScopedHasType_complete moved plain
    have excluded := List.all_eq_true.mp lefts type (rootSorts_complete captureContext_sound rule.left typed.left found)
    rw [checked] at excluded
    cases excluded
  · cases lefts

/-- **A refuted rule is not well-formed.** -/
theorem not_ruleWellFormed_of_refutes {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {rule : RewriteRule} (refuted : refutesRule language rule = true) : ¬ RuleWellFormed signatures language rule := by
  rintro ⟨⟨scope, type, sorted⟩⟩
  simp only [refutesRule, Bool.or_eq_true, Bool.not_eq_true'] at refuted
  rcases refuted with (((unbound | left) | right) | apart) | untyped
  · rw [EquationSorts.bindsDeclared_iff.mpr sorted.declaredBound] at unbound
    cases unbound
  · rw [(checkConstructorsIn_eq_true_iff _ _).mpr (constructorsWithin_of_typed sorted.typed.left)] at left
    cases left
  · rw [(checkConstructorsIn_eq_true_iff _ _).mpr (constructorsWithin_of_typed sorted.typed.right)] at right
    cases right
  · exact not_ruleTyping_of_rootsApart apart sorted.typed
  · exact not_ruleTyping_of_closedLeftUntyped untyped sorted.typed

/-- **A refutation of a presentation's well-formedness**, against every set of relation signatures: it does not
validate, or one of its rules is refuted. -/
def refutesWellFormed (language : LanguageDef.Source) : Bool :=
  !language.validate.isEmpty || language.rewrites.any (refutesRule language)

/-- **The refutation is sound**: a presentation it refutes is well-formed against no relation signatures. -/
theorem not_wellFormed_of_refutes {language : LanguageDef.Source} (refuted : refutesWellFormed language = true)
    (signatures : List LogicRelationDecl) : ¬ WellFormed signatures language := by
  intro wellFormed
  simp only [refutesWellFormed, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at refuted
  rcases refuted with invalid | ⟨rule, member, refutedRule⟩
  · rw [List.isEmpty_iff.mpr wellFormed.valid] at invalid
    cases invalid
  · exact not_ruleWellFormed_of_refutes refutedRule (wellFormed.rules rule member)

end Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck
